///|
#cfg(target="wasm")
test "incremental push and finish match each mode across block boundaries" {
  let dict = Bytes::make(40000, b'D') + b"dictionary suffix"
  for mode in [@zlib.Store, Fast, Standard] {
    for n in [0, 1, 32768, 32769, 65536, 100001, 131073] {
      let src = Bytes::make(n, b'D')
      let enc = @zlib.IncrementalEncoder::new(mode~, dict~)
      let first = n / 2
      let wire = enc.push(src[:first].to_owned()).unwrap() +
        enc.push(b"").unwrap() +
        enc.push(src[first:].to_owned()).unwrap() +
        enc.finish().unwrap()
      assert_eq(wire, @zlib.encode(src, mode~, dict~).unwrap())
      assert_eq(@zlib.decode_with_dict(wire, Some(dict), n).unwrap(), src)
      assert_eq(enc.finish().unwrap(), b"")
      assert_true(enc.push(b"") is Err(Invalid))
      assert_true(enc.finish(src=b"!") is Err(Invalid))
    }
  }
}

///|
#cfg(target="wasm")
test "one byte in and one byte out with offsets and a final nonempty slice" {
  for mode in [@zlib.Store, Fast, Standard] {
    let enc = @zlib.IncrementalEncoder::new(mode~)
    let src = Bytes::make(65539, b'x')
    let expected = @zlib.encode(src, mode~).unwrap()
    let dst = FixedArray::make(3, b'!')
    assert_true(enc.step(src, dst, src_off=-1) is Err(Invalid))
    assert_true(enc.step(src, dst, dst_off=1, dst_cap=3) is Err(Invalid))
    let mut i = 0
    let mut j = 0
    for ;; {
      let action : @zlib.FlushAction = if i >= src.length() - 1 {
        Finish
      } else {
        Continue
      }
      let r = enc
        .step(
          src,
          dst,
          src_off=i,
          src_len=if i == src.length() { 0 } else { 1 },
          dst_off=1,
          dst_cap=1,
          action~,
        )
        .unwrap()
      assert_true(r.consumed <= 1 && r.produced <= 1)
      if r.produced == 1 {
        assert_true(dst[1] == expected[j])
        j += 1
      }
      i += r.consumed
      if r.status == Done {
        break
      }
      assert_true(r.produced + r.consumed > 0)
    }
    assert_eq(i, src.length())
    assert_eq(j, expected.length())
    assert_true(dst[0] == b'!' && dst[2] == b'!')
  }
}

///|
#cfg(target="wasm")
test "incremental zlib decoder matches one-shot across modes and 1-byte chunks" {
  for mode in [@zlib.Store, Fast, Standard] {
    let src = Bytes::make(33000, b'A') + b"hello zlib streaming!"
    let wire = @zlib.encode(src, mode~).unwrap()
    let dec = @zlib.IncrementalDecoder::new()
    let out = @buffer.Buffer()
    for i in 0..<wire.length() {
      out.write_bytesview(dec.push(wire[i:i + 1].to_owned()).unwrap())
    }
    out.write_bytesview(dec.finish().unwrap())
    assert_eq(out.to_bytes(), src)
    // Exact boundary stop: trailing bytes are not consumed.
    let dec2 = @zlib.IncrementalDecoder::new()
    let dst = FixedArray::make(src.length() + 16, b'\x00')
    let with_tail = wire + b"EXTRA_TAIL"
    let r = dec2
      .step(with_tail, 0, with_tail.length(), dst, 0, dst.length(), eof=true)
      .unwrap()
    assert_eq(r.status, Done)
    assert_eq(r.consumed, wire.length())
    assert_eq(r.produced, src.length())
  }
}

///|
#cfg(target="wasm")
test "incremental zlib FDICT resumable NeedDictionary and WrongDictionary" {
  let dict = Bytes::make(40000, b'D') + b"preset-dictionary"
  let src = b"preset-dictionary and more " + Bytes::make(500, b'D')
  let wire = @zlib.encode(src, mode=Standard, dict~).unwrap()
  let dec = @zlib.IncrementalDecoder::new()
  let dst = FixedArray::make(1024, b'\x00')
  // Pass entire wire + tail without dict: pauses at NeedDictionary after 6 header bytes.
  let with_tail = wire + b"TAIL"
  let mut dict_id : UInt = 0U
  match dec.step(with_tail, 0, with_tail.length(), dst, 0, dst.length(), eof=true) {
    Err(NeedDictionary(id)) => dict_id = id
    _ => abort("expected NeedDictionary")
  }
  let mut pos = dec.last_consumed()
  assert_eq(pos, 6)
  // Supply wrong dictionary: resumable WrongDictionary, consumes 0 bytes.
  dec.set_dict(b"wrong-dict")
  match
    dec.step(
      with_tail,
      pos,
      with_tail.length() - pos,
      dst,
      0,
      dst.length(),
      eof=true,
    ) {
    Err(WrongDictionary(id)) => assert_eq(id, dict_id)
    _ => abort("expected WrongDictionary")
  }
  assert_eq(dec.last_consumed(), 0)
  // Supply right dictionary: resumes and decodes exact payload, stopping before TAIL.
  dec.set_dict(dict)
  let r = dec
    .step(
      with_tail,
      pos,
      with_tail.length() - pos,
      dst,
      0,
      dst.length(),
      eof=true,
    )
    .unwrap()
  pos += r.consumed
  assert_eq(r.status, Done)
  assert_eq(pos, wire.length())
  assert_eq(Bytes::from_array(dst[:r.produced]), src)
}

///|
#cfg(target="wasm")
test "incremental zlib bad checksum latches terminal ChecksumMismatch" {
  let src = b"hello world"
  let wire = @zlib.encode(src, mode=Fast).unwrap()
  let bad = FixedArray::from_iter(wire.iter())
  bad[bad.length() - 1] = bad[bad.length() - 1] ^ b'\x01'
  let bad_bytes = Bytes::from_array(bad[:])
  let dec = @zlib.IncrementalDecoder::new()
  assert_eq(dec.push(bad_bytes, eof=true), Err(ChecksumMismatch))
  // Terminal error stays latched on subsequent calls.
  assert_eq(dec.push(wire, eof=true), Err(ChecksumMismatch))
}

///|
#cfg(target="wasm")
test "incremental zlib sync_flush decodes immediately and preserves FDICT and Adler-32" {
  let dict = b"zlib-sync-flush-dict-"
  for mode in [@zlib.Store, Fast, Standard] {
    let enc = @zlib.IncrementalEncoder::new(mode~, dict~)
    let dec = @zlib.IncrementalDecoder::new(dict~)
    let p1 = b"zlib-sync-flush-dict-alpha"
    let p2 = Bytes::make(4000, b'Z') + b"-beta"
    let p3 = b"-gamma"
    let w1 = enc.sync_flush(src=p1).unwrap()
    assert_eq(w1[w1.length() - 4:].to_owned(), b"\x00\x00\xff\xff")
    assert_eq(dec.push(w1).unwrap(), p1)
    let w2 = enc.sync_flush(src=p2).unwrap()
    assert_eq(w2[w2.length() - 4:].to_owned(), b"\x00\x00\xff\xff")
    assert_eq(dec.push(w2).unwrap(), p2)
    let w3 = enc.finish(src=p3).unwrap()
    assert_eq(dec.push(w3, eof=true).unwrap(), p3)
    assert_eq(dec.finish().unwrap(), b"")
    assert_true(enc.sync_flush() is Err(Invalid))
  }
}
