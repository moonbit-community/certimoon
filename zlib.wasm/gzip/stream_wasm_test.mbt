///|
#cfg(target="wasm")
test "incremental push and finish match each mode across block boundaries" {
  for mode in [@gzip.Store, Fast, Standard] {
    for n in [0, 1, 32768, 32769, 65536, 100001, 131073] {
      let src = Bytes::make(n, b'D')
      let enc = @gzip.IncrementalEncoder::new(mode~)
      let first = n / 2
      let wire = enc.push(src[:first].to_owned()).unwrap() +
        enc.push(b"").unwrap() +
        enc.push(src[first:].to_owned()).unwrap() +
        enc.finish().unwrap()
      assert_eq(wire, @gzip.encode(src, mode~).unwrap())
      assert_eq(@gzip.decode(wire, n).unwrap(), src)
      assert_eq(enc.finish().unwrap(), b"")
      assert_true(enc.push(b"") is Err(Invalid))
      assert_true(enc.finish(src=b"!") is Err(Invalid))
    }
  }
}

///|
#cfg(target="wasm")
test "one byte in and one byte out with offsets and a final nonempty slice" {
  for mode in [@gzip.Store, Fast, Standard] {
    let enc = @gzip.IncrementalEncoder::new(mode~)
    let src = Bytes::make(65539, b'x')
    let expected = @gzip.encode(src, mode~).unwrap()
    let dst = FixedArray::make(3, b'!')
    assert_true(enc.step(src, dst, src_off=-1) is Err(Invalid))
    assert_true(enc.step(src, dst, dst_off=1, dst_cap=3) is Err(Invalid))
    let mut i = 0
    let mut j = 0
    for ;; {
      let action : @gzip.FlushAction = if i >= src.length() - 1 {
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
test "incremental gzip decoder handles 1-byte chunks and concatenated members" {
  let m1 = @gzip.encode(b"first gzip member " + Bytes::make(400, b'1'), mode=Standard).unwrap()
  let m2 = @gzip.encode(b"", mode=Store).unwrap()
  let m3 = @gzip.encode(b"third member!", mode=Fast).unwrap()
  let expected = b"first gzip member " + Bytes::make(400, b'1') + b"third member!"
  let combined = m1 + m2 + m3
  let dec = @gzip.IncrementalDecoder::new()
  let out = @buffer.Buffer()
  for i in 0..<combined.length() {
    out.write_bytesview(dec.push(combined[i:i + 1].to_owned()).unwrap())
  }
  out.write_bytesview(dec.finish().unwrap())
  assert_eq(out.to_bytes(), expected)
  // Low-level step stops at exact member boundaries with zero over-consumption.
  let dec2 = @gzip.IncrementalDecoder::new(concatenated=false)
  let dst = FixedArray::make(1024, b'\x00')
  let r1 = dec2.step(combined, 0, combined.length(), dst, 0, 1024, eof=false).unwrap()
  assert_eq(r1.status, Done)
  assert_eq(r1.consumed, m1.length())
  dec2.reset()
  let r2 = dec2
    .step(combined, m1.length(), combined.length() - m1.length(), dst, 0, 1024, eof=false)
    .unwrap()
  assert_eq(r2.status, Done)
  assert_eq(r2.consumed, m2.length())
  assert_eq(r2.produced, 0)
  dec2.reset()
  let off3 = m1.length() + m2.length()
  let r3 = dec2
    .step(combined, off3, combined.length() - off3, dst, 0, 1024, eof=true)
    .unwrap()
  assert_eq(r3.status, Done)
  assert_eq(r3.consumed, m3.length())
  assert_eq(Bytes::from_array(dst[:r3.produced]), b"third member!")
}

///|
#cfg(target="wasm")
test "incremental gzip bad CRC or ISIZE latches terminal ChecksumMismatch" {
  let wire = @gzip.encode(b"checksum check", mode=Fast).unwrap()
  for flip in [wire.length() - 8, wire.length() - 1] {
    let bad = FixedArray::from_iter(wire.iter())
    bad[flip] = bad[flip] ^ b'\x01'
    let dec = @gzip.IncrementalDecoder::new()
    assert_eq(dec.push(Bytes::from_array(bad[:]), eof=true), Err(ChecksumMismatch))
    assert_eq(dec.push(wire, eof=true), Err(ChecksumMismatch))
  }
}

///|
#cfg(target="wasm")
test "incremental gzip sync_flush decodes immediately and verifies CRC-32 and ISIZE" {
  for mode in [@gzip.Store, Fast, Standard] {
    let enc = @gzip.IncrementalEncoder::new(mode~)
    let dec = @gzip.IncrementalDecoder::new()
    let p1 = b"gzip-sync-flush-first-message"
    let p2 = Bytes::make(25000, b'G') + b"-second"
    let p3 = b"-final-message"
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
