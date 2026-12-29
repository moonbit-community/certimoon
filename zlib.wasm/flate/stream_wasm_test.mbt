///|
#cfg(target="wasm")
test "incremental push and finish match each mode across block boundaries" {
  let dict = Bytes::make(40000, b'D') + b"dictionary suffix"
  for mode in [@flate.Store, Fast, Standard] {
    for n in [0, 1, 32768, 32769, 65536, 100001, 131073] {
      let src = Bytes::make(n, b'D')
      let enc = @flate.IncrementalEncoder::new(mode~, dict~)
      let first = n / 2
      let wire = enc.push(src[:first].to_owned()).unwrap() +
        enc.push(b"").unwrap() +
        enc.push(src[first:].to_owned()).unwrap() +
        enc.finish().unwrap()
      assert_eq(wire, @flate.encode(src, mode~, dict~).unwrap())
      assert_eq(@flate.decode_with_dict(wire, dict, n).unwrap(), src)
      assert_eq(enc.finish().unwrap(), b"")
      assert_true(enc.push(b"") is Err(Invalid))
      assert_true(enc.finish(src=b"!") is Err(Invalid))
    }
  }
}

///|
#cfg(target="wasm")
test "one byte in and one byte out with offsets and a final nonempty slice" {
  for mode in [@flate.Store, Fast, Standard] {
    let enc = @flate.IncrementalEncoder::new(mode~)
    let src = Bytes::make(65539, b'x')
    let expected = @flate.encode(src, mode~).unwrap()
    let dst = FixedArray::make(3, b'!')
    assert_true(enc.step(src, dst, src_off=-1) is Err(Invalid))
    assert_true(enc.step(src, dst, dst_off=1, dst_cap=3) is Err(Invalid))
    let mut i = 0
    let mut j = 0
    for ;; {
      let action : @flate.FlushAction = if i >= src.length() - 1 {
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
test "incremental raw sync_flush emits immediately decodable segments and preserves history" {
  let dict = b"shared-dictionary-prefix-"
  for mode in [@flate.Store, Fast, Standard] {
    let enc = @flate.IncrementalEncoder::new(mode~, dict~)
    let dec = @flate.IncrementalDecoder::new(dict~)
    let p1 = b"shared-dictionary-prefix-part-one "
    let p2 = Bytes::make(30000, b'A') + b"part-two "
    let p3 = b"shared-dictionary-prefix-part-one " + Bytes::make(5000, b'A')
    let w1 = enc.sync_flush(src=p1).unwrap()
    assert_eq(w1[w1.length() - 4:].to_owned(), b"\x00\x00\xff\xff")
    assert_eq(dec.push(w1).unwrap(), p1)
    let w_empty = enc.sync_flush().unwrap()
    assert_eq(w_empty, b"\x00\x00\x00\xff\xff")
    assert_eq(dec.push(w_empty).unwrap(), b"")
    let w2 = enc.sync_flush(src=p2).unwrap()
    assert_eq(w2[w2.length() - 4:].to_owned(), b"\x00\x00\xff\xff")
    assert_eq(dec.push(w2).unwrap(), p2)
    let w3 = enc.finish(src=p3).unwrap()
    assert_eq(dec.push(w3, eof=true).unwrap(), p3)
    assert_eq(dec.finish().unwrap(), b"")
    assert_true(enc.sync_flush() is Err(Invalid))
  }
}
