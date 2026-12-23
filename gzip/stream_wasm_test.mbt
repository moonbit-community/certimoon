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
