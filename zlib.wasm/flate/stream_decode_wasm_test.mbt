///|
#cfg(target="wasm")
test "all three encodings resume with byte-sized slices and preserve a suffix" {
  let dict = Bytes::make(40000, b'@') + b"seed"
  let original = b"seedseedseed" + Bytes::make(65539, b'a') + b"!"
  for mode in [@flate.Store, Fast, Standard] {
    let raw = @flate.encode(original, mode~, dict~).unwrap()
    let src = b"!" + raw + b"tail"
    let dec = @flate.IncrementalDecoder::new(dict~)
    let dst = FixedArray::make(3, b'?')
    assert_true(dec.step(src, -1, 1, dst, 1, 1) is Err(Invalid))
    assert_true(dec.step(src, 1, 1, dst, 3, 1) is Err(Invalid))
    assert_true(dec.step(src, 1, 0, dst, 0, 0).unwrap().status == NeedInput)
    let mut i = 1
    let mut j = 0
    for ;; {
      let r = dec.step(src, i, 1, dst, 1, 1).unwrap()
      assert_true(r.consumed <= 1 && r.produced <= 1)
      if r.produced != 0 {
        assert_eq(dst[1], original[j])
        j += 1
      }
      i += r.consumed
      if r.status == Done {
        break
      }
      assert_true(r.consumed + r.produced > 0)
    }
    assert_eq(i, raw.length() + 1)
    assert_eq(j, original.length())
    assert_true(dst[0] == b'?' && dst[2] == b'?')
    let r = dec.step(src, i, 4, dst, 0, 3, eof=true).unwrap()
    assert_true(r.status == Done && r.consumed == 0 && r.produced == 0)
  }
}

///|
#cfg(target="wasm")
test "push drains multiple buffers and finish rejects every truncated prefix" {
  let input = Bytes::make(120000, b'x')
  let raw = @flate.encode(input, mode=Standard).unwrap()
  let dec = @flate.IncrementalDecoder::new()
  assert_eq(dec.push(b"").unwrap(), b"")
  let half = raw.length() / 2
  let a = dec.push(raw[:half].to_owned()).unwrap()
  let b = dec.push(raw[half:].to_owned() + b"tail", eof=true).unwrap()
  assert_eq(a + b, input)
  assert_eq(dec.finish().unwrap(), b"")
  for k in 0..<raw.length() {
    let d = @flate.IncrementalDecoder::new()
    ignore(d.push(raw[:k].to_owned()).unwrap())
    assert_true(d.finish() is Err(Invalid))
    assert_true(d.push(raw) is Err(Invalid))
  }
}

///|
#cfg(target="wasm")
test "a ready literal survives zero capacity and a pending match drains with no input" {
  let d = @flate.IncrementalDecoder::new()
  let raw = b"\x73\x04\x02\x00!"
  let buf = FixedArray::make(4, b'?')
  let r = d.step(raw, 0, 5, buf, 0, 0, eof=true).unwrap()
  assert_true(r.status == NeedOutput && r.produced == 0 && r.consumed == 2)
  let q = d.step(raw, 2, 1, buf, 0, 1, eof=true).unwrap()
  assert_true(q.status == NeedOutput && q.produced == 1 && q.consumed == 1)
  let t = d.step(raw, 3, 0, buf, 1, 2, eof=true).unwrap()
  assert_true(t.status == NeedOutput && t.produced == 2 && t.consumed == 0)
  let z = d.step(raw, 3, 2, buf, 3, 1, eof=true).unwrap()
  assert_true(z.status == Done && z.produced == 1 && z.consumed == 1)
  assert_eq(Bytes::from_array(buf[:]), b"AAAA")
}

///|
#cfg(target="wasm")
test "unconsumed bytes from an EOF call can be offered in smaller slices" {
  let d = @flate.IncrementalDecoder::new()
  let src = b"\x73\x04\x02\x00!"
  let dst = FixedArray::make(4, b'?')
  let a = d.step(src, 0, 5, dst, 0, 0, eof=true).unwrap()
  assert_true(a.status == NeedOutput && a.consumed == 2)
  let b = d.step(src, 2, 0, dst, 0, 1).unwrap()
  assert_true(b.status == NeedInput && b.produced == 1 && b.consumed == 0)
  let c = d.step(src, 2, 3, dst, 1, 3, eof=true).unwrap()
  assert_true(c.status == Done && c.consumed == 2 && c.produced == 3)
  assert_eq(Bytes::from_array(dst[:]), b"AAAA")
}
