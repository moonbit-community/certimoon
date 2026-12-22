///|
test "raw cursor, dirty scratch, trailing bytes and destination suffix" {
  for (stream, out) in [
    (b"\x03\x00", b""),
    (b"\x73\x04\x02\x00", b"AAAA"),
    (b"\x01\x03\x00\xfc\xffABC", b"ABC"),
    (b"\x05\xc0\x81\x08\x00\x00\x00\x00\x20\x7f\xeb\x03", b""),
  ] {
    let n = out.length()
    let dst = FixedArray::make(n + 1, b'\xdd')
    let work = FixedArray::make(4100, b'\xaa')
    let src = stream + b"\xff\xff\xff\xff"
    assert_eq(@flate.flate_inflate(src, dst, work), n)
    assert_eq(Bytes::from_array(dst[:]), out + b"\xdd")
    for i in 0..<4 {
      assert_eq(work[i].to_int(), (stream.length() >> (8 * i)) & 255)
      assert_eq(work[i], work[i + 4092])
      assert_eq(work[i + 4], b'\xaa')
      assert_eq(work[i + 4096], b'\xaa')
    }
  }
}

///|
test "insufficient workspace precedes input checks and makes no writes" {
  for nw in [0, 1, 8, 4095] {
    for src in [b"", b"\x07", b"\x73\x04\x02\x00"] {
      let work = FixedArray::make(nw, b'\xee')
      let dst = FixedArray::make(4, b'\xaa')
      assert_eq(@flate.flate_inflate(src, dst, work), -4)
      assert_eq(Bytes::from_array(dst[:]), Bytes::make(4, b'\xaa'))
      assert_eq(Bytes::from_array(work[:]), Bytes::make(nw, b'\xee'))
    }
  }
}

///|
test "errors leave metadata untouched and commit whole commands only" {
  for (src, code, bytes) in [
    (b"\x73\x04\x02\x00", -2, b"A\xdd\xdd"),
    (b"\x01\x04\x00\xfb\xffABCD", -2, b"\xdd\xdd\xdd"),
    (b"\x00\x01\x00\xfe\xffA\x07", -1, b"A\xdd\xdd"),
    (b"\x03\x02", -1, b"\xdd\xdd\xdd"),
  ] {
    let dst = FixedArray::make(3, b'\xdd')
    let work = FixedArray::make(4096, b'\xaa')
    assert_eq(@flate.flate_inflate(src, dst, work), code)
    assert_eq(Bytes::from_array(dst[:]), bytes)
    assert_eq(Bytes::from_array(work[:8]), Bytes::make(8, b'\xaa'))
  }
}

///|
test "dictionary splice preflights the whole match before committing" {
  let src = b"\x83\x21\x00"
  let work = FixedArray::make(4096, b'\xaa')
  let short = FixedArray::make(7, b'\xdd')
  assert_eq(@flate.flate_inflate_dict(src, short, b"ABC", work), -2)
  assert_eq(Bytes::from_array(short[:]), Bytes::make(7, b'\xdd'))
  assert_eq(Bytes::from_array(work[:8]), Bytes::make(8, b'\xaa'))
  let dst = FixedArray::make(8, b'\xdd')
  assert_eq(@flate.flate_inflate_dict(src, dst, b"ABC", work), 8)
  assert_eq(Bytes::from_array(dst[:]), b"ABCABCAB")
  assert_eq(Bytes::from_array(work[:8]), b"\x03\x00\x00\x00\xaa\xaa\xaa\xaa")
}
