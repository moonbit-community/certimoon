///|
fn inflate(src : Bytes, dst : FixedArray[Byte], size~ : Int32 = 16) -> Int32 {
  let work = FixedArray::make(size, b'\xee')
  @zlib.zlib_inflate(src, dst, work)
}

///|
test "Python level 0, empty block, multiple blocks, padding and trailing bytes" {
  let abc = b"\x78\x01\x01\x03\x00\xfc\xffABC\x01\x8d\x00\xc7"
  let multi = b"\x78\x9c\xf8\x01\x00\xfe\xffA\x00\x00\x00\xff\xff\x01\x02\x00\xfd\xffBC\x01\x8d\x00\xc7"
  let empty = b"\x78\x01\x01\x00\x00\xff\xff\x00\x00\x00\x01"
  for (src, output) in [(abc, b"ABC"), (empty, b""), (multi, b"ABC")] {
    let n = output.length()
    for i in 0..<src.length() {
      assert_eq(inflate(src[:i].to_owned(), FixedArray::make(n, b'\xdd')), -1)
    }
    for cap in [n, n + 2] {
      let dst = FixedArray::make(cap, b'\xdd')
      let work = FixedArray::make(19, b'\xee')
      let input = src + b"\x99\x88"
      assert_eq(@zlib.zlib_inflate(input, dst, work), n)
      assert_eq(input, src + b"\x99\x88")
      assert_eq(Bytes::from_array(dst[:n]), output)
      for i in n..<cap {
        assert_eq(dst[i], b'\xdd')
      }
      assert_eq(work[0].to_int(), src.length())
      for i in 1..<4 {
        assert_eq(work[i], b'\x00')
      }
      for i in 0..<4 {
        assert_eq(work[4 + i], src[src.length() - 1 - i])
      }
      for i in 8..<work.length() {
        assert_eq(work[i], b'\xee')
      }
    }
  }
  let dst = FixedArray::make(2, b'\xdd')
  assert_eq(inflate(abc, dst), @inflate.STATUS_OUTPUT_FULL)
  assert_eq(Bytes::from_array(dst[:]), b"\xdd\xdd")
  assert_eq(inflate(multi, dst), @inflate.STATUS_OUTPUT_FULL)
  assert_eq(Bytes::from_array(dst[:]), b"A\xdd")
}

///|
test "validation precedes capacity and never commits a partial command" {
  for
    (src, size, status) in [
      (b"", 0, -4),
      (b"\x78\x20", 15, -4),
      (b"\x78\x20", 16, -3),
      (b"\x78\x21", 16, -1),
      (b"\x79\x18", 16, -1),
      (b"\x88\x1c", 16, -1),
      (b"\x78\x01\x03", 16, -1),
      (b"\x78\x01\x05", 16, -1),
      (b"\x78\x01\x07", 16, -1),
      (b"\x78\x01\x01\x03\x00\xfd\xffABC", 16, -1),
      (b"\x78\x01\x01\x03\x00\xfc\xffAB", 16, -1),
      (b"\x78\x01\x01\x03\x00\xfc\xffABC", 16, -2),
    ] {
    let dst = FixedArray::make(2, b'\xdd')
    let work = FixedArray::make(size, b'\xee')
    assert_eq(@zlib.zlib_inflate(src, dst, work), status)
    assert_eq(Bytes::from_array(dst[:]), b"\xdd\xdd")
    assert_eq(Bytes::from_array(work[:]), Bytes::make(size, b'\xee'))
  }
  let dst = FixedArray::make(3, b'\xdd')
  let corrupt = b"\x78\x01\x01\x03\x00\xfc\xffABC\x01\x8d\x00\xc6"
  assert_eq(inflate(corrupt, dst), @inflate.STATUS_INVALID)
  assert_eq(Bytes::from_array(dst[:]), b"ABC")
}

///|
test "12000 maximal bytes require two full NMAX chunks and a tail" {
  // Python zlib.compress(b'\xff' * 12000, 0), including its big-endian checksum.
  let payload = Bytes::make(12000, b'\xff')
  let src = b"\x78\x01\x01\xe0\x2e\x1f\xd1" + payload + b"\x09\xb1\xb3\xd3"
  let dst = FixedArray::make(12001, b'\xdd')
  let work = FixedArray::make(16, b'\xee')
  assert_eq(@zlib.zlib_inflate(src, dst, work), 12000)
  assert_eq(Bytes::from_array(dst[:12000]), payload)
  assert_eq(dst[12000], b'\xdd')
  assert_eq(Bytes::from_array(work[:8]), b"\xeb\x2e\x00\x00\xd3\xb3\xb1\x09")
}
