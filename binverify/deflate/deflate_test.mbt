///|
fn control(work : FixedArray[Byte], i : Int) -> Int {
  work[i].to_int() | (work[i + 1].to_int() << 8) |
  (work[i + 2].to_int() << 16) | (work[i + 3].to_int() << 24)
}

///|
test "whole blocks and separate trailers are the commit boundaries" {
  let table = @crc32.Table::new().borrow_bytes()
  let src = Bytes::make(32769, b'a')
  for (fmt, header, trailer) in [(0, 0, 0), (1, 2, 4), (2, 6, 4), (3, 10, 8)] {
    let bound = header + 32779 + trailer
    for cap in [0, header, header + 32772, header + 32773, bound - 1, bound, bound + 1] {
      let work = FixedArray::make(67, b'\xee')
      let dst = FixedArray::make(cap, b'\xdd')
      let n = match fmt {
        0 => @deflate.deflate_raw(src, dst, 0, b"ignored", 1, work)
        3 => @deflate.gzip_deflate(src, dst, 0, table, work)
        _ => @deflate.zlib_deflate(src, dst, 0, b"", fmt - 1, work)
      }
      assert_eq(n, if cap >= bound { bound } else { -2 })
      let input = if cap < header + 32773 { 0 } else if cap < header + 32779 { 32768 } else { 32769 }
      let output = if cap < header { 0 } else if cap >= bound { bound } else {
        header + (if input == 0 { 0 } else if input == 32768 { 32773 } else { 32779 })
      }
      assert_eq(control(work, 0), input)
      assert_eq(control(work, 4), output)
      for i in 8..<24 { assert_eq(work[i], b'\x00') }
      for i in 24..<67 { assert_eq(work[i], b'\xee') }
      for i in output..<cap { assert_eq(dst[i], b'\xdd') }
    }
  }
}

///|
test "empty final block, invalid mode and short buffers" {
  let dst = FixedArray::make(5, b'\xdd')
  let work = FixedArray::make(64, b'\xee')
  let short = FixedArray::make(63, b'\xee')
  assert_eq(@deflate.deflate_raw(b"", dst, 1, b"", 0, short), -4)
  assert_eq(@deflate.zlib_deflate(b"", dst, -1, b"", 0, work), -1)
  assert_eq(@deflate.gzip_deflate(b"", dst, 1, FixedArray::make(8191, b'x'), work), -4)
  assert_eq(Bytes::from_array(dst[:]), Bytes::make(5, b'\xdd'))
  assert_eq(Bytes::from_array(work[:]), Bytes::make(64, b'\xee'))
  assert_eq(Bytes::from_array(short[:]), Bytes::make(63, b'\xee'))
  assert_eq(@deflate.deflate_raw(b"", dst, 0, b"", 0, work), 5)
  assert_eq(Bytes::from_array(dst[:]), b"\x01\x00\x00\xff\xff")
}
