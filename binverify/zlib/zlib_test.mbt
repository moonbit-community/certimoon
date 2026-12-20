///|
test "Gate A: both refills, little-endian metadata and untouched tails" {
  let src = b"\x01\x23\x45\x67\x89\xab\xcd\xef\x88\x88\x88\x88\xcc"
  let dst = FixedArray::make(10, b'\xdd')
  let work = FixedArray::make(17, b'\xee')
  assert_eq(@zlib.zlib_inflate(src, dst, work), 8)
  for i in 0..<8 {
    assert_eq(dst[i], src[i])
  }
  assert_eq(dst[8], b'\xdd')
  assert_eq(dst[9], b'\xdd')
  for i in 0..<work.length() {
    let expected = if i == 0 {
      b'\x0c'
    } else if i < 4 {
      b'\x00'
    } else if i < 8 {
      b'\x88'
    } else {
      b'\xee'
    }
    assert_eq(work[i], expected)
  }
  assert_eq(src, b"\x01\x23\x45\x67\x89\xab\xcd\xef\x88\x88\x88\x88\xcc")
}

///|
test "Gate A: exact sizes, zero tag, and mismatched tag" {
  let dst = FixedArray::make(8, b'\xff')
  let work = FixedArray::make(16, b'\xaa')
  assert_eq(@zlib.zlib_inflate(b"abcdabcd\x00\x00\x00\x00", dst, work), 8)
  assert_eq(work[4], b'\x00')
  assert_eq(
    @zlib.zlib_inflate(b"abcdefgh\x04\x04\x04\x00", dst, work),
    @inflate.STATUS_INVALID,
  )
  assert_eq(dst[7], b'h')
  assert_eq(work[0], b'\x0c')
  assert_eq(work[4], b'\x04')
}

///|
test "Gate A: early failures leave both buffers dirty and unchanged" {
  for
    (src, cap, size, status) in [
      (b"", 0, 0, @inflate.STATUS_WORKSPACE_TOO_SMALL),
      (b"123456789012", 8, 15, @inflate.STATUS_WORKSPACE_TOO_SMALL),
      (b"12345678901", 0, 16, @inflate.STATUS_INVALID),
      (b"123456789012", 7, 16, @inflate.STATUS_OUTPUT_FULL),
    ] {
    let dst = FixedArray::make(cap, b'\xdd')
    let work = FixedArray::make(size, b'\xee')
    assert_eq(@zlib.zlib_inflate(src, dst, work), status)
    for b in dst {
      assert_eq(b, b'\xdd')
    }
    for b in work {
      assert_eq(b, b'\xee')
    }
  }
}
