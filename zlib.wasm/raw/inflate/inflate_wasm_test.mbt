///|
#cfg(target="wasm")
test "raw subranges use absolute input positions and output-relative history" {
  let src = b"xyz\x73\x04\x02\x00suffix"
  for (end, cap, window, status, output) in [
    (7, 4, 32768, 4, b"AAAA"),
    (6, 4, 32768, -1, b"AAAA"),
    (7, 3, 32768, -2, b"A..."),
    (7, 4, 0, -1, b"A..."),
  ] {
    let work = FixedArray::make(4100, b'\xaa')
    let dst = FixedArray::make(9, b'.')
    let n = @inflate.inflate_raw(
      src, 3, end, dst, 2, cap, src, 0, window, work, 4096,
    )
    assert_eq(n, status)
    assert_eq(Bytes::from_array(dst[:]), b".." + output + b"...")
    assert_eq(Bytes::from_array(work[:8]), Bytes::make(8, b'\xaa'))
    if status >= 0 {
      assert_eq(Bytes::from_array(work[4092:4096]), b"\x07\x00\x00\x00")
    }
    assert_eq(Bytes::from_array(work[4096:]), Bytes::make(4, b'\xaa'))
  }
}

///|
#cfg(target="wasm")
test "short declared work length protects a larger backing array" {
  let src = b"xyz\x03\x00"
  let dst = FixedArray::make(6, b'.')
  let work = FixedArray::make(4096, b'\xaa')
  assert_eq(
    @inflate.inflate_raw(src, 3, 5, dst, 2, 4, src, 0, 32768, work, 4095),
    -4,
  )
  assert_eq(Bytes::from_array(dst[:]), b"......")
  assert_eq(Bytes::from_array(work[:]), Bytes::make(4096, b'\xaa'))
}
