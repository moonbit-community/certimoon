///|
test "runtime: table-driven crc32 matches the IEEE check values" {
  assert_eq(@crc32_table.crc32(b""), 0U)
  assert_eq(@crc32_table.crc32(b"a"), 0xE8B7BE43U)
  assert_eq(@crc32_table.crc32(b"123456789"), 0xCBF43926U)
  assert_eq(
    @crc32_table.crc32(b"The quick brown fox jumps over the lazy dog"),
    0x414FA339U,
  )
}
