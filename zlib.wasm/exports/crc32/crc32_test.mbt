///|
test "signed i32 exports, unaligned input and dirty storage" {
  let small = FixedArray::make(8191, b'\xaa')
  assert_eq(@crc32.crc32_init_table(small), -4)
  assert_eq(Bytes::from_array(small[:]), Bytes::make(8191, b'\xaa'))
  let table = FixedArray::make(8195, b'\xaa')
  assert_eq(@crc32.crc32_init_table(table), 0)
  assert_eq(Bytes::from_array(table[8192:]), b"\xaa\xaa\xaa")
  let saved = Bytes::from_array(table[:])
  let data = b"!123456789?"
  assert_eq(@crc32.crc32_update(-1, b"", 0, 0, table), -1)
  assert_eq(@crc32.crc32_update(0, data, 1, 9, table).reinterpret_as_uint(), 0xcbf43926U)
  for i in 0..=9 {
    let seed = @crc32.crc32_update(0, data, 1, i, table)
    assert_eq(@crc32.crc32_update(seed, data, 1 + i, 9 - i, table).reinterpret_as_uint(), 0xcbf43926U)
  }
  assert_eq(Bytes::from_array(table[:]), saved)
}
