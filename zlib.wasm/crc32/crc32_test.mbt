///|
fn bitwise(seed : UInt, data : BytesView) -> UInt {
  let mut c = seed.lnot()
  for b in data {
    c = c ^ b.to_uint()
    for _ in 0..<8 {
      c = if (c & 1) == 1 { (c >> 1) ^ 0xedb88320 } else { c >> 1 }
    }
  }
  c.lnot()
}

///|
test "empty, check value and streaming" {
  assert_eq(@crc32.checksum(b""), 0U)
  assert_eq(@crc32.checksum(b"123456789"), 0xcbf43926U)
  assert_eq(@crc32.update(@crc32.checksum(b"123"), b"456789"), 0xcbf43926U)
  assert_eq(@crc32.update(0xffffffff, b""), 0xffffffffU)
}

///|
test "unaligned slices and streaming with arbitrary seeds" {
  let table = @crc32.Table::new()
  let data = Bytes::makei(81, i => (i * 173 + 9).to_byte())
  for off in 0..<16 {
    for len in 0..=64 {
      let view = data[off:off + len]
      assert_eq(table.checksum(view), bitwise(0, view))
      for seed in [0U, 0x80000000U, 0xffffffffU, 0xcbf43926U] {
        let expected = bitwise(seed, view)
        assert_eq(table.update(seed, view), expected)
        let a = len / 3
        let b = len * 2 / 3
        let crc = table.update(table.update(seed, view[:a]), view[a:b])
        assert_eq(table.update(crc, view[b:]), expected)
      }
    }
  }
}

///|
test "caller-owned table, dirty suffix and short buffers" {
  for n in [0, 1, 4096, 8191] {
    let table = FixedArray::make(n, b'\xaa')
    assert_eq(@crc32.init_table(table), -4)
    assert_eq(Bytes::from_array(table[:]), Bytes::make(n, b'\xaa'))
  }
  let table = FixedArray::make(@crc32.TABLE_BYTES + 1, b'\xaa')
  assert_eq(@crc32.init_table(table), 0)
  assert_eq(@crc32.update_bytes(0, b"!123456789?", 1, 9, table), 0xcbf43926U)
  assert_eq(table[@crc32.TABLE_BYTES], b'\xaa')
}
