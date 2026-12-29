///|
#cfg(target="wasm")
test "stored streams have exact sizes and leave suffix bytes unread" {
  assert_eq(@gzip.deflate_bound(-1), -1)
  assert_eq(@gzip.deflate_bound(2147483647), -1)
  for n in [0, 1, 32767, 32768, 32769, 65536, 100000] {
    let src = Bytes::make(n, b'\xaf')
    let encoded = @gzip.encode(src, mode=Store).unwrap()
    assert_eq(encoded.length(), @gzip.deflate_bound(n))
    assert_true(@gzip.decode(encoded, n) == Ok(src))
    let result = @gzip.decode_prefix(encoded + b"suffix", n).unwrap()
    assert_eq(result.consumed, encoded.length())
    assert_eq(result.output, src)
  }
}

///|
#cfg(target="wasm")
test "Fast overlapping copies, member boundary and short scratch" {
  let data = Bytes::make(100001, b'X')
  let wire = @gzip.encode(data, mode=Fast).unwrap()
  assert_true(wire.length() < 1024)
  let r = @gzip.decode_prefix(wire + b"suffix", data.length()).unwrap()
  assert_eq(r.consumed, wire.length())
  assert_eq(r.output, data)
  let dst = FixedArray::make(wire.length(), b'!')
  let work = FixedArray::make(@gzip.ENCODE_FAST_WORKSPACE_BYTES - 1, b'?')
  assert_eq(@gzip.deflate_into(data, dst, @crc32.Table::new(), work, mode=Fast), -4)
  assert_eq(work[0], b'?')
  assert_eq(dst[0], b'!')
}

///|
#cfg(target="wasm")
test "Standard commits a dynamic member including CRC and ISIZE" {
  assert_eq(@gzip.encode_workspace_bytes(Standard), 360512)
  let data = Bytes::make(65537, b'k')
  let wire = @gzip.encode(data, mode=Standard).unwrap()
  assert_eq(wire[10].to_int() & 6, 4)
  let result = @gzip.decode_prefix(wire + b"suffix", data.length()).unwrap()
  assert_eq(result.output, data)
  assert_eq(result.consumed, wire.length())
  let dst = FixedArray::make(wire.length(), b'?')
  let work = FixedArray::make(@gzip.ENCODE_STANDARD_WORKSPACE_BYTES - 1, b'!')
  assert_eq(@gzip.deflate_into(data, dst, @crc32.Table::new(), work, mode=Standard), -4)
  assert_eq(work[0], b'!')
  assert_eq(dst[0], b'?')
}
