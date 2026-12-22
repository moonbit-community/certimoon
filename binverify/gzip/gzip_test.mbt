///|
let literal = b"\x1f\x8b\x08\x00\x00\xab\xcd\xef\x04\xff\x73\x04\x00\x8b\x9e\xd9\xd3\x01\x00\x00\x00"

///|
test "short buffers preempt decoding and leave all caller memory intact" {
  for (nw, nt) in [(0, 0), (4095, 8192), (4096, 8191), (4096, 0), (8, 9000)] {
    let work = FixedArray::make(nw, b'\xee')
    let table = FixedArray::make(nt, b'\xaf')
    let dst = FixedArray::make(4, b'.')
    for src in [b"", literal] {
      assert_eq(@gzip.gzip_inflate_member(src, dst, table, work), -4)
      assert_eq(@gzip.gzip_inflate(src, dst, table, work), -4)
      assert_eq(Bytes::from_array(work[:]), Bytes::make(nw, b'\xee'))
      assert_eq(Bytes::from_array(table[:]), Bytes::make(nt, b'\xaf'))
      assert_eq(Bytes::from_array(dst[:]), b"....")
    }
  }
}

///|
test "truncated and mismatched trailers have different publication rules" {
  let table = FixedArray::make(8200, b'\xab')
  assert_eq(@crc32.init_table(table), 0)
  let saved = Bytes::from_array(table[:])
  let dst = FixedArray::make(2, b'.')
  for i in 13..<21 {
    let work = FixedArray::make(4096, b'\xee')
    assert_eq(@gzip.gzip_inflate_member(literal[:i].to_owned(), dst, table, work), -1)
    assert_eq(Bytes::from_array(work[:8]), Bytes::make(8, b'\xee'))
    assert_eq(Bytes::from_array(dst[:]), b"A.")
  }
  let work = FixedArray::make(4096, b'\xee')
  let bad = literal[:20].to_owned() + b"\xff"
  assert_eq(@gzip.gzip_inflate_member(bad, dst, table, work), -7)
  assert_eq(Bytes::from_array(work[:16]), b"\x15\x00\x00\x00\x8b\x9e\xd9\xd3\x01\x00\x00\xff\x0a\x00\x00\x00")
  assert_eq(@gzip.gzip_inflate(literal + bad, dst, table, work), -7)
  assert_eq(work[0].to_int(), 42)
  assert_eq(work[12].to_int(), 31)
  assert_eq(@gzip.gzip_inflate(literal + literal, dst, table, work), 2)
  assert_eq(Bytes::from_array(dst[:]), b"AA")
  assert_eq(@gzip.gzip_inflate(literal + literal + literal, dst, table, work), -2)
  assert_eq(work[0].to_int(), 42)
  assert_eq(@gzip.gzip_inflate_member(literal + b"x", dst, table, work), 1)
  assert_eq(work[0].to_int(), 21)
  assert_eq(@gzip.gzip_inflate(literal + b"x", dst, table, work), -1)
  assert_eq(Bytes::from_array(table[:]), saved)
}
