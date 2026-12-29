///|
test "adler32 known vectors and chunked streaming" {
  assert_eq(@adler32.checksum(b""), 0x00000001U)
  assert_eq(@adler32.checksum(b"Wikipedia"), 0x11e60398U)
  assert_eq(@adler32.checksum(b"123456789"), 0x091e01deU)
  // Chunked update matches one-shot across SIMD 16-byte and NMAX=5552 boundaries.
  let data = Bytes::makei(6000, i => (i * 31 + 7).to_byte())
  let full = @adler32.checksum(data[:])
  let mut acc = 1U
  acc = @adler32.update(acc, data[:13])
  acc = @adler32.update(acc, data[13:1024])
  acc = @adler32.update(acc, data[1024:5560])
  acc = @adler32.update(acc, data[5560:])
  assert_eq(acc, full)
}
