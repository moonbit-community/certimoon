///|
#cfg(target="wasm")
test "stored streams have exact sizes and leave suffix bytes unread" {
  assert_eq(@flate.deflate_bound(-1), -1)
  assert_eq(@flate.deflate_bound(2147483647), -1)
  for n in [0, 1, 32767, 32768, 32769, 65536, 100000] {
    let src = Bytes::make(n, b'\xaf')
    let encoded = @flate.encode(src, mode=Store).unwrap()
    assert_eq(encoded.length(), @flate.deflate_bound(n))
    assert_true(@flate.decode(encoded, n) == Ok(src))
    let result = @flate.decode_prefix(encoded + b"suffix", n).unwrap()
    assert_eq(result.consumed, encoded.length())
    assert_eq(result.output, src)
  }
}
