///|
#cfg(target="wasm")
test "decode and decode_prefix honor output limits and member boundaries" {
  let stream = b"\x78\x01\x01\x03\x00\xfc\xffABC\x01\x8d\x00\xc7trailing"
  assert_true(@zlib.decode(stream, 3) == Ok(b"ABC"))
  assert_true(
    @zlib.decode_prefix(stream, 2147483647) ==
    Ok({ output: b"ABC", consumed: 14, }),
  )
  assert_true(@zlib.decode(stream, 2) == Err(OutputFull))
  assert_true(@zlib.decode(stream, -1) == Err(OutputFull))
  assert_true(@zlib.decode(b"\x78\x20", 0) == Err(UnsupportedDictionary))
  assert_true(@zlib.decode(b"\x78\x01\x03", 0) == Err(Invalid))
  assert_true(
    @zlib.decode(b"\x78\x01\x01\x00\x00\xff\xff\x00\x00\x00\x01", 0) == Ok(b""),
  )
}
