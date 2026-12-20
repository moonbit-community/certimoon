///|
#cfg(target="wasm")
test "decode and decode_prefix honor output limits and member boundaries" {
  let stream = b"\x78\x01\x01\x03\x00\xfc\xffABC\x01\x8d\x00\xc7trailing"
  assert_true(@zlib.decode(stream, 3) == Ok(b"ABC"))
  assert_true(
    @zlib.decode_prefix(stream, 1024) == Ok({ output: b"ABC", consumed: 14, }),
  )
  assert_true(@zlib.decode(stream, 2) == Err(OutputFull))
  assert_true(@zlib.decode(stream, -1) == Err(OutputFull))
  assert_true(@zlib.decode(b"\x78\x20", 0) == Err(UnsupportedDictionary))
  assert_true(@zlib.decode(b"\x78\x01\x03", 0) == Err(Invalid))
  assert_true(
    @zlib.decode(b"\x78\x01\x01\x00\x00\xff\xff\x00\x00\x00\x01", 0) == Ok(b""),
  )
}

///|
#cfg(target="wasm")
test "fixed expansion honors max_output and stops at the first trailer" {
  let next = b"\x78\x9c\x03\x00\x00\x00\x00\x01"
  assert_true(@zlib.decode(next, 0) == Ok(b""))
  for
    (src, output) in [
      (b"\x78\x9c\x73\x04\x02\x00\x02\x8e\x01\x05", b"AAAA"),
      (b"\x78\x9c\x00\x01\x00\xfe\xffA\x03\x02\x00\x02\x8e\x01\x05", b"AAAA"),
      (b"\x78\x01\x72\x04\x0c\x08\x00\x02\x8e\x01\x05", b"AAAA"),
      (b"\x78\x01\x72\x04\x04\x02\x00\xfd\xffBC\x01\x8d\x00\xc7", b"ABC"),
      (b"\x78\x9c\x73\x1c\x05\x00\x67\xf8\x41\xc4", Bytes::make(259, b'A')),
      (b"\x78\x9c\x73\x1c\xf9\x00\x00\x67\xf8\x41\xc4", Bytes::make(259, b'A')),
      (
        b"\x78\x9c\xfb\xff\x7f\x40\xc0\xf7\x1f\x03\x63\x2f\x26\x00\x00\x00\x00\x00\x00",
        Bytes::make(119, b'\xff') + b"\xf7\xf8" + Bytes::make(136, b'\xff'),
      ),
    ] {
    let n = output.length()
    assert_true(
      @zlib.decode_prefix(src + next, n) ==
      Ok({ output, consumed: src.length(), }),
    )
    assert_true(@zlib.decode(src, n - 1) == Err(OutputFull))
    for i in 0..<src.length() {
      assert_true(@zlib.decode(src[:i].to_owned(), n) == Err(Invalid))
    }
  }
  assert_true(
    @zlib.decode(b"\x78\x9c\x03\x02\x00\x00\x00\x00\x01", 0) == Err(Invalid),
  )
  assert_true(
    @zlib.decode(b"\x78\x9c\x73\x04\x02\x00\x02\x8e\x01\x04", 4) == Err(Invalid),
  )
}
