///|
#cfg(target="wasm")
test "decode_prefix counts a partial last byte and skips trailing streams" {
  let next = b"\x03\x00"
  for (stream, out) in [
    (b"\x03\xfc", b""),
    (b"\x73\x04\x02\x00", b"AAAA"),
    (b"\x01\x03\x00\xfc\xffABC", b"ABC"),
    (b"\x00\x01\x00\xfe\xffA\x03\x02\x00", b"AAAA"),
    (b"\x73\x1c\x05\x00", Bytes::make(259, b'A')),
    (b"\x0d\xe0\xb7\x0d\x00\x00\x0c\xc3\x30\xdc\xc6\xff\x9f\x92\x68\x01", b"AAAA"),
  ] {
    let n = out.length()
    assert_true(@flate.decode(stream, n) == Ok(out))
    assert_true(
      @flate.decode_prefix(stream + next, n + 17) ==
      Ok({ output: out, consumed: stream.length() }),
    )
    assert_true(@flate.decode(stream, n - 1) == Err(OutputFull))
    for i in 0..<stream.length() {
      assert_true(@flate.decode(stream[:i].to_owned(), n) == Err(Invalid))
    }
  }
}

///|
#cfg(target="wasm")
test "reserved block, bad stored length and distance with no history" {
  for src in [b"", b"\x07", b"\x01\x00\x00\xff\x00", b"\x03\x02\x00"] {
    assert_true(@flate.decode_prefix(src, 0) == Err(Invalid))
  }
  assert_true(@flate.decode(b"\x03", -1) == Err(OutputFull))
}

///|
#cfg(target="wasm")
test "a single match can span dictionary and overlapping output" {
  let raw = b"\x83\x21\x00"
  assert_true(@flate.decode_with_dict(raw, b"ABC", 8) == Ok(b"ABCABCAB"))
  assert_true(@flate.decode_with_dict(raw, b"BC", 8) == Err(Invalid))
  assert_true(@flate.decode_with_dict(raw, b"ABC", 7) == Err(OutputFull))
  assert_true(@flate.decode_prefix_with_dict(raw + b"tail", b"ABC", 10) ==
    Ok({ output: b"ABCABCAB", consumed: 3, }))
}
