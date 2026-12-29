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

///|
#cfg(target="wasm")
test "dynamic members honor capacity, boundaries and invalid branches" {
  for
    (src, output) in [
      (
        b"\x78\x01\x05\xc0\x81\x08\x00\x00\x00\x00\x20\x7f\xeb\x03\x00\x00\x00\x01",
        b"",
      ),
      (
        b"\x78\x01\x05\xc0\x81\x08\x00\x00\x00\x00\x20\x7f\xeb\x07\x00\x00\x00\x01",
        b"",
      ),
      (
        b"\x78\x01\x0d\xe0\xb7\x0d\x00\x00\x0c\xc3\x30\xdc\xc6\xff\x9f\x92\x68\x01\x02\x8e\x01\x05",
        b"AAAA",
      ),
      (
        b"\x78\x9c\xed\xc1\x31\x01\x00\x00\x00\xc2\xa0\x6c\xeb\x5f\xca\x1a\x1e\x40\x01\x00\x00\xef\x06\xc0\x53\xf9\xd7",
        Bytes::make(3000, b'A'),
      ),
      (
        b"\x78\xda\xed\xc1\x31\x01\x00\x00\x00\xc2\xa0\x6e\xeb\x1f\xca\x12\x9e\x40\x01\x00" +
        Bytes::make(66, b'\x00') +
        b"\x6f\x03\x60\x25\x82\xfb",
        Bytes::make(70000, b'B'),
      ),
    ] {
    let n = output.length()
    assert_true(@zlib.decode(src, n) == Ok(output))
    assert_true(
      @zlib.decode_prefix(src + src, n) ==
      Ok({ output, consumed: src.length(), }),
    )
    if n > 0 {
      assert_true(@zlib.decode(src, n - 1) == Err(OutputFull))
    }
    for i in 0..<src.length() {
      assert_true(@zlib.decode(src[:i].to_owned(), n) == Err(Invalid))
    }
  }
  assert_true(
    @zlib.decode(
      b"\x78\x01\x05\xc0\x81\x08\x00\x00\x00\x00\x20\x7f\xeb\x0b\x00\x00\x00\x01",
      0,
    ) ==
    Err(Invalid),
  )
}

///|
#cfg(target="wasm")
test "short EOB, canonical fallback at depths 9 through 15 and unaligned word copies" {
  let short = b"\x78\x01\x0d\xe0\xb7\x0d\x00\x00\x0c\xc3\x30\xdc\xc6\xff\x9f\x92\x08\x08\x07\x23\x01\xc8"
  // Complete tree with one literal at each depth and a 15-bit EOB.
  let deep = b"\x78\x01\x05\xe0\xfd\x93\x24\x49\x92\x24\xc9\x22\xb1\xa8\x79\x64\xf5\xec\xbd\xff\xff\xcf\x7d\xa0\xdd\xfb\x7e\x7f\xff\xfe\xfb\xdf\xff\xfd\xbf\xff\xef\xff\xf7\xff\x07\x02\x3f\x00\x6a"
  let wide = b"\x78\x01\x00\x05\x00\xfa\xffABCDE\x83\x13\x00\x1b\x6b\x03\xa9"
  for
    (src, output) in [
      (short, b"AAAAAAA"),
      (deep, b"\x00\x01\x02\x03\x04\x05\x06\x07\x08\x09\x0a\x0b\x0c\x0d\x0e"),
      (wide, b"ABCDEABCDEABCD"),
    ] {
    let n = output.length()
    assert_true(@zlib.decode(src, n) == Ok(output))
    assert_true(
      @zlib.decode_prefix(src + short, n) ==
      Ok({ output, consumed: src.length(), }),
    )
    assert_true(@zlib.decode(src, n - 1) == Err(OutputFull))
    assert_true(
      @zlib.decode(src[:src.length() - 4].to_owned(), n) == Err(Invalid),
    )
  }
  assert_true(@zlib.decode(short[:17].to_owned(), 3) == Err(OutputFull))
}

///|
#cfg(target="wasm")
test "FDICT distinguishes discovery, wrong, empty and matching dictionaries" {
  let stream = b"\x78\x20\x01\x8d\x00\xc7\x83\x21\x00\x09\x4a\x02\x10"
  assert_true(@zlib.decode_with_dict(stream, None, 8) == Err(NeedDictionary(0x018d00c7U)))
  assert_true(@zlib.decode_with_dict(stream, Some(b""), 8) == Err(WrongDictionary(0x018d00c7U)))
  assert_true(@zlib.decode_with_dict(stream, Some(b"ABC"), 7) == Err(OutputFull))
  assert_true(@zlib.decode_prefix_with_dict(stream + b"tail", Some(b"ABC"), 8) ==
    Ok({ output: b"ABCABCAB", consumed: 13, }))
  assert_true(@zlib.decode_with_dict(b"\x78\x20\x00\x00\x00\x01\x03\x00\x00\x00\x00\x01", Some(b""), 0) == Ok(b""))
  let bad = b"\x78\x9c\x03\x00\x00\x00\x00\x00"
  assert_true(@zlib.decode_with_dict(bad, None, 0) == Err(ChecksumMismatch))
  assert_true(@zlib.decode(bad, 0) == Err(Invalid))
}
