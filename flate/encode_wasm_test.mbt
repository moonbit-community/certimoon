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

///|
#cfg(target="wasm")
test "Fast flushes the final partial byte and reuses history across blocks" {
  assert_eq(@flate.encode_workspace_bytes(Store), 64)
  assert_eq(@flate.encode_workspace_bytes(Fast), 196672)
  assert_eq(@flate.encode(b"", mode=Fast).unwrap(), b"\x03\x00")
  for n in [1, 2, 3, 259, 32768, 32769, 131073] {
    let data = Bytes::make(n, b'a')
    let wire = @flate.encode(data, mode=Fast).unwrap()
    if n >= 259 { assert_true(wire.length() < n / 10) }
    let r = @flate.decode_prefix(wire + b"tail", n).unwrap()
    assert_eq(r.consumed, wire.length())
    assert_eq(r.output, data)
  }
  let data = b"MoonBit: fixed literal/length and distance trees"
  let dict = Bytes::make(40000, b'.') + data
  let wire = @flate.encode(data, mode=Fast, dict~).unwrap()
  assert_true(wire.length() <= 5)
  assert_true(@flate.decode_with_dict(wire, dict, data.length()) == Ok(data))
}

///|
#cfg(target="wasm")
test "Standard raw dynamic blocks and preset history" {
  assert_eq(@flate.encode_workspace_bytes(Standard), 360512)
  assert_eq(@flate.ENCODE_STANDARD_WORKSPACE_BYTES, 360512)
  assert_eq(@flate.encode(b"", mode=Standard).unwrap(), b"\x03\x00")
  let data = Bytes::make(131073, b'A')
  let wire = @flate.encode(data, mode=Standard).unwrap()
  assert_eq(wire[0].to_int() & 6, 4)
  assert_true(wire.length() < @flate.encode(data, mode=Fast).unwrap().length())
  let decoded = @flate.decode_prefix(wire + b"suffix", data.length()).unwrap()
  assert_eq(decoded.output, data)
  assert_eq(decoded.consumed, wire.length())
  let dict = Bytes::make(40000, b'x') + b"preset history"
  let src = b"preset history" + data
  let compressed = @flate.encode(src, mode=Standard, dict~).unwrap()
  assert_true(@flate.decode_with_dict(compressed, dict, src.length()) == Ok(src))
}
