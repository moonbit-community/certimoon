///|
#cfg(target="wasm")
test "stored streams have exact sizes and leave suffix bytes unread" {
  assert_eq(@zlib.deflate_bound(-1), -1)
  assert_eq(@zlib.deflate_bound(2147483647), -1)
  for n in [0, 1, 32767, 32768, 32769, 65536, 100000] {
    let src = Bytes::make(n, b'\xaf')
    let encoded = @zlib.encode(src, mode=Store).unwrap()
    assert_eq(encoded.length(), @zlib.deflate_bound(n))
    assert_true(@zlib.decode(encoded, n) == Ok(src))
    let result = @zlib.decode_prefix(encoded + b"suffix", n).unwrap()
    assert_eq(result.consumed, encoded.length())
    assert_eq(result.output, src)
  }
}

///|
#cfg(target="wasm")
test "FDICT distinguishes an empty dictionary from none and hashes all bytes" {
  for dict in [b"", b"prefix" + Bytes::make(32768, b'A')] {
    let src = b"dictionary"
    let encoded = @zlib.encode(src, dict~).unwrap()
    assert_eq(encoded.length(), @zlib.deflate_bound(src.length(), dict~))
    assert_eq(encoded.length(), @zlib.deflate_bound(src.length()) + 4)
    assert_true(@zlib.decode_with_dict(encoded, Some(dict), src.length()) == Ok(src))
    assert_true(@zlib.decode_with_dict(encoded, None, src.length()) is Err(NeedDictionary(_)))
  }
}

///|
#cfg(target="wasm")
test "Fast uses the suffix as history and the whole dictionary for DICTID" {
  let data = b"deflate uses a thirty-two kilobyte sliding window"
  let dict = Bytes::make(65536, b'x') + data
  let wire = @zlib.encode(data, mode=Fast, dict~).unwrap()
  assert_true(wire.length() <= 15)
  assert_true(@zlib.decode_with_dict(wire, Some(dict), data.length()) == Ok(data))
  assert_true(@zlib.decode_with_dict(wire, None, data.length()) is Err(NeedDictionary(_)))
  let dst = FixedArray::make(wire.length() - 1, b'!')
  let work = FixedArray::make(@zlib.encode_workspace_bytes(Fast), b'?')
  assert_eq(@zlib.deflate_into(data, dst, work, mode=Fast, dict~), -2)
  assert_eq(work[4].to_int(), wire.length() - 4)
  assert_eq(dst[dst.length() - 1], b'!')
}

///|
#cfg(target="wasm")
test "Standard checksums cover the entire dictionary and source" {
  assert_eq(@zlib.encode_workspace_bytes(Standard), 360512)
  let data = Bytes::make(100001, b'z')
  for dict in [b"", b"first" + Bytes::make(32768, b'z')] {
    let wire = @zlib.encode(data, mode=Standard, dict~).unwrap()
    assert_eq(wire[1], b' ')
    assert_eq(wire[6].to_int() & 6, 4)
    assert_true(@zlib.decode_with_dict(wire, Some(dict), data.length()) == Ok(data))
    assert_true(@zlib.decode_with_dict(wire, None, data.length()) is Err(NeedDictionary(_)))
    let dst = FixedArray::make(wire.length() - 1, b'?')
    let work = FixedArray::make(@zlib.ENCODE_STANDARD_WORKSPACE_BYTES, b'!')
    assert_eq(@zlib.deflate_into(data, dst, work, mode=Standard, dict~), -2)
    assert_eq(Bytes::from_array(dst[:wire.length() - 4]), wire[:wire.length() - 4].to_owned())
    for i in (wire.length() - 4)..<dst.length() { assert_eq(dst[i], b'?') }
  }
}
