///|
fn inflate(
  src : Bytes,
  dst : FixedArray[Byte],
  size~ : Int32 = @inflate.WORKSPACE_BYTES,
) -> Int32 {
  let work = FixedArray::make(size, b'\xee')
  @zlib.zlib_inflate(src, dst, work)
}

///|
test "Python level 0, empty block, multiple blocks, padding and trailing bytes" {
  let abc = b"\x78\x01\x01\x03\x00\xfc\xffABC\x01\x8d\x00\xc7"
  let multi = b"\x78\x9c\xf8\x01\x00\xfe\xffA\x00\x00\x00\xff\xff\x01\x02\x00\xfd\xffBC\x01\x8d\x00\xc7"
  let empty = b"\x78\x01\x01\x00\x00\xff\xff\x00\x00\x00\x01"
  for (src, output) in [(abc, b"ABC"), (empty, b""), (multi, b"ABC")] {
    let n = output.length()
    for i in 0..<src.length() {
      assert_eq(inflate(src[:i].to_owned(), FixedArray::make(n, b'\xdd')), -1)
    }
    for cap in [n, n + 2] {
      let dst = FixedArray::make(cap, b'\xdd')
      let work = FixedArray::make(4099, b'\xee')
      let input = src + b"\x99\x88"
      assert_eq(@zlib.zlib_inflate(input, dst, work), n)
      assert_eq(input, src + b"\x99\x88")
      assert_eq(Bytes::from_array(dst[:n]), output)
      for i in n..<cap {
        assert_eq(dst[i], b'\xdd')
      }
      assert_eq(work[0].to_int(), src.length())
      for i in 1..<4 {
        assert_eq(work[i], b'\x00')
      }
      for i in 0..<4 {
        assert_eq(work[4 + i], src[src.length() - 1 - i])
      }
      assert_eq(Bytes::from_array(work[8:4092]), Bytes::make(4084, b'\xee'))
      for i in 0..<4 {
        assert_eq(work[4092+i].to_int(), ((src.length()-4) >> (8*i)) & 255)
      }
      assert_eq(Bytes::from_array(work[4096:]), Bytes::make(3, b'\xee'))
    }
  }
  let dst = FixedArray::make(2, b'\xdd')
  assert_eq(inflate(abc, dst), @inflate.STATUS_OUTPUT_FULL)
  assert_eq(Bytes::from_array(dst[:]), b"\xdd\xdd")
  assert_eq(inflate(multi, dst), @inflate.STATUS_OUTPUT_FULL)
  assert_eq(Bytes::from_array(dst[:]), b"A\xdd")
}

///|
test "validation precedes capacity and never commits a partial command" {
  for
    (src, size, status) in [
      (b"", 0, -4),
      (b"\x78\x20", 4095, -4),
      (b"\x78\x20", 4096, -3),
      (b"\x78\x21", 4096, -1),
      (b"\x79\x18", 4096, -1),
      (b"\x88\x1c", 4096, -1),
      (b"\x78\x01\x03", 4096, -1),
      (b"\x78\x01\x05", 4096, -1),
      (b"\x78\x01\x07", 4096, -1),
      (b"\x78\x01\x01\x03\x00\xfd\xffABC", 4096, -1),
      (b"\x78\x01\x01\x03\x00\xfc\xffAB", 4096, -1),
      (b"\x78\x01\x01\x03\x00\xfc\xffABC", 4096, -2),
    ] {
    let dst = FixedArray::make(2, b'\xdd')
    let work = FixedArray::make(size, b'\xee')
    assert_eq(@zlib.zlib_inflate(src, dst, work), status)
    assert_eq(Bytes::from_array(dst[:]), b"\xdd\xdd")
    assert_eq(Bytes::from_array(work[:]), Bytes::make(size, b'\xee'))
  }
  let dst = FixedArray::make(3, b'\xdd')
  let corrupt = b"\x78\x01\x01\x03\x00\xfc\xffABC\x01\x8d\x00\xc6"
  assert_eq(inflate(corrupt, dst), @inflate.STATUS_INVALID)
  assert_eq(Bytes::from_array(dst[:]), b"ABC")
}

///|
test "12000 maximal bytes require two full NMAX chunks and a tail" {
  // Python zlib.compress(b'\xff' * 12000, 0), including its big-endian checksum.
  let payload = Bytes::make(12000, b'\xff')
  let src = b"\x78\x01\x01\xe0\x2e\x1f\xd1" + payload + b"\x09\xb1\xb3\xd3"
  let dst = FixedArray::make(12001, b'\xdd')
  let work = FixedArray::make(4096, b'\xee')
  assert_eq(@zlib.zlib_inflate(src, dst, work), 12000)
  assert_eq(Bytes::from_array(dst[:12000]), payload)
  assert_eq(dst[12000], b'\xdd')
  assert_eq(Bytes::from_array(work[:8]), b"\xeb\x2e\x00\x00\xd3\xb3\xb1\x09")
}

///|
test "fixed codes, both length 258 encodings, mixed blocks and trailer alignment" {
  let zero = b"\x78\x9c\xfb\xff\x7f\x40\xc0\xf7\x1f\x03\x63\x2f\x26\x00\x00\x00\x00\x00\x00"
  let large = b"\x78\x01\x73\x74\x1c" +
    b"\x05\xa3\x60\x14\x8c\x82\x51\x30\x0a\x46\xc1\x28\x18" +
    b"\x05\xa3\x60\x14\x8c\x82\x51\x30\x0a\x46\xc1\x28\x18" +
    b"\x05\xa3\x60\x14\x8c\x82\x51\x30\x0a\x46\xc1\x28\x18" +
    b"\x05\xa3\x60\x14\x8c\x82\x51\x30\x0a\x46\xc1\x28\x18" +
    b"\x05\xa3\x60\x14\x8c\x82\x51\x30\x0a\x46\xc1\x28\x18" +
    b"\x05\xa3\x60\x14\x8c\x82\x51\x30\x0a\x06\x1e\x00\x00\x9d\xd7\xe7\x86"
  for
    (src, output) in [
      (b"\x78\x9c\x03\x00\x00\x00\x00\x01", b""),
      (b"\x78\x9c\x03\xfc\x00\x00\x00\x01", b""),
      (b"\x78\x9c\x73\x04\x00\x00\x42\x00\x42", b"A"),
      (b"\x78\x9c\x73\x04\x02\x00\x02\x8e\x01\x05", b"AAAA"),
      (b"\x78\x9c\x00\x01\x00\xfe\xffA\x03\x02\x00\x02\x8e\x01\x05", b"AAAA"),
      // The next header begins at bit 18, immediately after the first EOB.
      (b"\x78\x01\x72\x04\x0c\x08\x00\x02\x8e\x01\x05", b"AAAA"),
      (b"\x78\x01\x72\x04\x04\x02\x00\xfd\xffBC\x01\x8d\x00\xc7", b"ABC"),
      (b"\x78\x9c\x73\x1c\x05\x00\x67\xf8\x41\xc4", Bytes::make(259, b'A')),
      (b"\x78\x9c\x73\x1c\xf9\x00\x00\x67\xf8\x41\xc4", Bytes::make(259, b'A')),
      (
        zero,
        Bytes::make(119, b'\xff') + b"\xf7\xf8" + Bytes::make(136, b'\xff'),
      ),
      (large, Bytes::make(12000, b'A')),
    ] {
    let n = output.length()
    for i in 0..<src.length() {
      assert_eq(inflate(src[:i].to_owned(), FixedArray::make(n, b'\xdd')), -1)
    }
    if n > 0 {
      assert_eq(inflate(src, FixedArray::make(n - 1, b'\xdd')), -2)
    }
    let dst = FixedArray::make(n, b'\xdd')
    let work = FixedArray::make(@inflate.WORKSPACE_BYTES, b'\xee')
    assert_eq(@zlib.zlib_inflate(src + b"tail", dst, work), n)
    assert_eq(Bytes::from_array(dst[:]), output)
    for i in 0..<4 {
      assert_eq(work[i].to_int(), (src.length() >> (8 * i)) & 255)
      assert_eq(work[i + 4], src[src.length() - 1 - i])
    }
    assert_eq(
      Bytes::from_array(work[8:4092]),
      Bytes::make(4084, b'\xee'),
    )
    let bad = src[:src.length() - 1].to_owned() +
      Bytes::make(1, src[src.length() - 1] ^ b'\x01')
    let corrupt = FixedArray::make(n, b'\xdd')
    assert_eq(inflate(bad, corrupt), -1)
    assert_eq(Bytes::from_array(corrupt[:]), output)
  }
}

///|
test "invalid codes and history precede capacity, matches are atomic" {
  for
    src in [
      b"\x78\x01\x1b\x03\x00\x00\x00\x00\x01", // 286
       b"\x78\x01\x1b\x07\x00\x00\x00\x00\x01", // 287
       b"\x78\x01\x03\x3e\x00\x00\x00\x00\x01", // distance code 30
       b"\x78\x01\x03\x7e\x00\x00\x00\x00\x01", // distance code 31
       b"\x78\x9c\x03\x02\x00\x00\x00\x00\x01", // empty history
    ] {
    for cap in [0, 4] {
      let dst = FixedArray::make(cap, b'\xdd')
      assert_eq(inflate(src, dst), -1)
      assert_eq(Bytes::from_array(dst[:]), Bytes::make(cap, b'\xdd'))
    }
  }
  let dst = FixedArray::make(3, b'\xdd')
  assert_eq(inflate(b"\x78\x9c\x73\x04\x02\x00\x02\x8e\x01\x05", dst), -2)
  assert_eq(Bytes::from_array(dst[:]), b"A\xdd\xdd")
  // CINFO=0 permits 256 bytes, even with a longer stored history.
  let head = b"\x08\x1d\x00\x01\x01\xfe\xfe" + Bytes::make(257, b'A')
  let good = head + b"\x03\xfa\x1f\x00\xa9\xfd\x42\x05"
  let bad = head + b"\x03\x06\x00\x00\xa9\xfd\x42\x05"
  let dst = FixedArray::make(260, b'\xdd')
  assert_eq(inflate(bad, dst), -1)
  assert_eq(Bytes::from_array(dst[:]), Bytes::make(257, b'A') + b"\xdd\xdd\xdd")
  assert_eq(inflate(bad, FixedArray::make(257, b'\xdd')), -1)
  assert_eq(inflate(good, dst), 260)
  assert_eq(Bytes::from_array(dst[:]), Bytes::make(260, b'A'))
}

///|
test "dynamic trees, dirty scratch, singleton branches and atomic overflow" {
  // Python levels 6 and 9 follow the two EOB cases and a distance-1 match.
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
    let dst = FixedArray::make(n + 1, b'\xdd')
    let short = FixedArray::make(4095, b'\xaa')
    assert_eq(@zlib.zlib_inflate(src, dst, short), -4)
    assert_eq(Bytes::from_array(short[:]), Bytes::make(4095, b'\xaa'))
    assert_eq(Bytes::from_array(dst[:]), Bytes::make(n + 1, b'\xdd'))
    for fill in [b'\xaa', b'\xff'] {
      let work = FixedArray::make(4096, fill)
      assert_eq(@zlib.zlib_inflate(src + b"tail", dst, work), n)
      assert_eq(Bytes::from_array(dst[:n]), output)
      assert_eq(dst[n], b'\xdd')
      assert_eq(work[0].to_int(), src.length())
      assert_eq(Bytes::from_array(work[1:4]), b"\x00\x00\x00")
      for i in 0..<4 {
        assert_eq(work[4 + i], src[src.length() - 1 - i])
      }
    }
    assert_eq(inflate(src, FixedArray::make(n, b'\xdd')), n)
    if n > 0 {
      let short_dst = FixedArray::make(n - 1, b'\xdd')
      assert_eq(inflate(src, short_dst), -2)
      if n == 4 {
        assert_eq(Bytes::from_array(short_dst[:]), b"A\xdd\xdd")
      }
    }
    for i in 0..<src.length() {
      assert_eq(inflate(src[:i].to_owned(), dst), -1)
    }
    let bad = src[:src.length() - 1].to_owned() +
      Bytes::make(1, src[src.length() - 1] ^ b'\x01')
    assert_eq(inflate(bad, dst), -1)
  }
  assert_eq(
    inflate(
      b"\x78\x01\x05\xc0\x81\x08\x00\x00\x00\x00\x20\x7f\xeb\x0b\x00\x00\x00\x01",
      FixedArray::make(0, b'\xdd'),
    ),
    -1,
  )
}

///|
test "a short dynamic literal commits at EOF and a short EOB leaves the trailer intact" {
  // Seven one-bit As followed by the two-bit EOB. The first four As
  // are already complete at byte 17, with no full root index left.
  let src = b"\x78\x01\x0d\xe0\xb7\x0d\x00\x00\x0c\xc3\x30\xdc\xc6\xff\x9f\x92\x08\x08\x07\x23\x01\xc8"
  let work = FixedArray::make(4096, b'\xff')
  let dst = FixedArray::make(8, b'\xdd')
  assert_eq(@zlib.zlib_inflate(src[:17].to_owned(), dst, work), -1)
  assert_eq(Bytes::from_array(dst[:]), b"AAAA\xdd\xdd\xdd\xdd")
  assert_eq(inflate(src[:17].to_owned(), FixedArray::make(3, b'\xdd')), -2)
  assert_eq(@zlib.zlib_inflate(src[:18].to_owned(), dst, work), -1)
  assert_eq(Bytes::from_array(dst[:]), b"AAAAAAA\xdd")
  assert_eq(Bytes::from_array(work[:8]), Bytes::make(8, b'\xff'))
  assert_eq(@zlib.zlib_inflate(src + src, dst, work), 7)
  assert_eq(Bytes::from_array(work[:8]), b"\x16\x00\x00\x00\xc8\x01\x23\x07")
}

///|
test "a stored history followed by one overlapping fixed match commits atomically" {
  for
    (src, history, output) in [
      (
        b"\x78\x01\x00\x01\x00\xfe\xffA\x83\x03\x00\x0e\x01\x02\x8b", 1, b"AAAAAAAAAA",
      ),
      (
        b"\x78\x01\x00\x02\x00\xfd\xffAB\x83\x42\x00\x0b\x8a\x02\x4e", 2, b"ABABABABA",
      ),
      (
        b"\x78\x01\x00\x03\x00\xfc\xffABC\x03\x23\x00\x09\x4a\x02\x10", 3, b"ABCABCAB",
      ),
      (
        b"\x78\x01\x00\x04\x00\xfb\xffABCD\x03\x61\x00\x09\x58\x02\x15", 4, b"ABCDABCD",
      ),
      (
        b"\x78\x01\x00\x05\x00\xfa\xffABCDE\x83\x13\x00\x1b\x6b\x03\xa9", 5, b"ABCDEABCDEABCD",
      ),
      (
        b"\x78\x01\x00\x07\x00\xf8\xffABCDEFG\x83\x51\x00\x1f\xb4\x03\xfa", 7, b"ABCDEFGABCDEFGA",
      ),
      (
        b"\x78\x01\x00\x08\x00\xf7\xffABCDEFGH\x83\xd1\x00\x24\x20\x04\x49", 8, b"ABCDEFGHABCDEFGH",
      ),
    ] {
    let n = output.length()
    let dst = FixedArray::make(n + 3, b'\xdd')
    assert_eq(inflate(src, dst), n)
    assert_eq(Bytes::from_array(dst[:]), output + b"\xdd\xdd\xdd")
    let short = FixedArray::make(n - 1, b'\xdd')
    assert_eq(inflate(src, short), -2)
    assert_eq(Bytes::from_array(short[:history]), output[:history].to_owned())
    assert_eq(
      Bytes::from_array(short[history:]),
      Bytes::make(n - 1 - history, b'\xdd'),
    )
  }
}

///|
test "an unreduced seed composes across a SIMD chunk and a scalar tail" {
  let bytes = Bytes::make(5553, b'\xff')
  assert_eq(@zlib.adler32_update(-1, bytes, 0, 0), 0x000e000e)
  let next = @zlib.adler32_update(-1, bytes, 0, 5552)
  assert_eq(
    @zlib.adler32_update(next, bytes, 5552, 1),
    @zlib.adler32_update(-1, bytes, 0, 5553),
  )
}

///|
test "request and retry preserve prior metadata until a complete trailer" {
  let src = b"\x78\x20\x01\x8d\x00\xc7\x83\x21\x00\x09\x4a\x02\x10"
  let work = FixedArray::make(4096, b'\xaa')
  let dst = FixedArray::make(8, b'\xdd')
  for (dict, flag, status) in [(b"", 0, -5), (b"ABD", 1, -6)] {
    assert_eq(@zlib.zlib_inflate_dict(src, dst, dict, flag, work), status)
    assert_eq(Bytes::from_array(work[:8]), Bytes::make(8, b'\xaa'))
    assert_eq(Bytes::from_array(work[8:12]), b"\xc7\x00\x8d\x01")
    assert_eq(Bytes::from_array(work[12:]), Bytes::make(4084, b'\xaa'))
    assert_eq(Bytes::from_array(dst[:]), Bytes::make(8, b'\xdd'))
  }
  assert_eq(@zlib.zlib_inflate_dict(src, dst, b"ABC", -1, work), 8)
  assert_eq(Bytes::from_array(dst[:]), b"ABCABCAB")
  assert_eq(Bytes::from_array(work[:8]), b"\x0d\x00\x00\x00\x10\x02\x4a\x09")
}
