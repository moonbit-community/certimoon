///|
fn control(work : FixedArray[Byte], i : Int) -> Int {
  work[i].to_int() | (work[i + 1].to_int() << 8) |
  (work[i + 2].to_int() << 16) | (work[i + 3].to_int() << 24)
}

///|
test "whole blocks and separate trailers are the commit boundaries" {
  let table = @crc32.Table::new().borrow_bytes()
  let src = Bytes::make(32769, b'a')
  for (fmt, header, trailer) in [(0, 0, 0), (1, 2, 4), (2, 6, 4), (3, 10, 8)] {
    let bound = header + 32779 + trailer
    for cap in [0, header, header + 32772, header + 32773, bound - 1, bound, bound + 1] {
      let work = FixedArray::make(67, b'\xee')
      let dst = FixedArray::make(cap, b'\xdd')
      let n = match fmt {
        0 => @deflate.deflate_raw(src, dst, 0, b"ignored", 1, work)
        3 => @deflate.gzip_deflate(src, dst, 0, table, work)
        _ => @deflate.zlib_deflate(src, dst, 0, b"", fmt - 1, work)
      }
      assert_eq(n, if cap >= bound { bound } else { -2 })
      let input = if cap < header + 32773 { 0 } else if cap < header + 32779 { 32768 } else { 32769 }
      let output = if cap < header { 0 } else if cap >= bound { bound } else {
        header + (if input == 0 { 0 } else if input == 32768 { 32773 } else { 32779 })
      }
      assert_eq(control(work, 0), input)
      assert_eq(control(work, 4), output)
      for i in 8..<24 { assert_eq(work[i], b'\x00') }
      for i in 24..<67 { assert_eq(work[i], b'\xee') }
      for i in output..<cap { assert_eq(dst[i], b'\xdd') }
    }
  }
}

///|
test "empty final block, invalid mode and short buffers" {
  let dst = FixedArray::make(5, b'\xdd')
  let work = FixedArray::make(64, b'\xee')
  let short = FixedArray::make(63, b'\xee')
  assert_eq(@deflate.deflate_raw(b"", dst, 1, b"", 0, short), -4)
  assert_eq(@deflate.zlib_deflate(b"", dst, -1, b"", 0, work), -1)
  assert_eq(@deflate.gzip_deflate(b"", dst, 1, FixedArray::make(8191, b'x'), work), -4)
  assert_eq(Bytes::from_array(dst[:]), Bytes::make(5, b'\xdd'))
  assert_eq(Bytes::from_array(work[:]), Bytes::make(64, b'\xee'))
  assert_eq(Bytes::from_array(short[:]), Bytes::make(63, b'\xee'))
  assert_eq(@deflate.deflate_raw(b"", dst, 0, b"", 0, work), 5)
  assert_eq(Bytes::from_array(dst[:]), b"\x01\x00\x00\xff\xff")
}

///|
test "Fast workspace precedence, canonical longest match and atomic commit" {
  let work = FixedArray::make(196672, b'!')
  let dst = FixedArray::make(512, b'?')
  let data = Bytes::make(259, b'A')
  for mode in [-1, 3, 99] {
    assert_eq(@deflate.deflate_raw(data, dst, mode, b"", 0, work), -1)
  }
  for n in [0, 63, 64, 196671] {
    let short = FixedArray::make(n, b'!')
    assert_eq(@deflate.zlib_deflate(data, dst, 1, b"", 0, short), -4)
    assert_eq(Bytes::from_array(short[:]), Bytes::make(n, b'!'))
  }
  assert_eq(Bytes::from_array(work[:]), Bytes::make(196672, b'!'))
  assert_eq(Bytes::from_array(dst[:]), Bytes::make(512, b'?'))
  let n = @deflate.deflate_raw(data, dst, 1, b"", 0, work)
  assert_eq(n, 4)
  assert_eq(control(work, 0), 259)
  assert_eq(control(work, 4), 4)
  assert_eq(control(work, 8), 0)
  assert_eq(control(work, 12), 0)
  assert_eq(control(work, 16), 2)
  assert_eq(control(work, 20), 1)
  assert_eq(control(work, 64), 65)
  assert_eq(control(work, 68), 285) // length 258 and distance one
  for i in 24..<64 { assert_eq(work[i], b'!') }
  let short = FixedArray::make(n - 1, b'?')
  assert_eq(@deflate.deflate_raw(data, short, 1, b"", 0, work), -2)
  assert_eq(Bytes::from_array(short[:]), Bytes::make(n - 1, b'?'))
  for i in 0..<24 { assert_eq(work[i], b'\x00') }
}

///|
test "Fast falls back byte-for-byte to Store for costly literals" {
  let data = Bytes::from_array(Array::makei(112, i => (i + 144).to_byte()))
  let dst = FixedArray::make(117, b'?')
  let work = FixedArray::make(196672, b'!')
  assert_eq(@deflate.deflate_raw(data, dst, 1, b"", 0, work), 117)
  assert_eq(control(work, 16), 112)
  assert_eq(control(work, 20), 0)
  assert_eq(Bytes::from_array(dst[:5]), b"\x01\x70\x00\x8f\xff")
  assert_eq(Bytes::from_array(dst[5:]), data)
}

///|
test "Standard workspace gates, exact dynamic preflight and untouched gaps" {
  let src = Bytes::make(10000, b'A')
  let dst = FixedArray::make(1024, b'?')
  for (mode, len, expected) in [(3, 63, -4), (3, 64, -1), (2, 64, -4),
                               (2, 196672, -4), (2, 360511, -4), (99, 360512, -1)] {
    let work = FixedArray::make(len, b'!')
    assert_eq(@deflate.deflate_raw(src, dst, mode, b"", 0, work), expected)
    assert_eq(Bytes::from_array(work[:]), Bytes::make(len, b'!'))
  }
  let work = FixedArray::make(360529, b'!')
  let table = FixedArray::make(8191, b'x')
  assert_eq(@deflate.gzip_deflate(src, dst, 3, table, work), -4)
  assert_eq(@deflate.gzip_deflate(src, dst, 2, table, work), -4)
  assert_eq(Bytes::from_array(work[:]), Bytes::make(360529, b'!'))
  assert_eq(Bytes::from_array(dst[:]), Bytes::make(1024, b'?'))
  let n = @deflate.deflate_raw(src, dst, 2, b"", 0, work)
  assert_true(n > 0 && n < 100)
  assert_eq(control(work, 0), 10000)
  assert_eq(control(work, 4), n)
  assert_eq(control(work, 8), 0)
  assert_eq(control(work, 12), 0)
  assert_eq(control(work, 20), 2)
  assert_eq(dst[0].to_int() & 7, 5)
  let short = FixedArray::make(n - 1, b'?')
  assert_eq(@deflate.deflate_raw(src, short, 2, b"", 0, work), -2)
  assert_eq(Bytes::from_array(short[:]), Bytes::make(n - 1, b'?'))
  for i in 0..<24 { assert_eq(work[i], b'\x00') }
  for (i, j) in [(24, 64), (196672 + 2 * 9998, 327744), (360512, 360529)] {
    assert_eq(Bytes::from_array(work[i:j]), Bytes::make(j - i, b'!'))
  }
  assert_eq(@deflate.deflate_raw(b"", dst, 2, b"", 0, work), 2)
  assert_eq(control(work, 20), 1)
}

///|
test "Standard reuses lazy and interior matches when fixed wins" {
  let work = FixedArray::make(360512, b'!')
  let dst = FixedArray::make(64, b'?')
  for (data, dict, count, first, last) in [
    (b"ABCDEFG", b"BCDEFG!ABC?", 2, 65, 260 | (6 << 14) | (3 << 19)),
    (b"ABCDEFG!BCDE", b"ABCDEFG?", 3, 261 | (5 << 14) | (1 << 19), 258 | (5 << 14)),
    (Bytes::make(258, b'x'), b"x", 1, 285, 285),
  ] {
    let n = @deflate.deflate_raw(data, dst, 2, dict, 1, work)
    assert_true(n > 0)
    assert_eq(control(work, 16), count)
    assert_eq(control(work, 20), 1)
    assert_eq(control(work, 64), first)
    assert_eq(control(work, 64 + 4 * (count - 1)), last)
    assert_eq(control(work, 196672) & 65535, 65535)
    let short = FixedArray::make(n - 1, b'?')
    assert_eq(@deflate.deflate_raw(data, short, 2, dict, 1, work), -2)
    assert_eq(Bytes::from_array(short[:]), Bytes::make(n - 1, b'?'))
    assert_eq(control(work, 64 + 4 * (count - 1)), last)
  }
}

///|
test "Standard indexes the final full-window trigram without aliasing the sentinel" {
  let data = Bytes::make(32768, b'x')
  let work = FixedArray::make(360512, b'!')
  let dst = FixedArray::make(32773, b'?')
  assert_true(@deflate.deflate_raw(data, dst, 2, Bytes::make(32768, b'x'), 1, work) > 0)
  let links = 196672
  assert_eq(control(work, links) & 65535, 65535)
  assert_eq(control(work, links + 2 * 65533) & 65535, 65532)
  assert_eq(control(work, links + 2 * 65534), 0x21212121)
  assert_eq(control(work, 64), 285)
}
