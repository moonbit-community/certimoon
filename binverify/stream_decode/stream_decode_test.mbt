///|
fn word(s : FixedArray[Byte], i : Int32) -> Int32 {
  s[i].to_int() |
  (s[i + 1].to_int() << 8) |
  (s[i + 2].to_int() << 16) |
  (s[i + 3].to_int() << 24)
}

///|
test "init changes only the first 256 bytes, and rejection is atomic" {
  let t = FixedArray::make(0, b'!')
  for
    (n, f, err) in [
      (0, 1, -8),
      (40959, 0, -8),
      (40960, 3, -1),
      (40961, 99, -1),
      (40960, -1, -1),
    ] {
    let s = FixedArray::make(n, b'?')
    assert_eq(@stream_decode.inflate_init(s, f), err)
    assert_eq(
      @stream_decode.inflate_step(s, b"", 0, 0, t, 0, 0, b"", 0, t, 0),
      err,
    )
    assert_eq(Bytes::from_array(s[:]), Bytes::make(n, b'?'))
  }
  let s = FixedArray::make(40961, b'?')
  assert_eq(@stream_decode.inflate_init(s, 0), 0)
  for i in 0..<64 {
    assert_eq(
      word(s, 4 * i),
      if i == 3 {
        1
      } else if i == 11 {
        32768
      } else {
        0
      },
    )
  }
  assert_eq(Bytes::from_array(s[256:]), Bytes::make(40961 - 256, b'?'))
  assert_eq(@stream_decode.inflate_init(s, 1), 0)
  assert_eq(word(s, 12), 12)
  assert_eq(word(s, 24), 1)
  assert_eq(word(s, 36), 1)
  assert_eq(word(s, 44), 32768)
  assert_eq(@stream_decode.inflate_init(s, 2), 0)
  assert_eq(word(s, 12), 15)
  assert_eq(word(s, 24), 2)
  assert_eq(word(s, 36), 0)
  assert_eq(word(s, 44), 32768)
}

///|
test "invalid slices, eof and damaged control words preserve all memory" {
  let s = FixedArray::make(40960, b'?')
  let d = FixedArray::make(8, b'!')
  let t = FixedArray::make(1, b't')
  assert_eq(@stream_decode.inflate_init(s, 0), 0)
  let step = (i, j, k, l, e) => {
    @stream_decode.inflate_step(s, b"\x03\x00", i, j, d, k, l, b"x", 1, t, e)
  }
  for
    (i, j, k, l, e) in [
      (-1, 0, 0, 0, 0),
      (2, 1, 0, 0, 0),
      (1, -1, 0, 0, 0),
      (0, 2, -1, 1, 1),
      (0, 2, 8, 1, 1),
      (0, 2, 0, -1, 1),
      (0, 2, 0, 1, 2),
      (0, 2, 0, 1, -1),
    ] {
    let before = Bytes::from_array(s[:])
    assert_eq(step(i, j, k, l, e), -1)
    assert_eq(Bytes::from_array(s[:]), before)
  }
  for
    i in [
      8, 12, 16, 20, 24, 28, 32, 36, 44, 48, 52, 56, 60, 64, 68, 72, 76, 88, 92,
      96, 100, 108, 116,
    ] {
    let v = s[i + 3]
    s[i + 3] = b'\xff'
    let before = Bytes::from_array(s[:])
    assert_eq(step(0, 2, 0, 8, 1), -1)
    assert_eq(Bytes::from_array(s[:]), before)
    s[i + 3] = v
  }
  assert_eq(step(0, 2, 0, 8, 1), 0)
  assert_eq(Bytes::from_array(d[:]), b"!!!!!!!!")
  assert_eq(t[0], b't')
}

///|
test "history is seeded once, wraps, and copies overlap one byte at a time" {
  let s = FixedArray::make(40960, b'?')
  let dst = FixedArray::make(3, b'!')
  let t = FixedArray::make(0, b'?')
  assert_eq(@stream_decode.inflate_init(s, 0), 0)
  let dict = Bytes::make(39999, b'x') + b"z"
  assert_eq(
    @stream_decode.inflate_step(s, b"", 0, 0, dst, 1, 0, dict, -1, t, 0),
    1,
  )
  assert_eq(word(s, 56), 32768)
  assert_eq(word(s, 60), 0)
  assert_eq(s[40959], b'z')
  let src = b"\x03\x02\x00tail"
  let mut i = 0
  for j in 0..<4 {
    let rc = @stream_decode.inflate_step(
      s,
      src,
      i,
      7 - i,
      dst,
      1,
      if j == 0 {
        0
      } else {
        1
      },
      b"a",
      1,
      t,
      1,
    )
    assert_eq(rc, if j == 3 { 0 } else { 2 })
    i += word(s, 0)
    assert_eq(word(s, 4), if j == 0 { 0 } else { 1 })
    assert_eq(word(s, 40), j)
    assert_eq(word(s, 60), j)
    assert_true(word(s, 52) < 8 && word(s, 48) < 1 << word(s, 52))
  }
  assert_eq(i, 3)
  assert_eq(Bytes::from_array(s[8192:8195]), b"zzz")
  assert_eq(Bytes::from_array(dst[:]), b"!z!")
  assert_eq(
    @stream_decode.inflate_step(s, src, i, 4, dst, 0, 3, b"", 0, t, 0),
    0,
  )
  assert_eq(word(s, 0) + word(s, 4), 0)
}

///|
test "bad block and truncated calls stay failed until reset" {
  let s = FixedArray::make(40960, b'?')
  let d = FixedArray::make(8, b'!')
  let t = FixedArray::make(0, b'?')
  for
    raw in [b"", b"\x07", b"\x01\x00\x00\xff\x00", b"\x03\x02\x00", b"\x73\x04"] {
    assert_eq(@stream_decode.inflate_init(s, 0), 0)
    assert_eq(
      @stream_decode.inflate_step(
        s,
        raw,
        0,
        raw.length(),
        d,
        0,
        8,
        b"",
        0,
        t,
        1,
      ),
      -1,
    )
    assert_eq(word(s, 12), 11)
    assert_eq(word(s, 32), -1)
    let before = Bytes::from_array(d[:])
    assert_eq(
      @stream_decode.inflate_step(s, b"\x03\x00", 0, 2, d, 0, 8, b"", 0, t, 0),
      -1,
    )
    assert_eq(word(s, 0) + word(s, 4), 0)
    assert_eq(Bytes::from_array(d[:]), before)
  }
}
