///|
fn field(state : FixedArray[Byte], offset : Int32) -> Int32 {
  state[offset].to_int() |
  (state[offset + 1].to_int() << 8) |
  (state[offset + 2].to_int() << 16) |
  (state[offset + 3].to_int() << 24)
}

///|
test "all init errors and size gates are atomic" {
  for
    (n, format, mode, has, status) in [
      (0, -1, 1, 0, -8),
      (98655, 0, 0, 0, -8),
      (98656, -1, 1, 0, -1),
      (98656, 0, 3, 0, -1),
      (98656, 2, 2, -1, -1),
      (295263, 1, 1, 0, -8),
      (459103, 1, 2, 1, -8),
    ] {
    let state = FixedArray::make(n, b'?')
    assert_eq(
      @stream_encode.deflate_init(state, format, mode, b"a", has),
      status,
    )
    assert_eq(Bytes::from_array(state[:]), Bytes::make(n, b'?'))
  }
}

///|
test "step rejects invalid slices, action, undersized state and gzip scratch before any write" {
  let dst = FixedArray::make(4, b'!')
  let table = FixedArray::make(8191, b'x')
  for
    (format, mode, n, off, count, start, cap, action, status) in [
      (0, 0, 98655, 0, 1, 0, 4, 0, -8),
      (0, 1, 295263, 0, 1, 0, 4, 0, -8),
      (0, 2, 459103, 0, 1, 0, 4, 0, -8),
      (2, 0, 98656, 0, 1, 0, 4, 1, -4),
      (1, 0, 98656, 1, 1, 0, 4, 0, -1),
      (1, 0, 98656, 0, 1, -1, 4, 0, -1),
      (1, 0, 98656, 0, 1, 1, 4, 0, -1),
      (1, 0, 98656, 0, 1, 0, 4, 3, -1),
      (1, 0, 98656, 0, 1, 0, 4, -1, -1),
      (-1, 0, 98656, 0, 0, 0, 0, 0, -1),
    ] {
    let state = FixedArray::make(n, b'\x00')
    if format >= 0 && n >= 98656 {
      assert_eq(@stream_encode.deflate_init(state, format, 0, b"", 0), 0)
      state[28] = mode.to_byte()
    }
    let before = Bytes::from_array(state[:])
    assert_eq(
      @stream_encode.deflate_step(
        state, b"x", off, count, dst, start, cap, table, action,
      ),
      status,
    )
    assert_eq(Bytes::from_array(state[:]), before)
    assert_eq(Bytes::from_array(dst[:]), b"!!!!")
  }
}

///|
test "pre-staged framing, draining finish, and idempotent Done" {
  let table = @crc32.Table::new().borrow_bytes()
  let dst = FixedArray::make(1, b'?')
  for (mode, n) in [(0, 98656), (1, 295264), (2, 459104)] {
    for (format, has, header) in [(0, 0, 0), (1, 0, 2), (1, 1, 6), (2, 0, 10)] {
      let state = FixedArray::make(n, b'!')
      assert_eq(
        @stream_encode.deflate_init(state, format, mode, b"abc", has),
        0,
      )
      assert_eq(field(state, 8), if has == 1 { 0x024d0127 } else { 0 })
      assert_eq(field(state, 68), header)
      assert_eq(field(state, 56), 3 * has)
      if has == 1 {
        assert_eq(Bytes::from_array(state[33021:33024]), b"abc")
      }
      assert_eq(
        @stream_encode.deflate_step(state, b"", 0, 0, dst, 0, 0, table, 1),
        2,
      )
      assert_eq(field(state, 4), 0)
      for ;; {
        if field(state, 12) == 2 {
          let before = dst[0]
          assert_eq(
            @stream_encode.deflate_step(state, b"x", 0, 1, dst, 0, 1, table, 1),
            -1,
          )
          assert_eq(
            @stream_encode.deflate_step(state, b"", 0, 0, dst, 0, 1, table, 0),
            -1,
          )
          assert_eq(dst[0], before)
        }
        let rc = @stream_encode.deflate_step(
          state, b"", 0, 0, dst, 0, 1, table, 1,
        )
        assert_eq(field(state, 32), rc)
        assert_eq(field(state, 4), 1)
        if rc == 0 {
          break
        }
        assert_eq(rc, 2)
      }
      assert_eq(field(state, 12), 3)
      assert_eq(
        @stream_encode.deflate_step(state, b"", 0, 0, dst, 0, 1, table, 1),
        0,
      )
      assert_eq(field(state, 4), 0)
      assert_eq(
        @stream_encode.deflate_step(state, b"x", 0, 1, dst, 0, 1, table, 1),
        -1,
      )
    }
  }
}

///|
test "an exact block can still be final after empty pushes" {
  let state = FixedArray::make(98656, b'?')
  let table = FixedArray::make(0, b'\x00')
  let dst = FixedArray::make(32773, b'!')
  let block = Bytes::make(32768, b'Q')
  assert_eq(@stream_encode.deflate_init(state, 0, 0, b"", 0), 0)
  for chunk in [block, b"", b""] {
    assert_eq(
      @stream_encode.deflate_step(
        state,
        chunk,
        0,
        chunk.length(),
        dst,
        0,
        0,
        table,
        0,
      ),
      1,
    )
    assert_eq(field(state, 0), chunk.length())
    assert_eq(field(state, 4), 0)
    assert_eq(field(state, 60), 32768)
  }
  assert_eq(
    @stream_encode.deflate_step(
      state,
      b"",
      0,
      0,
      dst,
      0,
      dst.length(),
      table,
      1,
    ),
    0,
  )
  assert_eq(field(state, 4), 32773)
  assert_eq(Bytes::from_array(dst[:]), b"\x01\x00\x80\xff\x7f" + block)
}

///|
test "a new byte resolves a full block before consuming the byte" {
  let state = FixedArray::make(98656, b'?')
  let table = FixedArray::make(0, b'\x00')
  let dst = FixedArray::make(32779, b'!')
  let block = Bytes::make(32768, b'Q')
  assert_eq(@stream_encode.deflate_init(state, 0, 0, b"", 0), 0)
  assert_eq(
    @stream_encode.deflate_step(state, block, 0, 32768, dst, 0, 0, table, 0),
    1,
  )
  assert_eq(
    @stream_encode.deflate_step(state, b"Z", 0, 1, dst, 0, 0, table, 1),
    2,
  )
  assert_eq(field(state, 0), 0)
  assert_eq(field(state, 4), 0)
  assert_eq(field(state, 56), 32768)
  assert_eq(field(state, 60), 0)
  assert_eq(field(state, 68), 32773)
  assert_eq(Bytes::from_array(state[256:33024]), block)
  assert_eq(
    @stream_encode.deflate_step(state, b"Z", 0, 1, dst, 0, 32773, table, 1),
    2,
  )
  assert_eq(field(state, 0), 1)
  assert_eq(field(state, 4), 32773)
  assert_eq(field(state, 12), 2)
  assert_eq(
    @stream_encode.deflate_step(state, b"", 0, 0, dst, 32773, 6, table, 1),
    0,
  )
  assert_eq(
    Bytes::from_array(dst[:]),
    b"\x00\x00\x80\xff\x7f" + block + b"\x01\x01\x00\xfe\xffZ",
  )
}

///|
test "SyncFlush slides short blocks, survives 1-byte backpressure, and rejects bad retry" {
  let table = @crc32.Table::new().borrow_bytes()
  for (mode, n) in [(0, 98656), (1, 295264), (2, 459104)] {
    for (format, has) in [(0, 0), (1, 0), (1, 1), (2, 0)] {
      let state = FixedArray::make(n, b'!')
      assert_eq(
        @stream_encode.deflate_init(state, format, mode, b"DICT", has),
        0,
      )
      let out : Array[Byte] = []
      let dst = FixedArray::make(1, b'?')
      // Flush a short chunk (5 bytes) with 1-byte output backpressure.
      let mut off = 0
      let chunk1 = b"hello"
      for ;; {
        let rc = @stream_encode.deflate_step(
          state,
          chunk1,
          off,
          chunk1.length() - off,
          dst,
          0,
          1,
          table,
          2,
        )
        off += field(state, 0)
        if field(state, 4) == 1 {
          out.push(dst[0])
        }
        if field(state, 12) == 4 {
          // While FLUSHING, Continue, Finish, and non-empty input must all fail atomically.
          assert_eq(
            @stream_encode.deflate_step(state, b"", 0, 0, dst, 0, 1, table, 0),
            -1,
          )
          assert_eq(
            @stream_encode.deflate_step(state, b"", 0, 0, dst, 0, 1, table, 1),
            -1,
          )
          assert_eq(
            @stream_encode.deflate_step(state, b"x", 0, 1, dst, 0, 1, table, 2),
            -1,
          )
        }
        if rc == 4 {
          break
        }
        assert_eq(rc, 2)
      }
      assert_eq(off, 5)
      assert_eq(field(state, 12), 1)
      assert_eq(field(state, 56), 4 * has + 5)
      assert_eq(field(state, 60), 0)
      assert_eq(field(state, 52), 0)
      let flushed1 = Bytes::from_array(out[:])
      assert_eq(
        flushed1[flushed1.length() - 4:].to_owned(),
        b"\x00\x00\xff\xff",
      )
      // Empty back-to-back SyncFlush then Finish with a second chunk.
      let dst2 = FixedArray::make(32800, b'\x00')
      assert_eq(
        @stream_encode.deflate_step(state, b"", 0, 0, dst2, 0, 32800, table, 2),
        4,
      )
      assert_eq(field(state, 4), 5)
      assert_eq(Bytes::from_array(dst2[:5]), b"\x00\x00\x00\xff\xff")
      assert_eq(
        @stream_encode.deflate_step(
          state, b" world", 0, 6, dst2, 0, 32800, table, 1,
        ),
        0,
      )
      assert_eq(field(state, 12), 3)
    }
  }
}

///|
test "gzip ISIZE wraps at the 32-bit boundary" {
  let state = FixedArray::make(98656, b'?')
  let table = @crc32.Table::new().borrow_bytes()
  let dst = FixedArray::make(24, b'!')
  assert_eq(@stream_encode.deflate_init(state, 2, 0, b"", 0), 0)
  // Represent the low size word after 2^32 - 1 bytes, avoiding a 4 GiB fixture.
  for j in 40..<44 {
    state[j] = b'\xff'
  }
  assert_eq(
    @stream_encode.deflate_step(state, b"Z", 0, 1, dst, 0, 24, table, 1),
    0,
  )
  assert_eq(field(state, 40), 0)
  assert_eq(field(dst, 20), 0)
}
