///|
const START = 1

///|
const BLOCK_HEADER = 2

///|
const STORED_HEADER = 3

///|
const STORED_PAYLOAD = 4

///|
const DYN_COUNTS = 5

///|
const DYN_WIDTHS = 6

///|
const DYN_RLE = 7

///|
const TOKENS = 8

///|
const MATCH_COPY = 9

///|
const DONE = 10

///|
const FAILED = 11

///|
const CL = 640

///|
const LL = 4096

///|
const DIST = 5120

///|
#inline
fn above(x : Int32, limit : Int32) -> Bool {
  x.reinterpret_as_uint() > limit.reinterpret_as_uint()
}

///|
/// Check the persistent words before even resetting the per-call counts.
/// The scratch table reader also bounds its rank before dereferencing it.
#borrow(s)
fn valid(s : FixedArray[Byte], phase : Int32) -> Bool {
  let bits = read(s, 52)
  let got = read(s, 68)
  let depth = read(s, 76)
  let h = read(s, 56)
  let n = read(s, 80)
  let sub = read(s, 108)
  if phase < START ||
    phase > FAILED ||
    read(s, 8) != 0 ||
    above(read(s, 16), 1) ||
    above(read(s, 20), 1) ||
    read(s, 24) != 0 ||
    read(s, 28) != 0 ||
    read(s, 36) != 0 ||
    read(s, 44) != 32768 ||
    above(bits, 7) ||
    above(read(s, 48), (1 << bits) - 1) ||
    above(h, 32768) ||
    above(read(s, 60), 32767) ||
    (h < 32768 && read(s, 60) != h) ||
    above(got, 15) ||
    above(read(s, 64), (1 << got) - 1) ||
    above(depth, 14) ||
    above(read(s, 72), (1 << depth) - 1) ||
    (got + depth > 0 && bits != 0) ||
    (got > 0 && depth > 0) ||
    above(sub, 4) ||
    above(read(s, 116), 13) ||
    above(read(s, 88), 286) ||
    above(read(s, 92), 32) ||
    above(read(s, 96), 19) ||
    above(read(s, 100), 318) ||
    above(n, 65535) ||
    above(read(s, 84), 32768) {
    return false
  }
  if phase == START {
    return h == 0 &&
      bits + got + depth == 0 &&
      read(s, 32) == 0 &&
      read(s, 16) == 0 &&
      read(s, 20) == 0 &&
      read(s, 40) == 0 &&
      sub == 0
  }
  if phase == DONE || phase == FAILED {
    return read(s, 32) == (if phase == DONE { 0 } else { -1 })
  }
  if read(s, 32) != 1 && read(s, 32) != 2 {
    return false
  }
  if phase == DYN_WIDTHS || phase == DYN_RLE {
    let i = read(s, 100)
    if read(s, 88) < 257 || read(s, 92) == 0 || read(s, 96) < 4 {
      return false
    }
    if phase == DYN_WIDTHS {
      return i < read(s, 96) && got < 3
    }
    let r = read(s, 104)
    return i < read(s, 88) + read(s, 92) &&
      (r == 0 || (r == 16 && i != 0) || r == 17 || r == 18)
  }
  if phase == MATCH_COPY {
    return n > 0 && n <= 258 && read(s, 84) > 0 && read(s, 84) <= h
  }
  if phase == STORED_PAYLOAD {
    return n > 0 && bits == 0 && got == 0
  }
  if phase == STORED_HEADER {
    return sub <= 1 && bits == 0
  }
  if phase == TOKENS {
    return (sub != 1 || !above(read(s, 112), 255)) &&
      (sub < 3 || (n >= 3 && n <= 258))
  }
  sub == 0 && got < (if phase == BLOCK_HEADER { 3 } else { 14 })
}

///|
/// The four Huffman phases share a 320-byte width vector. Fixed blocks
/// fill it directly. Dynamic RLE can span the alphabet boundary.
#borrow(s)
fn tables(s : FixedArray[Byte], nl : Int32, nd : Int32) -> Bool {
  width(s, 512) != 0 &&
  build(s, 256, nl, LL, 15, 0) != 0 &&
  build(s, 256 + nl, nd, DIST, 15, 1) != 0
}

///|
fn cl_order(i : Int32) -> Int32 {
  if i < 3 {
    16 + i
  } else if i == 3 {
    0
  } else if (i & 1) == 0 {
    6 + (i >> 1)
  } else {
    9 - (i >> 1)
  }
}

///|
/// Commit either a literal width or the expansion of a repeat code.
/// Return the next phase, or Failed if the run or either tree is invalid.
#borrow(s)
fn expand(s : FixedArray[Byte], sym : Int32, extra : Int32) -> Int32 {
  let i = read(s, 100)
  let nl = read(s, 88)
  let nd = read(s, 92)
  let k = if sym < 16 { 1 } else if sym == 18 { 11 + extra } else { 3 + extra }
  if i + k > nl + nd {
    return FAILED
  }
  let w = if sym < 16 { sym } else if sym == 16 { width(s, 255 + i) } else { 0 }
  fill(s, 256 + i, w, k)
  put(s, 100, i + k)
  if i + k < nl + nd {
    DYN_RLE
  } else if tables(s, nl, nd) {
    TOKENS
  } else {
    FAILED
  }
}

///|
#borrow(s)
fn advance(s : FixedArray[Byte], n : Int32) -> Unit {
  let h = read(s, 56) + n
  put(s, 56, if h > 32768 { 32768 } else { h })
  put(s, 60, (read(s, 60) + n) & 32767)
  put(s, 4, read(s, 4) + n)
  put(s, 40, read(s, 40) + n)
}

///|
#borrow(s)
fn end_block(s : FixedArray[Byte]) -> Int32 {
  if read(s, 16) == 1 {
    DONE
  } else {
    BLOCK_HEADER
  }
}

///|
#borrow(s)
fn report(s : FixedArray[Byte], phase : Int32, status : Int32) -> Int32 {
  put(s, 12, phase)
  put(s, 32, status)
  status
}

///|
/// Subphase +108 distinguishes LL, suspended literal, length extra,
/// distance code, and distance extra. No symbol is decoded twice.
#borrow(s, src)
fn token(s : FixedArray[Byte], src : Bytes, off : Int32, len : Int32) -> Int32 {
  let sub = read(s, 108)
  if sub == 0 {
    let sym = symbol(s, src, off, len, LL, 288)
    if sym == -1 {
      return 0
    }
    if sym < 0 || sym > 285 {
      return FAILED
    }
    if sym == 256 {
      return end_block(s)
    }
    if sym < 256 {
      put(s, 112, sym)
      put(s, 108, 1)
    } else {
      let i = sym - 257
      let k = if i < 8 || i == 28 { 0 } else { (i >> 2) - 1 }
      let base = if i < 8 {
        i + 3
      } else if i == 28 {
        258
      } else {
        3 + ((4 + (i & 3)) << k)
      }
      put(s, 112, base)
      put(s, 116, k)
      put(s, 108, 2)
    }
  } else if sub == 3 {
    let i = symbol(s, src, off, len, DIST, 32)
    if i == -1 {
      return 0
    }
    if i < 0 || i >= 30 {
      return FAILED
    }
    let k = if i < 4 { 0 } else { (i >> 1) - 1 }
    let base = if i < 4 { i + 1 } else { 1 + ((2 + (i & 1)) << k) }
    put(s, 112, base)
    put(s, 116, k)
    put(s, 108, 4)
  } else {
    let x = field(s, src, off, len, read(s, 116))
    if x < 0 {
      return 0
    }
    let v = read(s, 112) + x
    if sub == 2 {
      if v < 3 || v > 258 {
        return FAILED
      }
      put(s, 80, v)
      put(s, 108, 3)
    } else {
      if v < 1 || v > read(s, 56) {
        return FAILED
      }
      put(s, 84, v)
      put(s, 108, 0)
      return MATCH_COPY
    }
  }
  TOKENS
}

///|
/// A zero result means a partial field or Huffman prefix needs input.
/// Stored bytes are copied separately, after the two halves of LEN/NLEN.
#borrow(s, src)
fn header(
  s : FixedArray[Byte],
  src : Bytes,
  off : Int32,
  len : Int32,
  phase : Int32,
) -> Int32 {
  if phase == BLOCK_HEADER {
    let tag = field(s, src, off, len, 3)
    if tag < 0 {
      return 0
    }
    put(s, 16, tag & 1)
    if tag < 2 {
      put(s, 48, 0)
      put(s, 52, 0)
      return STORED_HEADER
    }
    if tag < 4 {
      fill(s, 256, 8, 144)
      fill(s, 400, 9, 112)
      fill(s, 512, 7, 24)
      fill(s, 536, 8, 8)
      fill(s, 544, 5, 32)
      return if tables(s, 288, 32) { TOKENS } else { FAILED }
    }
    return if tag < 6 { DYN_COUNTS } else { FAILED }
  }
  if phase == STORED_HEADER {
    let n = field(s, src, off, len, 16)
    if n < 0 {
      return 0
    }
    if read(s, 108) == 0 {
      put(s, 80, n)
      put(s, 108, 1)
      return STORED_HEADER
    }
    put(s, 108, 0)
    if n + read(s, 80) != 65535 {
      return FAILED
    }
    return if n == 65535 { end_block(s) } else { STORED_PAYLOAD }
  }
  if phase == DYN_COUNTS {
    let counts = field(s, src, off, len, 14)
    if counts < 0 {
      return 0
    }
    let nl = 257 + (counts & 31)
    if nl > 286 {
      return FAILED
    }
    put(s, 88, nl)
    put(s, 92, 1 + ((counts >> 5) & 31))
    put(s, 96, 4 + (counts >> 10))
    put(s, 100, 0)
    fill(s, 576, 0, 19)
    return DYN_WIDTHS
  }
  if phase == DYN_WIDTHS {
    let w = field(s, src, off, len, 3)
    if w < 0 {
      return 0
    }
    let i = read(s, 100)
    fill(s, 576 + cl_order(i), w, 1)
    put(s, 100, i + 1)
    if i + 1 < read(s, 96) {
      return DYN_WIDTHS
    }
    if build(s, 576, 19, CL, 7, 0) == 0 {
      return FAILED
    }
    put(s, 100, 0)
    return DYN_RLE
  }
  let mut r = read(s, 104)
  if r == 0 {
    r = symbol(s, src, off, len, CL, 19)
    if r == -1 {
      return 0
    }
    if r < 0 || r > 18 || (r == 16 && read(s, 100) == 0) {
      return FAILED
    }
    if r < 16 {
      return expand(s, r, 0)
    }
    put(s, 104, r)
  }
  let k = if r == 16 { 2 } else if r == 17 { 3 } else { 7 }
  let extra = field(s, src, off, len, k)
  if extra < 0 {
    return 0
  }
  put(s, 104, 0)
  expand(s, r, extra)
}

///|
#borrow(state, src, dst, dict, _crc_table)
pub fn inflate_step(
  state : FixedArray[Byte],
  src : Bytes,
  src_off : Int32,
  src_len : Int32,
  dst : FixedArray[Byte],
  dst_off : Int32,
  dst_cap : Int32,
  dict : Bytes,
  has_dict : Int32,
  _crc_table : FixedArray[Byte],
  eof : Int32,
) -> Int32 {
  if state.length() < 40960 {
    return -8
  }
  let mut phase = read(state, 12)
  if !valid(state, phase) ||
    src_off < 0 ||
    src_len < 0 ||
    src_off > src.length() - src_len ||
    dst_off < 0 ||
    dst_cap < 0 ||
    dst_off > dst.length() - dst_cap ||
    above(eof, 1) {
    return -1
  }
  put(state, 0, 0)
  put(state, 4, 0)
  if phase == FAILED {
    return -1
  }
  if phase == DONE {
    return 0
  }
  if phase == START {
    if has_dict != 0 {
      let n = dict.length()
      let k = if n > 32768 { 32768 } else { n }
      copy(state, 8192, dict, n - k, k)
      put(state, 56, k)
      put(state, 60, k & 32767)
    }
    phase = BLOCK_HEADER
  }
  // EOF describes the end of the offered slice. On backpressure the
  // caller can repartition its unconsumed suffix before offering it again.
  put(state, 20, eof)
  // Every pass consumes bits, emits bytes, completes a bounded subphase,
  // or stops. An EOB is allowed to finish even at exact output capacity.
  for ;; {
    if phase == DONE {
      return report(state, DONE, 0)
    }
    if phase == FAILED {
      return report(state, FAILED, -1)
    }
    let used = read(state, 0)
    let out = read(state, 4)
    let pos = read(state, 60)
    if phase == STORED_PAYLOAD {
      if used == src_len {
        break
      }
      if out == dst_cap {
        return report(state, phase, 2)
      }
      let n = read(state, 80)
      let k = n.min(src_len - used).min(dst_cap - out).min(32768 - pos)
      copy(dst, dst_off + out, src, src_off + used, k)
      copy(state, 8192 + pos, src, src_off + used, k)
      put(state, 0, used + k)
      put(state, 80, n - k)
      advance(state, k)
      if k == n {
        phase = end_block(state)
      }
    } else if phase == MATCH_COPY || (phase == TOKENS && read(state, 108) == 1) {
      if out == dst_cap {
        return report(state, phase, 2)
      }
      if phase == MATCH_COPY {
        let n = read(state, 80)
        let k = n.min(dst_cap - out)
        emit(state, dst, dst_off + out, pos, read(state, 84), 0, k)
        advance(state, k)
        put(state, 80, n - k)
        if n == k {
          phase = TOKENS
        }
      } else {
        emit(state, dst, dst_off + out, pos, 0, read(state, 112), 1)
        advance(state, 1)
        put(state, 108, 0)
      }
    } else {
      let next = if phase == TOKENS {
        token(state, src, src_off, src_len)
      } else {
        header(state, src, src_off, src_len, phase)
      }
      if next == 0 {
        break
      }
      phase = next
    }
  }
  if read(state, 20) == 0 {
    report(state, phase, 1)
  } else {
    report(state, FAILED, -1)
  }
}
