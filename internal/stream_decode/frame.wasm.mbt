///|
const ZLIB_HDR = 12

///|
const ZLIB_DICTID = 13

///|
const ZLIB_NEED_DICT = 14

///|
const GZIP_FIXED = 15

///|
const GZIP_XLEN = 16

///|
const GZIP_EXTRA = 17

///|
const GZIP_NAME = 18

///|
const GZIP_COMMENT = 19

///|
const GZIP_HCRC = 20

///|
const ZLIB_TRAILER = 21

///|
const GZIP_TRAILER = 22

///|
/// Check persistent control words before resetting the per-call counts.
#borrow(s)
fn valid(s : FixedArray[Byte], format : Int32, phase : Int32) -> Bool {
  let bits = read(s, 52)
  let got = read(s, 68)
  let depth = read(s, 76)
  let h = read(s, 56)
  let n = read(s, 80)
  let sub = read(s, 108)
  let win = read(s, 44)
  let status = read(s, 32)
  if phase < START ||
    phase > GZIP_TRAILER ||
    above(format, 2) ||
    read(s, 28) != 0 ||
    above(read(s, 16), 1) ||
    above(read(s, 20), 1) ||
    win == 0 ||
    above(win, 32768) ||
    (format != 1 && win != 32768) ||
    (format == 0 && (read(s, 8) != 0 || read(s, 36) != 0)) ||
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
  if phase == DONE {
    return status == 0
  }
  if phase == FAILED {
    return status == -1 || (format != 0 && status == -7)
  }
  if phase == START {
    return format == 0 &&
      h == 0 &&
      bits + got + depth == 0 &&
      status == 0 &&
      read(s, 16) == 0 &&
      read(s, 20) == 0 &&
      read(s, 40) == 0 &&
      sub == 0
  }
  if phase <= MATCH_COPY {
    if status != 1 && status != 2 {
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
      return n > 0 &&
        n <= 258 &&
        read(s, 84) > 0 &&
        read(s, 84) <= h &&
        read(s, 84) <= win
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
    return sub == 0 && got < (if phase == BLOCK_HEADER { 3 } else { 14 })
  }
  if phase == ZLIB_TRAILER {
    return format == 1 && status == 1 && !above(read(s, 124), 3)
  }
  if phase == GZIP_TRAILER {
    return format == 2 && status == 1 && !above(read(s, 124), 7)
  }
  // All header phases precede raw DEFLATE: clean raw state required.
  if h != 0 ||
    bits + got + depth != 0 ||
    read(s, 16) != 0 ||
    read(s, 40) != 0 ||
    sub != 0 {
    return false
  }
  if phase <= ZLIB_NEED_DICT {
    if format != 1 || read(s, 36) != 1 {
      return false
    }
    let cnt = read(s, 124)
    if phase == ZLIB_HDR {
      return !above(cnt, 1) &&
        !above(read(s, 128), 255) &&
        (if cnt == 0 { status == 0 || status == 1 } else { status == 1 })
    }
    if phase == ZLIB_DICTID {
      return !above(cnt, 3) && status == 1
    }
    return status == 3 || status == -6
  }
  // Gzip header phases (15..20).
  if format != 2 || read(s, 36) != 0 || above(read(s, 120), 31) {
    return false
  }
  let cnt = read(s, 124)
  if phase == GZIP_FIXED {
    return !above(cnt, 9) &&
      (if cnt == 0 { status == 0 || status == 1 } else { status == 1 })
  }
  if status != 1 {
    return false
  }
  if phase == GZIP_XLEN || phase == GZIP_HCRC {
    return !above(cnt, 1) && !above(read(s, 128), 255)
  }
  if phase == GZIP_EXTRA {
    let rem = read(s, 132)
    return rem > 0 && !above(rem, 65535)
  }
  true
}

///|
#borrow(state, dict)
fn seed_ring(state : FixedArray[Byte], dict : Bytes) -> Unit {
  let n = dict.length()
  let k = if n > 32768 { 32768 } else { n }
  copy(state, 8192, dict, n - k, k)
  put(state, 56, k)
  put(state, 60, k & 32767)
}

///|
/// Advance Zlib header phases (12..14). Returns 0 when ready to enter
/// BLOCK_HEADER, or a final step status (1, 3, -1, -6).
#borrow(state, src, dict)
fn zlib_header(
  state : FixedArray[Byte],
  src : Bytes,
  src_off : Int32,
  src_len : Int32,
  dict : Bytes,
  has_dict : Int32,
  eof : Int32,
) -> Int32 {
  let mut phase = read(state, 12)
  let mut used = 0
  if phase == ZLIB_HDR {
    let mut cnt = read(state, 124)
    let mut cmf = read(state, 128)
    if cnt == 0 {
      if used == src_len {
        return if eof == 0 {
          report(state, ZLIB_HDR, 1)
        } else {
          report(state, FAILED, -1)
        }
      }
      cmf = byte_at(src, src_off + used)
      used += 1
      put(state, 0, used)
      if (cmf & 15) != 8 || (cmf >> 4) > 7 {
        return report(state, FAILED, -1)
      }
      cnt = 1
      put(state, 124, 1)
      put(state, 128, cmf)
    }
    if used == src_len {
      return if eof == 0 {
        report(state, ZLIB_HDR, 1)
      } else {
        report(state, FAILED, -1)
      }
    }
    let flg = byte_at(src, src_off + used)
    used += 1
    put(state, 0, used)
    if ((cmf << 8) | flg) % 31 != 0 {
      return report(state, FAILED, -1)
    }
    put(state, 44, 1 << ((cmf >> 4) + 8))
    put(state, 124, 0)
    put(state, 128, 0)
    if (flg & 32) == 0 {
      put(state, 12, BLOCK_HEADER)
      return 0
    }
    phase = ZLIB_DICTID
  }
  if phase == ZLIB_DICTID {
    let mut cnt = read(state, 124)
    let mut acc = read(state, 128)
    while used < src_len && cnt < 4 {
      acc = (acc << 8) | byte_at(src, src_off + used)
      cnt += 1
      used += 1
    }
    put(state, 0, used)
    if cnt < 4 {
      put(state, 124, cnt)
      put(state, 128, acc)
      return if eof == 0 {
        report(state, ZLIB_DICTID, 1)
      } else {
        report(state, FAILED, -1)
      }
    }
    put(state, 8, acc)
    put(state, 124, 0)
    put(state, 128, 0)
    phase = ZLIB_NEED_DICT
  }
  // phase == ZLIB_NEED_DICT: resumable on NeedDictionary (3) or WrongDictionary (-6).
  if has_dict == 0 {
    return report(state, ZLIB_NEED_DICT, 3)
  }
  let got = @adler32.adler32_update(1, dict, 0, dict.length())
  if got != read(state, 8) {
    return report(state, ZLIB_NEED_DICT, -6)
  }
  seed_ring(state, dict)
  put(state, 12, BLOCK_HEADER)
  0
}

///|
/// Route to the next optional Gzip header phase strictly after `after`.
fn gzip_next(flags : Int32, after : Int32) -> Int32 {
  if after < GZIP_XLEN && (flags & 4) != 0 {
    return GZIP_XLEN
  }
  if after < GZIP_NAME && (flags & 8) != 0 {
    return GZIP_NAME
  }
  if after < GZIP_COMMENT && (flags & 16) != 0 {
    return GZIP_COMMENT
  }
  if after < GZIP_HCRC && (flags & 2) != 0 {
    return GZIP_HCRC
  }
  BLOCK_HEADER
}

///|
/// Advance Gzip header phases (15..20). Every byte consumed in phases 15..19
/// is folded once into frame_hcrc (+136) before checking FHCRC or pausing.
#borrow(state, src, crc_table)
fn gzip_header(
  state : FixedArray[Byte],
  src : Bytes,
  src_off : Int32,
  src_len : Int32,
  crc_table : FixedArray[Byte],
  eof : Int32,
) -> Int32 {
  let mut phase = read(state, 12)
  let mut used = 0
  let mut flags = read(state, 120)
  for ;; {
    if phase == BLOCK_HEADER || phase == GZIP_HCRC || used == src_len {
      break
    }
    if phase == GZIP_FIXED {
      let mut cnt = read(state, 124)
      while used < src_len && cnt < 10 {
        let b = byte_at(src, src_off + used)
        used += 1
        if (cnt == 0 && b != 31) ||
          (cnt == 1 && b != 139) ||
          (cnt == 2 && b != 8) ||
          (cnt == 3 && b >= 32) {
          put(state, 0, used)
          return report(state, FAILED, -1)
        }
        if cnt == 3 {
          flags = b
          put(state, 120, flags)
        }
        cnt += 1
      }
      if cnt < 10 {
        put(state, 124, cnt)
        break
      }
      put(state, 124, 0)
      phase = gzip_next(flags, GZIP_FIXED)
    } else if phase == GZIP_XLEN {
      let mut cnt = read(state, 124)
      let mut acc = read(state, 128)
      while used < src_len && cnt < 2 {
        let b = byte_at(src, src_off + used)
        acc = if cnt == 0 { b } else { acc | (b << 8) }
        cnt += 1
        used += 1
      }
      if cnt < 2 {
        put(state, 124, cnt)
        put(state, 128, acc)
        break
      }
      put(state, 124, 0)
      put(state, 128, 0)
      if acc > 0 {
        put(state, 132, acc)
        phase = GZIP_EXTRA
      } else {
        phase = gzip_next(flags, GZIP_EXTRA)
      }
    } else if phase == GZIP_EXTRA {
      let rem = read(state, 132)
      let avail = src_len - used
      let k = if rem < avail { rem } else { avail }
      used += k
      if k < rem {
        put(state, 132, rem - k)
        break
      }
      put(state, 132, 0)
      phase = gzip_next(flags, GZIP_EXTRA)
    } else {
      // GZIP_NAME or GZIP_COMMENT: scan for terminating NUL byte.
      let avail = src_len - used
      let k = scan_nul(src, src_off + used, avail)
      if k == avail {
        used += avail
        break
      }
      used += k + 1
      phase = gzip_next(flags, phase)
    }
  }
  if used > 0 {
    put(
      state,
      136,
      @crc32.crc32_update(read(state, 136), src, src_off, used, crc_table),
    )
    put(state, 0, used)
  }
  if phase == GZIP_HCRC {
    let mut cnt = read(state, 124)
    let mut acc = read(state, 128)
    while used < src_len && cnt < 2 {
      let b = byte_at(src, src_off + used)
      acc = if cnt == 0 { b } else { acc | (b << 8) }
      cnt += 1
      used += 1
    }
    put(state, 0, used)
    if cnt < 2 {
      put(state, 124, cnt)
      put(state, 128, acc)
      return if eof == 0 {
        report(state, GZIP_HCRC, 1)
      } else {
        report(state, FAILED, -1)
      }
    }
    put(state, 124, 0)
    put(state, 128, 0)
    if acc != (read(state, 136) & 65535) {
      return report(state, FAILED, -7)
    }
    phase = BLOCK_HEADER
  }
  if phase == BLOCK_HEADER {
    put(state, 12, BLOCK_HEADER)
    return 0
  }
  if eof == 0 {
    report(state, phase, 1)
  } else {
    report(state, FAILED, -1)
  }
}

///|
/// Read and verify the 4-byte Zlib Adler-32 or 8-byte Gzip CRC32+ISIZE trailer.
/// Consumed (+0) starts at any header+body bytes already accepted in this call.
#borrow(state, src)
fn trailer(
  state : FixedArray[Byte],
  src : Bytes,
  src_off : Int32,
  src_len : Int32,
  phase : Int32,
  eof : Int32,
) -> Int32 {
  let mut used = read(state, 0)
  let mut cnt = read(state, 124)
  let mut acc = read(state, 128)
  if phase == ZLIB_TRAILER {
    while used < src_len && cnt < 4 {
      acc = (acc << 8) | byte_at(src, src_off + used)
      cnt += 1
      used += 1
    }
    put(state, 0, used)
    if cnt < 4 {
      put(state, 124, cnt)
      put(state, 128, acc)
      return if eof == 0 {
        report(state, ZLIB_TRAILER, 1)
      } else {
        report(state, FAILED, -1)
      }
    }
    if acc == read(state, 36) {
      return report(state, DONE, 0)
    }
    return report(state, FAILED, -7)
  }
  // GZIP_TRAILER: 4-byte LE CRC32 + 4-byte LE ISIZE.
  let mut aux = read(state, 132)
  while used < src_len && cnt < 8 {
    let b = byte_at(src, src_off + used)
    if cnt < 4 {
      acc = acc | (b << (cnt << 3))
    } else {
      aux = aux | (b << ((cnt - 4) << 3))
    }
    cnt += 1
    used += 1
  }
  put(state, 0, used)
  if cnt < 8 {
    put(state, 124, cnt)
    put(state, 128, acc)
    put(state, 132, aux)
    return if eof == 0 {
      report(state, GZIP_TRAILER, 1)
    } else {
      report(state, FAILED, -1)
    }
  }
  if acc == read(state, 36) && aux == read(state, 40) {
    report(state, DONE, 0)
  } else {
    report(state, FAILED, -7)
  }
}

///|
#borrow(state, src, dst, dict, crc_table)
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
  crc_table : FixedArray[Byte],
  eof : Int32,
) -> Int32 {
  if state.length() < 40960 {
    return -8
  }
  let format = read(state, 24)
  let mut phase = read(state, 12)
  if !valid(state, format, phase) {
    return -1
  }
  if format == 2 && crc_table.length() < 8192 {
    return -4
  }
  if src_off < 0 ||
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
  if phase == DONE {
    return 0
  }
  if phase == FAILED {
    return read(state, 32)
  }
  put(state, 20, eof)
  let mut pre_used = 0
  if phase == START {
    if has_dict != 0 {
      seed_ring(state, dict)
    }
    phase = BLOCK_HEADER
    put(state, 12, phase)
  } else if phase >= ZLIB_HDR && phase <= ZLIB_NEED_DICT {
    let rc = zlib_header(state, src, src_off, src_len, dict, has_dict, eof)
    if rc != 0 {
      return rc
    }
    pre_used = read(state, 0)
    phase = BLOCK_HEADER
  } else if phase >= GZIP_FIXED && phase <= GZIP_HCRC {
    let rc = gzip_header(state, src, src_off, src_len, crc_table, eof)
    if rc != 0 {
      return rc
    }
    pre_used = read(state, 0)
    phase = BLOCK_HEADER
  }
  if phase >= BLOCK_HEADER && phase <= MATCH_COPY {
    let rc = raw_body(
      state,
      src,
      src_off + pre_used,
      src_len - pre_used,
      dst,
      dst_off,
      dst_cap,
      eof,
    )
    let raw_used = read(state, 0)
    let raw_out = read(state, 4)
    put(state, 0, pre_used + raw_used)
    if raw_out > 0 {
      if format == 1 {
        put(
          state,
          36,
          @adler32.adler32_update(
            read(state, 36),
            payload(dst),
            dst_off,
            raw_out,
          ),
        )
      } else if format == 2 {
        put(
          state,
          36,
          @crc32.crc32_update(
            read(state, 36),
            payload(dst),
            dst_off,
            raw_out,
            crc_table,
          ),
        )
      }
    }
    if rc != 0 || format == 0 {
      return rc
    }
    put(state, 124, 0)
    put(state, 128, 0)
    put(state, 132, 0)
    phase = if format == 1 { ZLIB_TRAILER } else { GZIP_TRAILER }
    put(state, 12, phase)
  }
  trailer(state, src, src_off, src_len, phase, eof)
}
