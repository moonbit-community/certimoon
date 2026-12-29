///|
const BLOCK : Int32 = 32768

///|
const CURRENT : Int32 = 33024

///|
const PENDING : Int32 = 65792

///|
const WORK : Int32 = 98592

///|
const RUNNING : Int32 = 1

///|
const DRAINING : Int32 = 2

///|
const DONE : Int32 = 3

///|
const FLUSHING : Int32 = 4

///|
#inline
fn short(n : Int32, mode : Int32) -> Bool {
  (mode == 1 && n < 295264) || (mode == 2 && n < 459104)
}

///|
/// Validate before touching memory. The dictionary ID covers even the
/// discarded prefix. The checksum at +36 only covers accepted input.
#borrow(state, dict)
pub fn deflate_init(
  state : FixedArray[Byte],
  format : Int32,
  mode : Int32,
  dict : Bytes,
  has_dict : Int32,
) -> Int32 {
  let n = state.length()
  if n < 98656 {
    return -8
  }
  if format.reinterpret_as_uint() > 2U ||
    mode.reinterpret_as_uint() > 2U ||
    (format == 2 && has_dict != 0) {
    return -1
  }
  if short(n, mode) {
    return -8
  }
  ignore(clear(state))
  ignore(write(state, 12, RUNNING))
  ignore(write(state, 16, (has_dict != 0).to_int()))
  ignore(write(state, 24, format))
  ignore(write(state, 28, mode))
  ignore(write(state, 44, BLOCK))
  if has_dict != 0 {
    let len = dict.length()
    let h = if len > BLOCK { BLOCK } else { len }
    ignore(copy(state, CURRENT - h, dict, len - h, h))
    ignore(write(state, 56, h))
  }
  if format == 1 {
    ignore(write(state, 36, 1))
    if has_dict != 0 {
      let id = @adler32.adler32_update(1, dict, 0, dict.length())
      ignore(write(state, 8, id))
      ignore(write16(state, PENDING, 0x2078))
      ignore(write_be(state, PENDING + 2, id))
      ignore(write(state, 68, 6))
    } else {
      ignore(write16(state, PENDING, 0x0178))
      ignore(write(state, 68, 2))
    }
  } else if format == 2 {
    ignore(write(state, PENDING, 0x00088b1f))
    ignore(write(state, PENDING + 4, 0))
    ignore(write16(state, PENDING + 8, 0xff00))
    ignore(write(state, 68, 10))
  }
  0
}

///|
/// Once the header is drained, all 32792 payload bytes are available
/// for one block. The last eight bytes are reserved for the longest tail.
/// `last == 2` encodes any buffered non-final block and appends an empty
/// non-final stored sync marker (`00 00 ff ff`), leaving the bit reservoir
/// empty and byte-aligned in pending[0..end) without sliding history yet.
#borrow(state)
fn emit(
  state : FixedArray[Byte],
  format : Int32,
  mode : Int32,
  last : Int32,
) -> Unit {
  let p = address(state)
  let h = read(state, 56)
  let pos = read(state, 60)
  let mut written = 0
  if last != 2 || pos != 0 {
    written = @deflate.encode_block_raw(
      p + CURRENT - h,
      h,
      p + CURRENT,
      pos,
      p + PENDING,
      read(state, 44) + 24,
      mode,
      if last == 2 {
        0
      } else {
        last
      },
      p + WORK,
    )
  }
  if last == 2 {
    let hold = read(state, WORK + 8)
    let nb = read(state, WORK + 12)
    let off = PENDING + written
    ignore(write16(state, off, hold))
    let sync = off + (if nb > 5 { 2 } else { 1 })
    ignore(write16(state, sync, 0))
    ignore(write16(state, sync + 2, 65535))
    ignore(write(state, WORK + 8, 0))
    ignore(write(state, WORK + 12, 0))
    ignore(write(state, 48, 0))
    ignore(write(state, 52, 0))
    ignore(write(state, 68, sync + 4 - PENDING))
    ignore(write(state, 12, FLUSHING))
    return
  }
  ignore(write(state, 60, 0))
  ignore(write(state, 48, read(state, WORK + 8)))
  ignore(write(state, 52, read(state, WORK + 12)))
  if last == 0 {
    ignore(copy(state, 256, payload(state), CURRENT, BLOCK))
    ignore(write(state, 56, BLOCK))
    ignore(write(state, 68, written))
  } else {
    let next = PENDING + written
    if format == 1 {
      ignore(write_be(state, next, read(state, 36)))
      ignore(write(state, 68, written + 4))
    } else if format == 2 {
      ignore(write(state, next, read(state, 36)))
      ignore(write(state, next + 4, read(state, 40)))
      ignore(write(state, 68, written + 8))
    } else {
      ignore(write(state, 68, written))
    }
    ignore(write(state, 12, DRAINING))
    ignore(write(state, 20, 1))
  }
}

///|
#borrow(state)
fn report(
  state : FixedArray[Byte],
  consumed : Int32,
  produced : Int32,
  status : Int32,
) -> Int32 {
  ignore(write(state, 0, consumed))
  ignore(write(state, 4, produced))
  ignore(write(state, 32, status))
  status
}

///|
/// A Running call may return NeedOutput before accepting its entire input.
/// Finish becomes irrevocable only after the final block has been encoded.
#borrow(state, src, dst, crc_table)
pub fn deflate_step(
  state : FixedArray[Byte],
  src : Bytes,
  src_off : Int32,
  src_len : Int32,
  dst : FixedArray[Byte],
  dst_off : Int32,
  dst_cap : Int32,
  crc_table : FixedArray[Byte],
  action : Int32,
) -> Int32 {
  let n = state.length()
  if n < 98656 {
    return -8
  }
  let mode = read(state, 28)
  if short(n, mode) {
    return -8
  }
  let format = read(state, 24)
  let mut phase = read(state, 12)
  if mode.reinterpret_as_uint() > 2U ||
    format.reinterpret_as_uint() > 2U ||
    phase < RUNNING ||
    phase > FLUSHING {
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
    action.reinterpret_as_uint() > 2U {
    return -1
  }
  if phase != RUNNING &&
    (src_len != 0 || action != (if phase == FLUSHING { 2 } else { 1 })) {
    return -1
  }
  // Reject damaged continuation offsets before forming interior pointers.
  if read(state, 44) != BLOCK ||
    read(state, 56).reinterpret_as_uint() > 32768U ||
    read(state, 60).reinterpret_as_uint() > 32768U ||
    read(state, 68).reinterpret_as_uint() > 32800U ||
    read(state, 64).reinterpret_as_uint() >
    read(state, 68).reinterpret_as_uint() ||
    read(state, WORK + 12).reinterpret_as_uint() > 7U {
    return -1
  }
  let mut consumed = 0
  let mut produced = 0
  for ;; {
    let off = read(state, 64)
    let end = read(state, 68)
    if off < end {
      let room = dst_cap - produced
      let k = if room < end - off { room } else { end - off }
      ignore(copy(dst, dst_off + produced, payload(state), PENDING + off, k))
      produced += k
      if off + k < end {
        ignore(write(state, 64, off + k))
        return report(state, consumed, produced, 2)
      }
      ignore(write(state, 64, 0))
      ignore(write(state, 68, 0))
    }
    if phase == FLUSHING {
      let pos = read(state, 60)
      if pos != 0 {
        let h = read(state, 56)
        let sum = h + pos
        let new_h = if sum > BLOCK { BLOCK } else { sum }
        let keep = new_h - pos
        ignore(copy(state, PENDING, payload(state), CURRENT - keep, new_h))
        ignore(copy(state, CURRENT - new_h, payload(state), PENDING, new_h))
        ignore(write(state, 56, new_h))
        ignore(write(state, 60, 0))
      }
      ignore(write(state, 12, RUNNING))
      return report(state, consumed, produced, 4)
    }
    if phase != RUNNING {
      ignore(write(state, 12, DONE))
      return report(state, consumed, produced, 0)
    }
    if consumed < src_len {
      let pos = read(state, 60)
      let left = src_len - consumed
      let k = if left < BLOCK - pos { left } else { BLOCK - pos }
      let start = src_off + consumed
      ignore(copy(state, CURRENT + pos, src, start, k))
      if format == 1 {
        ignore(
          write(
            state,
            36,
            @adler32.adler32_update(read(state, 36), src, start, k),
          ),
        )
      } else if format == 2 {
        ignore(
          write(
            state,
            36,
            @crc32.crc32_update(read(state, 36), src, start, k, crc_table),
          ),
        )
      }
      ignore(write(state, 40, read(state, 40) + k))
      ignore(write(state, 60, pos + k))
      consumed += k
      // A full block at the end of Continue may still be the last one.
      // Defer BFINAL until the next byte or Finish settles that question.
      if consumed < src_len {
        emit(state, format, mode, 0)
        continue
      }
    }
    if action == 0 {
      return report(state, consumed, produced, 1)
    }
    if action == 2 {
      emit(state, format, mode, 2)
      phase = FLUSHING
      continue
    }
    emit(state, format, mode, 1)
    phase = DRAINING
  }
}
