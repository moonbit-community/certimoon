///|
/// Decode the first RFC 1950 member. The three buffers must be disjoint.
/// On success work starts with consumed length and Adler-32 (little endian).
#borrow(src, dst, work)
pub fn zlib_inflate(
  src : Bytes,
  dst : FixedArray[Byte],
  work : FixedArray[Byte],
) -> Int {
  let len = src.length()
  let cap = dst.length()
  let size = work.length()
  let window = header(src, len, size)
  if window < 0 {
    window
  } else {
    let n = @inflate.inflate_raw(src, 2, len, dst, 0, cap, src, 0, window, work, size)
    if n < 0 {
      n
    } else {
      let count = trailer(src, len, work, n)
      if count < 0 {
        count
      } else {
        @adler32.adler32_finish(dst, count, work)
      }
    }
  }
}

///|
/// An absent dictionary is distinct from a supplied empty dictionary.
/// On -5 or -6 the requested identifier is published at work + 8.
#borrow(src, dst, dict, work)
#alias(inflate_into_dict)
pub fn zlib_inflate_dict(
  src : Bytes,
  dst : FixedArray[Byte],
  dict : Bytes,
  has_dict : Int,
  work : FixedArray[Byte],
) -> Int {
  let len = src.length()
  let cap = dst.length()
  let size = work.length()
  let head = header(src, len, size)
  let mut off = 2
  let mut used = 0
  let window = if head == -3 {
    if len < 6 { return -1 }
    off = 6
    used = dict.length()
    let got = if has_dict == 0 { 0 } else { @adler32.adler32_update(1, dict, 0, used) }
    check_dict(src, work, has_dict, got)
  } else {
    head
  }
  if window < 0 { return window }
  let n = @inflate.inflate_raw(src, off, len, dst, 0, cap, dict, used, window, work, size)
  if n < 0 { return n }
  let count = trailer(src, len, work, n)
  if count < 0 { return count }
  let checked = @adler32.adler32_finish(dst, count, work)
  if checked < 0 { -7 } else { checked }
}
