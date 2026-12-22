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
