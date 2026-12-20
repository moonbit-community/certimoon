///|
/// Gate A only. The three buffers must be disjoint. The M1 member is two
/// little-endian payload words followed by their XOR, also little-endian.
#borrow(src, dst, work)
pub fn zlib_inflate(
  src : Bytes,
  dst : FixedArray[Byte],
  work : FixedArray[Byte],
) -> Int {
  let n = inflate_member(
    src, src.length(), dst, dst.length(), work, work.length(),
  )
  if n < 0 {
    n
  } else {
    adler32_finish(dst, n, work)
  }
}
