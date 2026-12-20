///|
#export_name("zlib_inflate")
#borrow(src, dst, work)
pub fn zlib_inflate(
  src : Bytes,
  dst : FixedArray[Byte],
  work : FixedArray[Byte],
) -> Int {
  @inflate.zlib_inflate(src, dst, work)
}
