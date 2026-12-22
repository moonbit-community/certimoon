///|
#export_name("flate_inflate")
#borrow(src, dst, work)
pub fn flate_inflate(
  src : Bytes,
  dst : FixedArray[Byte],
  work : FixedArray[Byte],
) -> Int {
  @inflate.inflate_into(src, dst, work)
}
