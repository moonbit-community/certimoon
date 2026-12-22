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

///|
#export_name("flate_inflate_dict")
#borrow(src, dst, dict, work)
pub fn flate_inflate_dict(
  src : Bytes,
  dst : FixedArray[Byte],
  dict : Bytes,
  work : FixedArray[Byte],
) -> Int {
  @inflate.inflate_into_dict(src, dst, dict, work)
}
