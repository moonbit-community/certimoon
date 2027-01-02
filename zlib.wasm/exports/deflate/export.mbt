///|
#export_name("deflate_raw")
#borrow(src, dst, dict, work)
pub fn deflate_raw(
  src : Bytes, dst : FixedArray[Byte], mode : Int, dict : Bytes, has_dict : Int,
  work : FixedArray[Byte],
) -> Int {
  @encoder.deflate_raw(src, dst, mode, dict, has_dict, work)
}

///|
#export_name("zlib_deflate")
#borrow(src, dst, dict, work)
pub fn zlib_deflate(
  src : Bytes, dst : FixedArray[Byte], mode : Int, dict : Bytes, has_dict : Int,
  work : FixedArray[Byte],
) -> Int {
  @encoder.zlib_deflate(src, dst, mode, dict, has_dict, work)
}

///|
#export_name("gzip_deflate")
#borrow(src, dst, crc_table, work)
pub fn gzip_deflate(
  src : Bytes, dst : FixedArray[Byte], mode : Int, crc_table : FixedArray[Byte],
  work : FixedArray[Byte],
) -> Int {
  @encoder.gzip_deflate(src, dst, mode, crc_table, work)
}
