///|
#export_name("gzip_inflate_member")
#borrow(src, dst, crc_table, work)
pub fn gzip_inflate_member(
  src : Bytes,
  dst : FixedArray[Byte],
  crc_table : FixedArray[Byte],
  work : FixedArray[Byte],
) -> Int {
  @decoder.gzip_inflate_member(src, dst, crc_table, work)
}

///|
#export_name("gzip_inflate")
#borrow(src, dst, crc_table, work)
pub fn gzip_inflate(
  src : Bytes,
  dst : FixedArray[Byte],
  crc_table : FixedArray[Byte],
  work : FixedArray[Byte],
) -> Int {
  @decoder.gzip_inflate(src, dst, crc_table, work)
}
