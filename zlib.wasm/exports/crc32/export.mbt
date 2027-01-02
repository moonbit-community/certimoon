///|
#export_name("crc32_init_table")
#borrow(table)
pub fn crc32_init_table(table : FixedArray[Byte]) -> Int {
  @kernel.crc32_init_table(table)
}

///|
/// Requires a valid source range and a successfully initialized table.
#export_name("crc32_update")
#borrow(src, table)
pub fn crc32_update(
  crc : Int,
  src : Bytes,
  off : Int,
  len : Int,
  table : FixedArray[Byte],
) -> Int {
  @kernel.crc32_update(crc, src, off, len, table)
}
