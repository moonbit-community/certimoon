///|
/// A short workspace is left untouched.
#borrow(table)
pub fn crc32_init_table(table : FixedArray[Byte]) -> Int {
  crc32_init_table_raw(table, table.length())
}

///|
/// The caller supplies a valid slice and an initialized table. The public
/// MoonBit entry point checks the bounds before entering this kernel.
#borrow(src, table)
pub fn crc32_update(
  crc : Int,
  src : Bytes,
  off : Int,
  len : Int,
  table : FixedArray[Byte],
) -> Int {
  crc32_update_raw(crc, src, off, len, table)
}
