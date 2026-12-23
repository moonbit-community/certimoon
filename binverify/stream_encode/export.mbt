///|
#export_name("deflate_init")
#borrow(state, dict)
pub fn deflate_init(
  state : FixedArray[Byte],
  format : Int32,
  mode : Int32,
  dict : Bytes,
  has_dict : Int32,
) -> Int32 {
  @stream.deflate_init(state, format, mode, dict, has_dict)
}

///|
#export_name("deflate_step")
#borrow(state, src, dst, crc_table)
pub fn deflate_step(
  state : FixedArray[Byte],
  src : Bytes,
  src_off : Int32,
  src_len : Int32,
  dst : FixedArray[Byte],
  dst_off : Int32,
  dst_cap : Int32,
  crc_table : FixedArray[Byte],
  action : Int32,
) -> Int32 {
  @stream.deflate_step(
    state, src, src_off, src_len, dst, dst_off, dst_cap, crc_table, action,
  )
}
