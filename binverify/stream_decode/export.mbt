///|
#export_name("inflate_init")
#borrow(state)
pub fn inflate_init(state : FixedArray[Byte], format : Int32) -> Int32 {
  @decoder.inflate_init(state, format)
}

///|
#export_name("inflate_step")
#borrow(state, src, dst, dict, crc_table)
pub fn inflate_step(
  state : FixedArray[Byte],
  src : Bytes,
  src_off : Int32,
  src_len : Int32,
  dst : FixedArray[Byte],
  dst_off : Int32,
  dst_cap : Int32,
  dict : Bytes,
  has_dict : Int32,
  crc_table : FixedArray[Byte],
  eof : Int32,
) -> Int32 {
  @decoder.inflate_step(
    state, src, src_off, src_len, dst, dst_off, dst_cap, dict, has_dict, crc_table,
    eof,
  )
}
