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

///|
#export_name("zlib_inflate_dict")
#borrow(src, dst, dict, work)
pub fn zlib_inflate_dict(
  src : Bytes,
  dst : FixedArray[Byte],
  dict : Bytes,
  has_dict : Int,
  work : FixedArray[Byte],
) -> Int {
  @inflate.zlib_inflate_dict(src, dst, dict, has_dict, work)
}

///|
#export_name("adler32_update")
#borrow(src)
pub fn adler32_update(adler : Int, src : Bytes, off : Int, len : Int) -> Int {
  @adler32.adler32_update(adler, src, off, len)
}
