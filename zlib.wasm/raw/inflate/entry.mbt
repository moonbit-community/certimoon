///|
/// The second metadata word is reserved. Only publish consumed on success.
#hol.wat
#borrow(work)
extern "wasm" fn publish(work : FixedArray[Byte], n : Int) -> Int =
  #|(func (param i32 i32) (result i32)
  #|  local.get 0
  #|  local.get 0
  #|  i32.load offset=4092
  #|  i32.store
  #|  local.get 1)

///|
/// Use the already borrowed source as the unused empty dictionary.
#borrow(src, dst, work)
#alias(inflate_into)
pub fn flate_inflate(
  src : Bytes,
  dst : FixedArray[Byte],
  work : FixedArray[Byte],
) -> Int {
  let n = inflate_raw(
    src, 0, src.length(), dst, 0, dst.length(), src, 0, 32768, work, work.length(),
  )
  if n < 0 { n } else { publish(work, n) }
}

///|
/// Only the final 32 KiB of dict can be addressed by a raw distance.
#borrow(src, dst, dict, work)
#alias(inflate_into_dict)
pub fn flate_inflate_dict(
  src : Bytes,
  dst : FixedArray[Byte],
  dict : Bytes,
  work : FixedArray[Byte],
) -> Int {
  let n = inflate_raw(
    src, 0, src.length(), dst, 0, dst.length(), dict, dict.length(), 32768, work, work.length(),
  )
  if n < 0 { n } else { publish(work, n) }
}
