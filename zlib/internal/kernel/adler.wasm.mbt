///|
/// Gate A tag check. The only nonnegative member result is n = 8.
/// The real Adler-32 pass replaces this XOR check in the stored-block slice.
#borrow(dst, work)
extern "wasm" fn adler32_finish(
  dst : FixedArray[Byte],
  n : Int,
  work : FixedArray[Byte],
) -> Int =
  #|(func (param i32 i32 i32) (result i32)
  #|  local.get 0
  #|  i32.load
  #|  local.get 0
  #|  i32.load offset=4
  #|  i32.xor
  #|  local.get 2
  #|  i32.load offset=4
  #|  i32.eq
  #|  if (result i32)
  #|    local.get 1
  #|  else
  #|    i32.const -1
  #|  end)
