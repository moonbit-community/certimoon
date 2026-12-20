///|
/// Check lengths before any access. Refill a word in two 16-bit steps,
/// first for src[0..4], then for src[4..8]. Keep the loop bodies identical.
/// Locals 6, 7, 8 hold the input, accumulator and remaining halfwords.
#borrow(src, dst, work)
extern "wasm" fn inflate_member(
  src : Bytes,
  len : Int,
  dst : FixedArray[Byte],
  cap : Int,
  work : FixedArray[Byte],
  size : Int,
) -> Int =
  #|(func (param i32 i32 i32 i32 i32 i32) (result i32)
  #|  (local i32) (local i32) (local i32)
  #|  local.get 5
  #|  i32.const 16
  #|  i32.lt_u
  #|  if
  #|    i32.const -4
  #|    return
  #|  end
  #|  local.get 1
  #|  i32.const 12
  #|  i32.lt_u
  #|  if
  #|    i32.const -1
  #|    return
  #|  end
  #|  local.get 3
  #|  i32.const 8
  #|  i32.lt_u
  #|  if
  #|    i32.const -2
  #|    return
  #|  end
  #|  local.get 0
  #|  i32.load
  #|  local.set 6
  #|  i32.const 0
  #|  local.set 7
  #|  i32.const 2
  #|  local.set 8
  #|  loop
  #|    local.get 7
  #|    i32.const 16
  #|    i32.shl
  #|    local.get 6
  #|    i32.const 16
  #|    i32.shr_u
  #|    i32.or
  #|    local.set 7
  #|    local.get 6
  #|    i32.const 16
  #|    i32.shl
  #|    local.set 6
  #|    local.get 8
  #|    i32.const 1
  #|    i32.sub
  #|    local.tee 8
  #|    br_if 0
  #|  end
  #|  local.get 2
  #|  local.get 7
  #|  i32.store
  #|  local.get 0
  #|  i32.load offset=4
  #|  local.set 6
  #|  i32.const 0
  #|  local.set 7
  #|  i32.const 2
  #|  local.set 8
  #|  loop
  #|    local.get 7
  #|    i32.const 16
  #|    i32.shl
  #|    local.get 6
  #|    i32.const 16
  #|    i32.shr_u
  #|    i32.or
  #|    local.set 7
  #|    local.get 6
  #|    i32.const 16
  #|    i32.shl
  #|    local.set 6
  #|    local.get 8
  #|    i32.const 1
  #|    i32.sub
  #|    local.tee 8
  #|    br_if 0
  #|  end
  #|  local.get 2
  #|  local.get 7
  #|  i32.store offset=4
  #|  local.get 4
  #|  i32.const 12
  #|  i32.store
  #|  local.get 4
  #|  local.get 0
  #|  i32.load offset=8
  #|  i32.store offset=4
  #|  i32.const 8)
