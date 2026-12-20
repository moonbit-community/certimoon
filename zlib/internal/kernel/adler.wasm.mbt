///|
/// Locals 3–6 are the cursor, s1, s2 and the count since reduction.
/// NMAX = 5552 bounds both sums even for a full chunk of 0xff bytes.
#borrow(dst, work)
extern "wasm" fn adler32_finish(
  dst : FixedArray[Byte],
  n : Int,
  work : FixedArray[Byte],
) -> Int =
  #|(func (param i32 i32 i32) (result i32)
  #|  (local i32) (local i32) (local i32) (local i32)
  #|  i32.const 1
  #|  local.set 4
  #|  loop
  #|    loop
  #|      local.get 3
  #|      local.get 1
  #|      i32.lt_u
  #|      local.get 6
  #|      i32.const 5552
  #|      i32.lt_u
  #|      i32.and
  #|      if
  #|        local.get 5
  #|        local.get 4
  #|        local.get 0
  #|        local.get 3
  #|        i32.add
  #|        i32.load8_u
  #|        i32.add
  #|        local.tee 4
  #|        i32.add
  #|        local.set 5
  #|        local.get 3
  #|        i32.const 1
  #|        i32.add
  #|        local.set 3
  #|        local.get 6
  #|        i32.const 1
  #|        i32.add
  #|        local.set 6
  #|        br 1
  #|      end
  #|    end
  #|    local.get 4
  #|    i32.const 65521
  #|    i32.rem_u
  #|    local.set 4
  #|    local.get 5
  #|    i32.const 65521
  #|    i32.rem_u
  #|    local.set 5
  #|    i32.const 0
  #|    local.set 6
  #|    local.get 3
  #|    local.get 1
  #|    i32.lt_u
  #|    br_if 0
  #|  end
  #|  local.get 5
  #|  i32.const 16
  #|  i32.shl
  #|  local.get 4
  #|  i32.or
  #|  local.get 2
  #|  i32.load offset=4
  #|  i32.eq
  #|  if (result i32)
  #|    local.get 1
  #|  else
  #|    i32.const -1
  #|  end)
