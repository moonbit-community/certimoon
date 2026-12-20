///|
/// Locals 6–9 are the input cursor, output cursor, block header and
/// remaining byte count. A taken error branch carries its status to the
/// function label. On fall-through drop that status before continuing.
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
  #|  (local i32) (local i32) (local i32) (local i32)
  #|  i32.const -4
  #|  local.get 5
  #|  i32.const 16
  #|  i32.lt_u
  #|  br_if 0
  #|  drop
  #|  i32.const -1
  #|  local.get 1
  #|  i32.const 2
  #|  i32.lt_u
  #|  br_if 0
  #|  drop
  #|  i32.const -1
  #|  local.get 0
  #|  local.get 6
  #|  i32.add
  #|  i32.load8_u
  #|  i32.const 15
  #|  i32.and
  #|  i32.const 8
  #|  i32.ne
  #|  br_if 0
  #|  drop
  #|  i32.const -1
  #|  local.get 0
  #|  local.get 6
  #|  i32.add
  #|  i32.load8_u
  #|  i32.const 4
  #|  i32.shr_u
  #|  i32.const 7
  #|  i32.gt_u
  #|  br_if 0
  #|  drop
  #|  i32.const -1
  #|  i32.const 256
  #|  local.get 0
  #|  local.get 6
  #|  i32.add
  #|  i32.load8_u
  #|  i32.mul
  #|  local.get 0
  #|  local.get 6
  #|  i32.add
  #|  i32.load8_u offset=1
  #|  i32.add
  #|  i32.const 31
  #|  i32.rem_u
  #|  br_if 0
  #|  drop
  #|  i32.const -3
  #|  local.get 0
  #|  local.get 6
  #|  i32.add
  #|  i32.load8_u offset=1
  #|  i32.const 5
  #|  i32.shr_u
  #|  i32.const 1
  #|  i32.and
  #|  br_if 0
  #|  drop
  #|  i32.const 2
  #|  local.set 6
  #|  loop
  #|    i32.const -1
  #|    local.get 6
  #|    local.get 1
  #|    i32.ge_u
  #|    br_if 1
  #|    drop
  #|    i32.const -1
  #|    local.get 0
  #|    local.get 6
  #|    i32.add
  #|    i32.load8_u
  #|    local.tee 8
  #|    i32.const 1
  #|    i32.shr_u
  #|    i32.const 3
  #|    i32.and
  #|    br_if 1
  #|    drop
  #|    i32.const -1
  #|    local.get 1
  #|    local.get 6
  #|    i32.sub
  #|    i32.const 5
  #|    i32.lt_u
  #|    br_if 1
  #|    drop
  #|    i32.const -1
  #|    local.get 0
  #|    local.get 6
  #|    i32.add
  #|    i32.load8_u offset=1
  #|    i32.const 256
  #|    local.get 0
  #|    local.get 6
  #|    i32.add
  #|    i32.load8_u offset=2
  #|    i32.mul
  #|    i32.add
  #|    local.tee 9
  #|    local.get 0
  #|    local.get 6
  #|    i32.add
  #|    i32.load8_u offset=3
  #|    i32.const 256
  #|    local.get 0
  #|    local.get 6
  #|    i32.add
  #|    i32.load8_u offset=4
  #|    i32.mul
  #|    i32.add
  #|    i32.xor
  #|    i32.const 65535
  #|    i32.ne
  #|    br_if 1
  #|    drop
  #|    local.get 6
  #|    i32.const 5
  #|    i32.add
  #|    local.set 6
  #|    i32.const -1
  #|    local.get 1
  #|    local.get 6
  #|    i32.sub
  #|    local.get 9
  #|    i32.lt_u
  #|    br_if 1
  #|    drop
  #|    i32.const -2
  #|    local.get 3
  #|    local.get 7
  #|    i32.sub
  #|    local.get 9
  #|    i32.lt_u
  #|    br_if 1
  #|    drop
  #|    loop
  #|      local.get 9
  #|      if
  #|        local.get 2
  #|        local.get 7
  #|        i32.add
  #|        local.get 0
  #|        local.get 6
  #|        i32.add
  #|        i32.load8_u
  #|        i32.store8
  #|        local.get 6
  #|        i32.const 1
  #|        i32.add
  #|        local.set 6
  #|        local.get 7
  #|        i32.const 1
  #|        i32.add
  #|        local.set 7
  #|        local.get 9
  #|        i32.const 1
  #|        i32.sub
  #|        local.set 9
  #|        br 1
  #|      end
  #|    end
  #|    local.get 8
  #|    i32.const 1
  #|    i32.and
  #|    i32.eqz
  #|    br_if 0
  #|  end
  #|  i32.const -1
  #|  local.get 1
  #|  local.get 6
  #|  i32.sub
  #|  i32.const 4
  #|  i32.lt_u
  #|  br_if 0
  #|  drop
  #|  local.get 4
  #|  local.get 6
  #|  i32.const 4
  #|  i32.add
  #|  i32.store
  #|  local.get 4
  #|  i32.const 16777216
  #|  local.get 0
  #|  local.get 6
  #|  i32.add
  #|  i32.load8_u
  #|  i32.mul
  #|  i32.const 65536
  #|  local.get 0
  #|  local.get 6
  #|  i32.add
  #|  i32.load8_u offset=1
  #|  i32.mul
  #|  i32.add
  #|  i32.const 256
  #|  local.get 0
  #|  local.get 6
  #|  i32.add
  #|  i32.load8_u offset=2
  #|  i32.mul
  #|  i32.add
  #|  local.get 0
  #|  local.get 6
  #|  i32.add
  #|  i32.load8_u offset=3
  #|  i32.add
  #|  i32.store offset=4
  #|  local.get 7)
