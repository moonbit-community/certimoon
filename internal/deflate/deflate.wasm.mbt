///|
/// Store needs neither history nor a bit reservoir. Only the dispatcher
/// accepts modes. Commit a complete block or leave both cursors untouched.
#borrow(work)
extern "wasm" fn encode_block(
  hist_ptr : Int, hist_len : Int, block_ptr : Int, block_len : Int,
  dst_ptr : Int, dst_cap : Int, mode : Int, last : Int, work : FixedArray[Byte],
) -> Int =
  #|(func (param i32 i32 i32 i32 i32 i32 i32 i32 i32) (result i32)
  #|  (local i32)
  #|  ;; Reject wrapped, nonempty history spans before mode selection.
  #|  i32.const -1
  #|  local.get 1
  #|  i32.const 0
  #|  local.get 0
  #|  local.get 1
  #|  i32.const 1
  #|  i32.sub
  #|  i32.add
  #|  local.get 0
  #|  i32.lt_u
  #|  select
  #|  br_if 0
  #|  drop
  #|  i32.const -1
  #|  local.get 6
  #|  br_if 0
  #|  drop
  #|  i32.const -2
  #|  local.get 3
  #|  i32.const 5
  #|  i32.add
  #|  local.tee 9
  #|  local.get 5
  #|  i32.gt_u
  #|  br_if 0
  #|  drop
  #|  local.get 4
  #|  local.get 7
  #|  i32.store8
  #|  local.get 4
  #|  local.get 3
  #|  i32.store8 offset=1
  #|  local.get 4
  #|  local.get 3
  #|  i32.const 8
  #|  i32.shr_u
  #|  i32.store8 offset=2
  #|  local.get 4
  #|  i32.const 65535
  #|  local.get 3
  #|  i32.sub
  #|  i32.store8 offset=3
  #|  local.get 4
  #|  i32.const 65535
  #|  local.get 3
  #|  i32.sub
  #|  i32.const 8
  #|  i32.shr_u
  #|  i32.store8 offset=4
  #|  local.get 3
  #|  if
  #|    local.get 4
  #|    i32.const 5
  #|    i32.add
  #|    local.get 2
  #|    local.get 3
  #|    memory.copy
  #|  end
  #|  local.get 8
  #|  local.get 8
  #|  i32.load
  #|  local.get 3
  #|  i32.add
  #|  i32.store
  #|  local.get 8
  #|  local.get 8
  #|  i32.load offset=4
  #|  local.get 9
  #|  i32.add
  #|  i32.store offset=4
  #|  local.get 9)

///|
/// A header is a single transaction, including DICTID. Initialize all six
/// control words even when no output fits. Reserved bytes stay untouched.
#borrow(dst, work)
extern "wasm" fn begin_frame(
  dst : FixedArray[Byte], cap : Int, size : Int, id : Int, work : FixedArray[Byte],
) -> Int =
  #|(func (param i32 i32 i32 i32 i32) (result i32)
  #|  local.get 4
  #|  i32.const 0
  #|  i32.store
  #|  local.get 4
  #|  i32.const 0
  #|  local.get 2
  #|  local.get 1
  #|  local.get 2
  #|  i32.lt_u
  #|  select
  #|  i32.store offset=4
  #|  local.get 4
  #|  i32.const 0
  #|  i32.store offset=8
  #|  local.get 4
  #|  i32.const 0
  #|  i32.store offset=12
  #|  local.get 4
  #|  i32.const 0
  #|  i32.store offset=16
  #|  local.get 4
  #|  i32.const 0
  #|  i32.store offset=20
  #|  local.get 1
  #|  local.get 2
  #|  i32.lt_u
  #|  if
  #|    i32.const -2
  #|    return
  #|  end
  #|  local.get 2
  #|  i32.const 10
  #|  i32.eq
  #|  if
  #|    local.get 0
  #|    i32.const 31
  #|    i32.store8
  #|    local.get 0
  #|    i32.const 139
  #|    i32.store8 offset=1
  #|    local.get 0
  #|    i32.const 8
  #|    i32.store8 offset=2
  #|    local.get 0
  #|    i32.const 0
  #|    i32.store8 offset=3
  #|    local.get 0
  #|    i32.const 0
  #|    i32.store8 offset=4
  #|    local.get 0
  #|    i32.const 0
  #|    i32.store8 offset=5
  #|    local.get 0
  #|    i32.const 0
  #|    i32.store8 offset=6
  #|    local.get 0
  #|    i32.const 0
  #|    i32.store8 offset=7
  #|    local.get 0
  #|    i32.const 0
  #|    i32.store8 offset=8
  #|    local.get 0
  #|    i32.const 255
  #|    i32.store8 offset=9
  #|    i32.const 10
  #|    return
  #|  end
  #|  i32.const 0
  #|  local.get 2
  #|  i32.eqz
  #|  br_if 0
  #|  drop
  #|  local.get 0
  #|  i32.const 120
  #|  i32.store8
  #|  local.get 2
  #|  i32.const 2
  #|  i32.eq
  #|  if
  #|    local.get 0
  #|    i32.const 1
  #|    i32.store8 offset=1
  #|    i32.const 2
  #|    return
  #|  end
  #|  local.get 0
  #|  i32.const 32
  #|  i32.store8 offset=1
  #|  local.get 0
  #|  local.get 3
  #|  i32.const 24
  #|  i32.shr_u
  #|  i32.store8 offset=2
  #|  local.get 0
  #|  local.get 3
  #|  i32.const 16
  #|  i32.shr_u
  #|  i32.store8 offset=3
  #|  local.get 0
  #|  local.get 3
  #|  i32.const 8
  #|  i32.shr_u
  #|  i32.store8 offset=4
  #|  local.get 0
  #|  local.get 3
  #|  i32.store8 offset=5
  #|  local.get 2)

///|
#borrow(dst, work)
extern "wasm" fn end_zlib(
  dst : FixedArray[Byte], pos : Int, cap : Int, sum : Int, work : FixedArray[Byte],
) -> Int =
  #|(func (param i32 i32 i32 i32 i32) (result i32)
  #|  i32.const -2
  #|  local.get 2
  #|  local.get 1
  #|  i32.sub
  #|  i32.const 4
  #|  i32.lt_u
  #|  br_if 0
  #|  drop
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 3
  #|  i32.const 24
  #|  i32.shr_u
  #|  i32.store8
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 3
  #|  i32.const 16
  #|  i32.shr_u
  #|  i32.store8 offset=1
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 3
  #|  i32.const 8
  #|  i32.shr_u
  #|  i32.store8 offset=2
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 3
  #|  i32.store8 offset=3
  #|  local.get 4
  #|  local.get 1
  #|  i32.const 4
  #|  i32.add
  #|  i32.store offset=4
  #|  local.get 1
  #|  i32.const 4
  #|  i32.add)

///|
#borrow(dst, work)
extern "wasm" fn end_gzip(
  dst : FixedArray[Byte], pos : Int, cap : Int, crc : Int, len : Int,
  work : FixedArray[Byte],
) -> Int =
  #|(func (param i32 i32 i32 i32 i32 i32) (result i32)
  #|  i32.const -2
  #|  local.get 2
  #|  local.get 1
  #|  i32.sub
  #|  i32.const 8
  #|  i32.lt_u
  #|  br_if 0
  #|  drop
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 3
  #|  i32.store8 offset=0
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 3
  #|  i32.const 8
  #|  i32.shr_u
  #|  i32.store8 offset=1
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 3
  #|  i32.const 16
  #|  i32.shr_u
  #|  i32.store8 offset=2
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 3
  #|  i32.const 24
  #|  i32.shr_u
  #|  i32.store8 offset=3
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 4
  #|  i32.store8 offset=4
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 4
  #|  i32.const 8
  #|  i32.shr_u
  #|  i32.store8 offset=5
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 4
  #|  i32.const 16
  #|  i32.shr_u
  #|  i32.store8 offset=6
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 4
  #|  i32.const 24
  #|  i32.shr_u
  #|  i32.store8 offset=7
  #|  local.get 5
  #|  local.get 1
  #|  i32.const 8
  #|  i32.add
  #|  i32.store offset=4
  #|  local.get 1
  #|  i32.const 8
  #|  i32.add)

///|
extern "wasm" fn block_size(left : Int) -> Int =
  #|(func (param i32) (result i32)
  #|  i32.const 32768
  #|  local.get 0
  #|  local.get 0
  #|  i32.const 32768
  #|  i32.gt_u
  #|  select)
