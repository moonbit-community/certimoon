///|
/// Reject short work before reading the header. Return the CINFO window
/// or a negative status, including -3 before reading any DICTID byte.
#hol.wat
#borrow(src)
extern "wasm" fn header(src : Bytes, len : Int, size : Int) -> Int =
  #|(func (param i32 i32 i32) (result i32)
  #|  (local i32)
  #|  ;; Reject a short workspace before touching any buffer.
  #|  i32.const -4
  #|  local.get 2
  #|  i32.const 4096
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
  #|  local.get 3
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
  #|  local.get 3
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
  #|  local.get 3
  #|  i32.add
  #|  i32.load8_u
  #|  i32.mul
  #|  local.get 0
  #|  local.get 3
  #|  i32.add
  #|  i32.load8_u offset=1
  #|  i32.add
  #|  i32.const 31
  #|  i32.rem_u
  #|  br_if 0
  #|  drop
  #|  i32.const -3
  #|  local.get 0
  #|  local.get 3
  #|  i32.add
  #|  i32.load8_u offset=1
  #|  i32.const 5
  #|  i32.shr_u
  #|  i32.const 1
  #|  i32.and
  #|  br_if 0
  #|  drop
  #|  ;; RFC 1950 window = 2^(CINFO + 8).
  #|  i32.const 1
  #|  local.get 0
  #|  local.get 3
  #|  i32.add
  #|  i32.load8_u
  #|  i32.const 4
  #|  i32.shr_u
  #|  i32.const 8
  #|  i32.add
  #|  i32.shl)

///|
/// Commit both metadata words once the complete trailer is available.
/// The caller checks Adler-32 afterwards, including on checksum failure.
#hol.wat
#borrow(src, work)
extern "wasm" fn trailer(
  src : Bytes,
  len : Int,
  work : FixedArray[Byte],
  n : Int,
) -> Int =
  #|(func (param i32 i32 i32 i32) (result i32)
  #|  (local i32)
  #|  local.get 2
  #|  i32.load offset=4092
  #|  local.set 4
  #|  i32.const -1
  #|  local.get 1
  #|  local.get 4
  #|  i32.sub
  #|  i32.const 4
  #|  i32.lt_u
  #|  br_if 0
  #|  drop
  #|  local.get 2
  #|  local.get 4
  #|  i32.const 4
  #|  i32.add
  #|  i32.store
  #|  local.get 2
  #|  i32.const 16777216
  #|  local.get 0
  #|  local.get 4
  #|  i32.add
  #|  i32.load8_u
  #|  i32.mul
  #|  i32.const 65536
  #|  local.get 0
  #|  local.get 4
  #|  i32.add
  #|  i32.load8_u offset=1
  #|  i32.mul
  #|  i32.add
  #|  i32.const 256
  #|  local.get 0
  #|  local.get 4
  #|  i32.add
  #|  i32.load8_u offset=2
  #|  i32.mul
  #|  i32.add
  #|  local.get 0
  #|  local.get 4
  #|  i32.add
  #|  i32.load8_u offset=3
  #|  i32.add
  #|  i32.store offset=4
  #|  local.get 3)

///|
/// Called only after a valid FDICT header and a complete DICTID.
#hol.wat
#borrow(src, work)
extern "wasm" fn check_dict(
  src : Bytes,
  work : FixedArray[Byte],
  has_dict : Int,
  got : Int,
) -> Int =
  #|(func (param i32 i32 i32 i32) (result i32)
  #|  (local i32)
  #|  local.get 0
  #|  i32.load8_u offset=2
  #|  i32.const 24
  #|  i32.shl
  #|  local.get 0
  #|  i32.load8_u offset=3
  #|  i32.const 16
  #|  i32.shl
  #|  i32.add
  #|  local.get 0
  #|  i32.load8_u offset=4
  #|  i32.const 8
  #|  i32.shl
  #|  i32.add
  #|  local.get 0
  #|  i32.load8_u offset=5
  #|  i32.add
  #|  local.set 4
  #|  local.get 2
  #|  i32.eqz
  #|  local.get 3
  #|  local.get 4
  #|  i32.ne
  #|  i32.or
  #|  if (result i32)
  #|    local.get 1
  #|    local.get 4
  #|    i32.store offset=8
  #|    i32.const -6
  #|    i32.const -5
  #|    local.get 2
  #|    select
  #|  else
  #|    i32.const 1
  #|    local.get 0
  #|    i32.load8_u
  #|    i32.const 4
  #|    i32.shr_u
  #|    i32.const 8
  #|    i32.add
  #|    i32.shl
  #|  end)
