///|
/// Both byte representations share the same linear Wasm payload. This
/// temporary read-only alias never escapes the borrowed checksum call.
fn payload(dst : FixedArray[Byte]) -> Bytes = "%identity"

///|
#hol.wat
extern "wasm" fn preflight(size : Int, table_size : Int) -> Int =
  #|(func (param i32 i32) (result i32)
  #|  i32.const -4
  #|  i32.const 0
  #|  local.get 0
  #|  i32.const 4096
  #|  i32.lt_u
  #|  local.get 1
  #|  i32.const 8192
  #|  i32.lt_u
  #|  i32.or
  #|  select)

///|
/// Validate the fixed part and skip the optional length-delimited field.
/// All bounds are expressed as differences before advancing the cursor.
#hol.wat
#borrow(src)
extern "wasm" fn fixed(src : Bytes, len : Int, start : Int) -> Int =
  #|(func (param i32 i32 i32) (result i32)
  #|  (local i32)
  #|  i32.const -1
  #|  local.get 1
  #|  local.get 2
  #|  i32.sub
  #|  i32.const 10
  #|  i32.lt_u
  #|  br_if 0
  #|  drop
  #|  i32.const -1
  #|  local.get 0
  #|  local.get 2
  #|  i32.add
  #|  i32.load8_u offset=0
  #|  i32.const 31
  #|  i32.ne
  #|  br_if 0
  #|  drop
  #|  i32.const -1
  #|  local.get 0
  #|  local.get 2
  #|  i32.add
  #|  i32.load8_u offset=1
  #|  i32.const 139
  #|  i32.ne
  #|  br_if 0
  #|  drop
  #|  i32.const -1
  #|  local.get 0
  #|  local.get 2
  #|  i32.add
  #|  i32.load8_u offset=2
  #|  i32.const 8
  #|  i32.ne
  #|  br_if 0
  #|  drop
  #|  i32.const -1
  #|  local.get 0
  #|  local.get 2
  #|  i32.add
  #|  i32.load8_u offset=3
  #|  i32.const 32
  #|  i32.ge_u
  #|  br_if 0
  #|  drop
  #|  local.get 2
  #|  i32.const 10
  #|  i32.add
  #|  local.get 0
  #|  local.get 2
  #|  i32.add
  #|  i32.load8_u offset=3
  #|  i32.const 4
  #|  i32.and
  #|  i32.eqz
  #|  br_if 0
  #|  drop
  #|  i32.const -1
  #|  local.get 1
  #|  local.get 2
  #|  i32.sub
  #|  i32.const 12
  #|  i32.lt_u
  #|  br_if 0
  #|  drop
  #|  local.get 0
  #|  local.get 2
  #|  i32.add
  #|  i32.load8_u offset=10
  #|  local.get 0
  #|  local.get 2
  #|  i32.add
  #|  i32.load8_u offset=11
  #|  i32.const 8
  #|  i32.shl
  #|  i32.add
  #|  local.set 3
  #|  i32.const -1
  #|  local.get 1
  #|  local.get 2
  #|  i32.sub
  #|  i32.const 12
  #|  i32.sub
  #|  local.get 3
  #|  i32.lt_u
  #|  br_if 0
  #|  drop
  #|  local.get 2
  #|  i32.const 12
  #|  i32.add
  #|  local.get 3
  #|  i32.add)

///|
/// FNAME and FCOMMENT share the same NUL-inclusive scan.
#hol.wat
#borrow(src)
extern "wasm" fn terminated(
  src : Bytes, len : Int, start : Int, pos : Int, mask : Int,
) -> Int =
  #|(func (param i32 i32 i32 i32 i32) (result i32)
  #|  local.get 3
  #|  local.get 0
  #|  local.get 2
  #|  i32.add
  #|  i32.load8_u offset=3
  #|  local.get 4
  #|  i32.and
  #|  i32.eqz
  #|  br_if 0
  #|  drop
  #|  loop
  #|    i32.const -1
  #|    local.get 3
  #|    local.get 1
  #|    i32.ge_u
  #|    br_if 1
  #|    drop
  #|    local.get 0
  #|    local.get 3
  #|    i32.add
  #|    i32.load8_u
  #|    local.set 4
  #|    local.get 3
  #|    i32.const 1
  #|    i32.add
  #|    local.set 3
  #|    local.get 4
  #|    br_if 0
  #|  end
  #|  local.get 3)

///|
/// A present FHCRC covers at least the fixed ten bytes. A zero span
/// therefore unambiguously means that the field is absent.
#hol.wat
#borrow(src)
extern "wasm" fn header_count(src : Bytes, start : Int, pos : Int) -> Int =
  #|(func (param i32 i32 i32) (result i32)
  #|  local.get 2
  #|  local.get 1
  #|  i32.sub
  #|  i32.const 0
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  i32.load8_u offset=3
  #|  i32.const 2
  #|  i32.and
  #|  select)

///|
#hol.wat
#borrow(src)
extern "wasm" fn header_end(
  src : Bytes, len : Int, pos : Int, count : Int, crc : Int,
) -> Int =
  #|(func (param i32 i32 i32 i32 i32) (result i32)
  #|  local.get 2
  #|  local.get 3
  #|  i32.eqz
  #|  br_if 0
  #|  drop
  #|  i32.const -1
  #|  local.get 1
  #|  local.get 2
  #|  i32.sub
  #|  i32.const 2
  #|  i32.lt_u
  #|  br_if 0
  #|  drop
  #|  i32.const -7
  #|  local.get 0
  #|  local.get 2
  #|  i32.add
  #|  i32.load8_u
  #|  local.get 0
  #|  local.get 2
  #|  i32.add
  #|  i32.load8_u offset=1
  #|  i32.const 8
  #|  i32.shl
  #|  i32.add
  #|  local.get 4
  #|  i32.const 65535
  #|  i32.and
  #|  i32.ne
  #|  br_if 0
  #|  drop
  #|  local.get 2
  #|  i32.const 2
  #|  i32.add)

///|
/// The raw cursor is absolute. Publish all four words together only after
/// the complete trailer is available, even if either comparison fails.
#hol.wat
#borrow(src, work)
extern "wasm" fn trailer(
  src : Bytes, len : Int, work : FixedArray[Byte], body : Int, n : Int, crc : Int,
) -> Int =
  #|(func (param i32 i32 i32 i32 i32 i32) (result i32)
  #|  (local i32) (local i32) (local i32)
  #|  local.get 2
  #|  i32.load offset=4092
  #|  local.set 6
  #|  i32.const -1
  #|  local.get 1
  #|  local.get 6
  #|  i32.sub
  #|  i32.const 8
  #|  i32.lt_u
  #|  br_if 0
  #|  drop
  #|  local.get 0
  #|  local.get 6
  #|  i32.add
  #|  i32.load
  #|  local.set 7
  #|  local.get 0
  #|  local.get 6
  #|  i32.add
  #|  i32.load offset=4
  #|  local.set 8
  #|  local.get 2
  #|  local.get 6
  #|  i32.const 8
  #|  i32.add
  #|  i32.store
  #|  local.get 2
  #|  local.get 7
  #|  i32.store offset=4
  #|  local.get 2
  #|  local.get 8
  #|  i32.store offset=8
  #|  local.get 2
  #|  local.get 3
  #|  i32.store offset=12
  #|  i32.const -7
  #|  local.get 4
  #|  local.get 7
  #|  local.get 5
  #|  i32.ne
  #|  local.get 8
  #|  local.get 4
  #|  i32.ne
  #|  i32.or
  #|  select)

///|
#hol.wat
#borrow(work)
extern "wasm" fn consumed(work : FixedArray[Byte]) -> Int =
  #|(func (param i32) (result i32) local.get 0 i32.load)
