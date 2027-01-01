///|
/// Only valid for the dynamic extent of a call borrowing the array.
#hol.wat
#borrow(state)
extern "wasm" fn address(state : FixedArray[Byte]) -> Int32 =
  #|(func (param i32) (result i32) local.get 0)

///|
#hol.wat
#borrow(state)
pub extern "wasm" fn read(state : FixedArray[Byte], off : Int32) -> Int32 =
  #|(func (param i32 i32) (result i32)
  #|  (i32.load (i32.add (local.get 0) (local.get 1))))

///|
#hol.wat
#borrow(state)
extern "wasm" fn write(
  state : FixedArray[Byte],
  off : Int32,
  value : Int32,
) -> Int32 =
  #|(func (param i32 i32 i32) (result i32)
  #|  (i32.store (i32.add (local.get 0) (local.get 1)) (local.get 2))
  #|  i32.const 0)

///|
#hol.wat
#borrow(state)
extern "wasm" fn write_be(
  state : FixedArray[Byte],
  off : Int32,
  value : Int32,
) -> Int32 =
  #|(func (param i32 i32 i32) (result i32)
  #|  (local.set 0 (i32.add (local.get 0) (local.get 1)))
  #|  (i32.store8 (local.get 0) (i32.shr_u (local.get 2) (i32.const 24)))
  #|  (i32.store8 offset=1 (local.get 0) (i32.shr_u (local.get 2) (i32.const 16)))
  #|  (i32.store8 offset=2 (local.get 0) (i32.shr_u (local.get 2) (i32.const 8)))
  #|  (i32.store8 offset=3 (local.get 0) (local.get 2))
  #|  i32.const 0)

///|
/// The header and six control words are the only zeroed regions.
#hol.wat
#borrow(state)
extern "wasm" fn clear(state : FixedArray[Byte]) -> Int32 =
  #|(func (param i32) (result i32)
  #|  (memory.fill (local.get 0) (i32.const 0) (i32.const 256))
  #|  (memory.fill (i32.add (local.get 0) (i32.const 98592)) (i32.const 0) (i32.const 24))
  #|  i32.const 0)

///|
#hol.wat
#borrow(dst, src)
extern "wasm" fn copy(
  dst : FixedArray[Byte],
  off : Int32,
  src : Bytes,
  start : Int32,
  n : Int32,
) -> Int32 =
  #|(func (param i32 i32 i32 i32 i32) (result i32)
  #|  (memory.copy (i32.add (local.get 0) (local.get 1))
  #|               (i32.add (local.get 2) (local.get 3)) (local.get 4))
  #|  i32.const 0)

///|
/// Borrow the payload as bytes during a disjoint copy.
fn payload(state : FixedArray[Byte]) -> Bytes = "%identity"

///|
#hol.wat
#borrow(state)
extern "wasm" fn write16(
  state : FixedArray[Byte],
  off : Int32,
  value : Int32,
) -> Int32 =
  #|(func (param i32 i32 i32) (result i32)
  #|  (i32.store16 (i32.add (local.get 0) (local.get 1)) (local.get 2))
  #|  i32.const 0)
