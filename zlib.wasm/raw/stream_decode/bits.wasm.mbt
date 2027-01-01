///|
/// Read a little-endian field of 0..16 bits. Only the field accumulator
/// survives starvation. Refills happen at width zero, so no complete
/// unread byte ever belongs to state. Locals 5..9 are used, hold, nbits,
/// value and got. Local 10 is the width of the next piece.
#hol.wat
#borrow(state, src)
extern "wasm" fn field(
  state : FixedArray[Byte],
  src : Bytes,
  off : Int32,
  len : Int32,
  need : Int32,
) -> Int32 =
  #|(func (param i32 i32 i32 i32 i32) (result i32)
  #|  (local i32) (local i32) (local i32) (local i32) (local i32) (local i32)
  #|  (local.set 1 (i32.add (local.get 1) (local.get 2)))
  #|  (local.set 5 (i32.load (local.get 0)))
  #|  (local.set 6 (i32.load offset=48 (local.get 0)))
  #|  (local.set 7 (i32.load offset=52 (local.get 0)))
  #|  (local.set 8 (i32.load offset=64 (local.get 0)))
  #|  (local.set 9 (i32.load offset=68 (local.get 0)))
  #|  (block
  #|    (loop
  #|      (br_if 1 (i32.ge_u (local.get 9) (local.get 4)))
  #|      (if (i32.eqz (local.get 7)) (then
  #|        (br_if 2 (i32.eq (local.get 5) (local.get 3)))
  #|        (local.set 6 (i32.load8_u (i32.add (local.get 1) (local.get 5))))
  #|        (local.set 5 (i32.add (local.get 5) (i32.const 1)))
  #|        (local.set 7 (i32.const 8))))
  #|      (local.set 10 (i32.sub (local.get 4) (local.get 9)))
  #|      (if (i32.gt_u (local.get 10) (local.get 7))
  #|        (then (local.set 10 (local.get 7))))
  #|      (local.set 8 (i32.or (local.get 8) (i32.shl
  #|        (i32.and (local.get 6) (i32.sub (i32.shl (i32.const 1) (local.get 10)) (i32.const 1)))
  #|        (local.get 9))))
  #|      (local.set 6 (i32.shr_u (local.get 6) (local.get 10)))
  #|      (local.set 7 (i32.sub (local.get 7) (local.get 10)))
  #|      (local.set 9 (i32.add (local.get 9) (local.get 10)))
  #|      (br 0)))
  #|  (i32.store (local.get 0) (local.get 5))
  #|  (i32.store offset=48 (local.get 0) (local.get 6))
  #|  (i32.store offset=52 (local.get 0) (local.get 7))
  #|  (if (result i32) (i32.lt_u (local.get 9) (local.get 4))
  #|    (then
  #|      (i32.store offset=64 (local.get 0) (local.get 8))
  #|      (i32.store offset=68 (local.get 0) (local.get 9))
  #|      (i32.const -1))
  #|    (else
  #|      (i32.store offset=64 (local.get 0) (i32.const 0))
  #|      (i32.store offset=68 (local.get 0) (i32.const 0))
  #|      (local.get 8))))
