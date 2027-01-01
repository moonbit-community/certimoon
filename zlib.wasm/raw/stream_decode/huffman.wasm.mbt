///|
/// Canonical decoder table. Counts, first codes, and symbol offsets are
/// 16-word arrays. Populate cumulative ends, then scatter backwards to
/// leave starting offsets and stable symbol order. The CL tree must be
/// complete. LL and D may be singletons, and D alone may be empty.
#hol.wat
#borrow(state)
extern "wasm" fn build(
  state : FixedArray[Byte],
  widths : Int32,
  count : Int32,
  table : Int32,
  limit : Int32,
  allow_empty : Int32,
) -> Int32 =
  #|(func (param i32 i32 i32 i32 i32 i32) (result i32)
  #|  (local i32) (local i32) (local i32) (local i32) (local i32) (local i32)
  #|  ;; 6 = symbol index, 7 = depth, 8 = row, 9 = occupied, 10 = total, 11 = rank.
  #|  (local.set 1 (i32.add (local.get 0) (local.get 1)))
  #|  (local.set 3 (i32.add (local.get 0) (local.get 3)))
  #|  (memory.fill (local.get 3) (i32.const 0) (i32.const 64))
  #|  (loop
  #|    (local.set 7 (i32.load8_u (i32.add (local.get 1) (local.get 6))))
  #|    (if (i32.gt_u (local.get 7) (local.get 4)) (then (return (i32.const 0))))
  #|    (local.set 8 (i32.add (local.get 3) (i32.shl (local.get 7) (i32.const 2))))
  #|    (i32.store (local.get 8) (i32.add (i32.load (local.get 8)) (i32.const 1)))
  #|    (br_if 0 (i32.lt_u (local.tee 6 (i32.add (local.get 6) (i32.const 1))) (local.get 2))))
  #|  (local.set 7 (i32.const 0))
  #|  (loop
  #|    (local.set 7 (i32.add (local.get 7) (i32.const 1)))
  #|    (local.set 8 (i32.add (local.get 3) (i32.shl (local.get 7) (i32.const 2))))
  #|    (local.set 9 (i32.shl (local.get 9) (i32.const 1)))
  #|    (i32.store offset=64 (local.get 8) (local.get 9))
  #|    (local.set 9 (i32.add (local.get 9) (i32.load (local.get 8))))
  #|    (local.set 10 (i32.add (local.get 10) (i32.load (local.get 8))))
  #|    (i32.store offset=128 (local.get 8) (local.get 10))
  #|    (br_if 0 (i32.lt_u (local.get 7) (local.get 4))))
  #|  ;; Row zero holds the search bound, including the empty alphabet.
  #|  (i32.store (local.get 3)
  #|    (select (local.get 10) (local.get 4) (i32.le_u (local.get 10) (i32.const 1))))
  #|  (if (i32.ne (local.get 9) (i32.shl (i32.const 1) (local.get 4))) (then
  #|    (if (i32.and (local.get 5) (i32.eqz (local.get 10))) (then (return (i32.const 1))))
  #|    (if (i32.or (i32.eq (local.get 4) (i32.const 7))
  #|          (i32.or (i32.ne (local.get 10) (i32.const 1))
  #|                  (i32.ne (i32.load offset=4 (local.get 3)) (i32.const 1))))
  #|      (then (return (i32.const 0))))))
  #|  (loop
  #|    (local.set 6 (i32.sub (local.get 6) (i32.const 1)))
  #|    (if (local.tee 7 (i32.load8_u (i32.add (local.get 1) (local.get 6)))) (then
  #|      (local.set 8 (i32.add (local.get 3) (i32.shl (local.get 7) (i32.const 2))))
  #|      (local.set 11 (i32.sub (i32.load offset=128 (local.get 8)) (i32.const 1)))
  #|      (i32.store offset=128 (local.get 8) (local.get 11))
  #|      (i32.store16 offset=192
  #|        (i32.add (local.get 3) (i32.shl (local.get 11) (i32.const 1))) (local.get 6))))
  #|    (br_if 0 (local.get 6)))
  #|  i32.const 1)

///|
/// Search MSB-first in the canonical tree. A byte is claimed only by
/// reading its first bit. Save the prefix at starvation (-1). An unused
/// branch (-2) cannot be repaired by appending input.
#hol.wat
#borrow(state, src)
extern "wasm" fn symbol(
  state : FixedArray[Byte],
  src : Bytes,
  off : Int32,
  len : Int32,
  table : Int32,
  max_symbols : Int32,
) -> Int32 =
  #|(func (param i32 i32 i32 i32 i32 i32) (result i32)
  #|  (local i32) (local i32) (local i32) (local i32) (local i32) (local i32) (local i32) (local i32)
  #|  ;; 6..10 = consumed, hold, nbits, code, depth. 11..13 = row, rank, result.
  #|  (local.set 1 (i32.add (local.get 1) (local.get 2)))
  #|  (local.set 4 (i32.add (local.get 0) (local.get 4)))
  #|  (local.set 6 (i32.load (local.get 0)))
  #|  (local.set 7 (i32.load offset=48 (local.get 0)))
  #|  (local.set 8 (i32.load offset=52 (local.get 0)))
  #|  (local.set 9 (i32.load offset=72 (local.get 0)))
  #|  (local.set 10 (i32.load offset=76 (local.get 0)))
  #|  (local.set 13 (i32.const -2))
  #|  (block
  #|    (loop
  #|      (br_if 1 (i32.ge_u (local.get 10) (i32.load (local.get 4))))
  #|      (if (i32.eqz (local.get 8)) (then
  #|        (if (i32.eq (local.get 6) (local.get 3)) (then
  #|          (local.set 13 (i32.const -1))
  #|          (br 3)))
  #|        (local.set 7 (i32.load8_u (i32.add (local.get 1) (local.get 6))))
  #|        (local.set 6 (i32.add (local.get 6) (i32.const 1)))
  #|        (local.set 8 (i32.const 8))))
  #|      (local.set 9 (i32.add (i32.shl (local.get 9) (i32.const 1))
  #|                            (i32.and (local.get 7) (i32.const 1))))
  #|      (local.set 7 (i32.shr_u (local.get 7) (i32.const 1)))
  #|      (local.set 8 (i32.sub (local.get 8) (i32.const 1)))
  #|      (local.set 10 (i32.add (local.get 10) (i32.const 1)))
  #|      (local.set 11 (i32.add (local.get 4) (i32.shl (local.get 10) (i32.const 2))))
  #|      (local.set 12 (i32.sub (local.get 9) (i32.load offset=64 (local.get 11))))
  #|      (if (i32.lt_u (local.get 12) (i32.load (local.get 11))) (then
  #|        (local.set 12 (i32.add (local.get 12) (i32.load offset=128 (local.get 11))))
  #|        (br_if 2 (i32.ge_u (local.get 12) (local.get 5)))
  #|        (local.set 13 (i32.load16_u offset=192
  #|          (i32.add (local.get 4) (i32.shl (local.get 12) (i32.const 1)))))
  #|        (br 2)))
  #|      (br_if 0 (i32.lt_u (local.get 10) (i32.const 15)))))
  #|  (i32.store (local.get 0) (local.get 6))
  #|  (i32.store offset=48 (local.get 0) (local.get 7))
  #|  (i32.store offset=52 (local.get 0) (local.get 8))
  #|  (if (i32.ne (local.get 13) (i32.const -1))
  #|    (then (local.set 9 (i32.const 0)) (local.set 10 (i32.const 0))))
  #|  (i32.store offset=72 (local.get 0) (local.get 9))
  #|  (i32.store offset=76 (local.get 0) (local.get 10))
  #|  local.get 13)
