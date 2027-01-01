///|
/// Update a caller-validated slice. Normalize both halves even for len == 0.
/// Locals 4..7 are the cursor, s1, s2 and the count since reduction.
/// Locals 8..11 accumulate eight u16 columns each, 12 holds byte sums,
/// 13 the sums before each row, and 14..15 the two halves of the row.
/// At most 173 rows fit, so a column is at most 173 * 255 = 44115.
/// NMAX = 5552 bounds both sums even for a full chunk of 0xff bytes.
#hol.wat
#borrow(src)
pub extern "wasm" fn adler32_update(
  adler : Int,
  src : Bytes,
  off : Int,
  len : Int,
) -> Int =
  #|(func (param i32 i32 i32 i32) (result i32)
  #|  (local i32) (local i32) (local i32) (local i32)
  #|  (local v128) (local v128) (local v128) (local v128)
  #|  (local v128) (local v128) (local v128) (local v128)
  #|  local.get 1
  #|  local.get 2
  #|  i32.add
  #|  local.set 1
  #|  local.get 0
  #|  i32.const 65535
  #|  i32.and
  #|  i32.const 65521
  #|  i32.rem_u
  #|  local.set 5
  #|  local.get 0
  #|  i32.const 16
  #|  i32.shr_u
  #|  i32.const 65521
  #|  i32.rem_u
  #|  local.set 6
  #|  loop
  #|    ;; Each complete row contributes 32 times every earlier byte.
  #|    loop
  #|      local.get 4
  #|      i32.const 31
  #|      i32.add
  #|      local.get 3
  #|      i32.lt_u
  #|      local.get 7
  #|      i32.const 5521
  #|      i32.lt_u
  #|      i32.and
  #|      if
  #|        local.get 1
  #|        local.get 4
  #|        i32.add
  #|        v128.load
  #|        local.set 14
  #|        local.get 1
  #|        local.get 4
  #|        i32.add
  #|        v128.load offset=16
  #|        local.set 15
  #|        local.get 13
  #|        local.get 12
  #|        i32x4.add
  #|        local.set 13
  #|        local.get 8
  #|        local.get 14
  #|        i16x8.extend_low_i8x16_u
  #|        i16x8.add
  #|        local.set 8
  #|        local.get 9
  #|        local.get 14
  #|        i16x8.extend_high_i8x16_u
  #|        i16x8.add
  #|        local.set 9
  #|        local.get 10
  #|        local.get 15
  #|        i16x8.extend_low_i8x16_u
  #|        i16x8.add
  #|        local.set 10
  #|        local.get 11
  #|        local.get 15
  #|        i16x8.extend_high_i8x16_u
  #|        i16x8.add
  #|        local.set 11
  #|        local.get 12
  #|        local.get 14
  #|        i16x8.extadd_pairwise_i8x16_u
  #|        local.get 15
  #|        i16x8.extadd_pairwise_i8x16_u
  #|        i16x8.add
  #|        i32x4.extadd_pairwise_i16x8_u
  #|        i32x4.add
  #|        local.set 12
  #|        local.get 4
  #|        i32.const 32
  #|        i32.add
  #|        local.set 4
  #|        local.get 7
  #|        i32.const 32
  #|        i32.add
  #|        local.set 7
  #|        br 1
  #|      end
  #|    end
  #|    local.get 7
  #|    if
  #|      ;; Multiply columns only once per block. Widen before multiplying.
  #|      local.get 8
  #|      v128.const i8x16 32 0 31 0 30 0 29 0 28 0 27 0 26 0 25 0
  #|      i32x4.extmul_low_i16x8_u
  #|      local.get 8
  #|      v128.const i8x16 32 0 31 0 30 0 29 0 28 0 27 0 26 0 25 0
  #|      i32x4.extmul_high_i16x8_u
  #|      i32x4.add
  #|      local.get 9
  #|      v128.const i8x16 24 0 23 0 22 0 21 0 20 0 19 0 18 0 17 0
  #|      i32x4.extmul_low_i16x8_u
  #|      local.get 9
  #|      v128.const i8x16 24 0 23 0 22 0 21 0 20 0 19 0 18 0 17 0
  #|      i32x4.extmul_high_i16x8_u
  #|      i32x4.add
  #|      i32x4.add
  #|      local.get 10
  #|      v128.const i8x16 16 0 15 0 14 0 13 0 12 0 11 0 10 0 9 0
  #|      i32x4.extmul_low_i16x8_u
  #|      local.get 10
  #|      v128.const i8x16 16 0 15 0 14 0 13 0 12 0 11 0 10 0 9 0
  #|      i32x4.extmul_high_i16x8_u
  #|      i32x4.add
  #|      local.get 11
  #|      v128.const i8x16 8 0 7 0 6 0 5 0 4 0 3 0 2 0 1 0
  #|      i32x4.extmul_low_i16x8_u
  #|      local.get 11
  #|      v128.const i8x16 8 0 7 0 6 0 5 0 4 0 3 0 2 0 1 0
  #|      i32x4.extmul_high_i16x8_u
  #|      i32x4.add
  #|      i32x4.add
  #|      i32x4.add
  #|      local.set 14
  #|      local.get 6
  #|      local.get 7
  #|      local.get 5
  #|      i32.mul
  #|      i32.add
  #|      local.get 13
  #|      i32x4.extract_lane 0
  #|      local.get 13
  #|      i32x4.extract_lane 1
  #|      i32.add
  #|      local.get 13
  #|      i32x4.extract_lane 2
  #|      i32.add
  #|      local.get 13
  #|      i32x4.extract_lane 3
  #|      i32.add
  #|      i32.const 5
  #|      i32.shl
  #|      i32.add
  #|      local.get 14
  #|      i32x4.extract_lane 0
  #|      local.get 14
  #|      i32x4.extract_lane 1
  #|      i32.add
  #|      local.get 14
  #|      i32x4.extract_lane 2
  #|      i32.add
  #|      local.get 14
  #|      i32x4.extract_lane 3
  #|      i32.add
  #|      i32.add
  #|      local.set 6
  #|      local.get 5
  #|      local.get 12
  #|      i32x4.extract_lane 0
  #|      local.get 12
  #|      i32x4.extract_lane 1
  #|      i32.add
  #|      local.get 12
  #|      i32x4.extract_lane 2
  #|      i32.add
  #|      local.get 12
  #|      i32x4.extract_lane 3
  #|      i32.add
  #|      i32.add
  #|      local.set 5
  #|      ;; Reset the six accumulators before the next NMAX block.
  #|      v128.const i8x16 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  #|      local.set 8
  #|      v128.const i8x16 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  #|      local.set 9
  #|      v128.const i8x16 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  #|      local.set 10
  #|      v128.const i8x16 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  #|      local.set 11
  #|      v128.const i8x16 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  #|      local.set 12
  #|      v128.const i8x16 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  #|      local.set 13
  #|    end
  #|    ;; Scalar tail, also the entire path for a short output.
  #|    loop
  #|      local.get 4
  #|      local.get 3
  #|      i32.lt_u
  #|      local.get 7
  #|      i32.const 5552
  #|      i32.lt_u
  #|      i32.and
  #|      if
  #|        local.get 6
  #|        local.get 5
  #|        local.get 1
  #|        local.get 4
  #|        i32.add
  #|        i32.load8_u
  #|        i32.add
  #|        local.tee 5
  #|        i32.add
  #|        local.set 6
  #|        local.get 4
  #|        i32.const 1
  #|        i32.add
  #|        local.set 4
  #|        local.get 7
  #|        i32.const 1
  #|        i32.add
  #|        local.set 7
  #|        br 1
  #|      end
  #|    end
  #|    local.get 5
  #|    i32.const 65521
  #|    i32.rem_u
  #|    local.set 5
  #|    local.get 6
  #|    i32.const 65521
  #|    i32.rem_u
  #|    local.set 6
  #|    i32.const 0
  #|    local.set 7
  #|    local.get 4
  #|    local.get 3
  #|    i32.lt_u
  #|    br_if 0
  #|  end
  #|  local.get 6
  #|  i32.const 16
  #|  i32.shl
  #|  local.get 5
  #|  i32.or)

///|
/// A non-escaping alias for the duration of the checksum call. Both byte
/// array types have the same linear-memory payload on the Wasm backend.
fn payload(dst : FixedArray[Byte]) -> Bytes = "%identity"

///|
#hol.wat
#borrow(work)
extern "wasm" fn expected(work : FixedArray[Byte]) -> Int =
  #|(func (param i32) (result i32) local.get 0 i32.load offset=4)

///|
#borrow(dst, work)
pub fn adler32_finish(
  dst : FixedArray[Byte],
  n : Int,
  work : FixedArray[Byte],
) -> Int {
  if adler32_update(1, payload(dst), 0, n) == expected(work) { n } else { -1 }
}
