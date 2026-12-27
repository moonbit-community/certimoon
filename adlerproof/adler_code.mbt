// Extracted WebAssembly body of the SIMD Adler-32 update kernel.
// Identical across the zlib, deflate, and stream_decode release closures;
// each consumer checks equality against its own extracted code in the HOL kernel.

///|
let adler_update_wat : String =
  #|local.get 1
  #|local.get 2
  #|i32.add
  #|local.set 1
  #|local.get 0
  #|i32.const 65535
  #|i32.and
  #|i32.const 65521
  #|i32.rem_u
  #|local.set 5
  #|local.get 0
  #|i32.const 16
  #|i32.shr_u
  #|i32.const 65521
  #|i32.rem_u
  #|local.set 7
  #|loop
  #|  loop
  #|    local.get 6
  #|    i32.const 5521
  #|    i32.lt_u
  #|    local.get 4
  #|    i32.const 31
  #|    i32.add
  #|    local.get 3
  #|    i32.lt_u
  #|    i32.and
  #|    if
  #|      local.get 9
  #|      local.get 8
  #|      i32x4.add
  #|      local.set 9
  #|      local.get 11
  #|      local.get 1
  #|      local.get 4
  #|      i32.add
  #|      v128.load offset=0 align=2**0
  #|      local.tee 10
  #|      i16x8.extend_low_i8x16_u
  #|      i16x8.add
  #|      local.set 11
  #|      local.get 12
  #|      local.get 10
  #|      i16x8.extend_high_i8x16_u
  #|      i16x8.add
  #|      local.set 12
  #|      local.get 13
  #|      local.get 1
  #|      local.get 4
  #|      i32.add
  #|      v128.load offset=16 align=2**0
  #|      local.tee 15
  #|      i16x8.extend_low_i8x16_u
  #|      i16x8.add
  #|      local.set 13
  #|      local.get 14
  #|      local.get 15
  #|      i16x8.extend_high_i8x16_u
  #|      i16x8.add
  #|      local.set 14
  #|      local.get 8
  #|      local.get 10
  #|      i16x8.extadd_pairwise_i8x16_u
  #|      local.get 15
  #|      i16x8.extadd_pairwise_i8x16_u
  #|      i16x8.add
  #|      i32x4.extadd_pairwise_i16x8_u
  #|      i32x4.add
  #|      local.set 8
  #|      local.get 4
  #|      i32.const 32
  #|      i32.add
  #|      local.set 4
  #|      local.get 6
  #|      i32.const 32
  #|      i32.add
  #|      local.set 6
  #|      br 1
  #|    end
  #|  end
  #|  local.get 6
  #|  if
  #|    local.get 7
  #|    local.get 5
  #|    local.get 6
  #|    i32.mul
  #|    i32.add
  #|    local.get 9
  #|    i32x4.extract_lane 0
  #|    local.get 9
  #|    i32x4.extract_lane 1
  #|    i32.add
  #|    local.get 9
  #|    i32x4.extract_lane 2
  #|    i32.add
  #|    local.get 9
  #|    i32x4.extract_lane 3
  #|    i32.add
  #|    i32.const 5
  #|    i32.shl
  #|    i32.add
  #|    local.get 11
  #|    v128.const i32x4 0x001f0020 0x001d001e 0x001b001c 0x0019001a
  #|    i32x4.extmul_low_i16x8_u
  #|    local.get 11
  #|    v128.const i32x4 0x001f0020 0x001d001e 0x001b001c 0x0019001a
  #|    i32x4.extmul_high_i16x8_u
  #|    i32x4.add
  #|    local.get 12
  #|    v128.const i32x4 0x00170018 0x00150016 0x00130014 0x00110012
  #|    i32x4.extmul_low_i16x8_u
  #|    local.get 12
  #|    v128.const i32x4 0x00170018 0x00150016 0x00130014 0x00110012
  #|    i32x4.extmul_high_i16x8_u
  #|    i32x4.add
  #|    i32x4.add
  #|    local.get 13
  #|    v128.const i32x4 0x000f0010 0x000d000e 0x000b000c 0x0009000a
  #|    i32x4.extmul_low_i16x8_u
  #|    local.get 13
  #|    v128.const i32x4 0x000f0010 0x000d000e 0x000b000c 0x0009000a
  #|    i32x4.extmul_high_i16x8_u
  #|    i32x4.add
  #|    local.get 14
  #|    v128.const i32x4 0x00070008 0x00050006 0x00030004 0x00010002
  #|    i32x4.extmul_low_i16x8_u
  #|    local.get 14
  #|    v128.const i32x4 0x00070008 0x00050006 0x00030004 0x00010002
  #|    i32x4.extmul_high_i16x8_u
  #|    i32x4.add
  #|    i32x4.add
  #|    i32x4.add
  #|    local.tee 10
  #|    i32x4.extract_lane 0
  #|    local.get 10
  #|    i32x4.extract_lane 1
  #|    i32.add
  #|    local.get 10
  #|    i32x4.extract_lane 2
  #|    i32.add
  #|    local.get 10
  #|    i32x4.extract_lane 3
  #|    i32.add
  #|    i32.add
  #|    local.set 7
  #|    local.get 5
  #|    local.get 8
  #|    i32x4.extract_lane 0
  #|    local.get 8
  #|    i32x4.extract_lane 1
  #|    i32.add
  #|    local.get 8
  #|    i32x4.extract_lane 2
  #|    i32.add
  #|    local.get 8
  #|    i32x4.extract_lane 3
  #|    i32.add
  #|    i32.add
  #|    local.set 5
  #|    v128.const i32x4 0x00000000 0x00000000 0x00000000 0x00000000
  #|    local.set 11
  #|    v128.const i32x4 0x00000000 0x00000000 0x00000000 0x00000000
  #|    local.set 12
  #|    v128.const i32x4 0x00000000 0x00000000 0x00000000 0x00000000
  #|    local.set 13
  #|    v128.const i32x4 0x00000000 0x00000000 0x00000000 0x00000000
  #|    local.set 14
  #|    v128.const i32x4 0x00000000 0x00000000 0x00000000 0x00000000
  #|    local.set 9
  #|    v128.const i32x4 0x00000000 0x00000000 0x00000000 0x00000000
  #|    local.set 8
  #|  end
  #|  loop
  #|    local.get 6
  #|    i32.const 5552
  #|    i32.lt_u
  #|    local.get 3
  #|    local.get 4
  #|    i32.gt_u
  #|    i32.and
  #|    if
  #|      local.get 7
  #|      local.get 5
  #|      local.get 1
  #|      local.get 4
  #|      i32.add
  #|      i32.load8_u offset=0 align=2**0
  #|      i32.add
  #|      local.tee 5
  #|      i32.add
  #|      local.set 7
  #|      local.get 4
  #|      i32.const 1
  #|      i32.add
  #|      local.set 4
  #|      local.get 6
  #|      i32.const 1
  #|      i32.add
  #|      local.set 6
  #|      br 1
  #|    end
  #|  end
  #|  local.get 5
  #|  i32.const 65521
  #|  i32.rem_u
  #|  local.set 5
  #|  local.get 7
  #|  i32.const 65521
  #|  i32.rem_u
  #|  local.set 7
  #|  i32.const 0
  #|  local.set 6
  #|  local.get 3
  #|  local.get 4
  #|  i32.gt_u
  #|  br_if 0
  #|end
  #|local.get 7
  #|i32.const 16
  #|i32.shl
  #|local.get 5
  #|i32.or
