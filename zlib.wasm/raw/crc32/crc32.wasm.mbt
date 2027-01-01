///|
/// Local 2 indexes words, local 3 is the reflected register. Build T0
/// with eight branch-free bit steps, then stream through the first seven
/// rows, writing each successor exactly 1024 bytes ahead of its parent.
#hol.wat
#borrow(table)
extern "wasm" fn crc32_init_table_raw(
  table : FixedArray[Byte],
  table_len : Int,
) -> Int =
  #|(func (param i32 i32) (result i32)
  #|  (local i32) (local i32)
  #|  local.get 1
  #|  i32.const 8192
  #|  i32.lt_u
  #|  if
  #|    i32.const -4
  #|    return
  #|  end
  #|  loop
  #|    local.get 2
  #|    i32.const 256
  #|    i32.lt_u
  #|    if
  #|      local.get 2
  #|      local.set 3
  #|      local.get 3
  #|      i32.const 1
  #|      i32.shr_u
  #|      local.get 3
  #|      i32.const 1
  #|      i32.and
  #|      i32.const -306674912
  #|      i32.mul
  #|      i32.xor
  #|      local.set 3
  #|      local.get 3
  #|      i32.const 1
  #|      i32.shr_u
  #|      local.get 3
  #|      i32.const 1
  #|      i32.and
  #|      i32.const -306674912
  #|      i32.mul
  #|      i32.xor
  #|      local.set 3
  #|      local.get 3
  #|      i32.const 1
  #|      i32.shr_u
  #|      local.get 3
  #|      i32.const 1
  #|      i32.and
  #|      i32.const -306674912
  #|      i32.mul
  #|      i32.xor
  #|      local.set 3
  #|      local.get 3
  #|      i32.const 1
  #|      i32.shr_u
  #|      local.get 3
  #|      i32.const 1
  #|      i32.and
  #|      i32.const -306674912
  #|      i32.mul
  #|      i32.xor
  #|      local.set 3
  #|      local.get 3
  #|      i32.const 1
  #|      i32.shr_u
  #|      local.get 3
  #|      i32.const 1
  #|      i32.and
  #|      i32.const -306674912
  #|      i32.mul
  #|      i32.xor
  #|      local.set 3
  #|      local.get 3
  #|      i32.const 1
  #|      i32.shr_u
  #|      local.get 3
  #|      i32.const 1
  #|      i32.and
  #|      i32.const -306674912
  #|      i32.mul
  #|      i32.xor
  #|      local.set 3
  #|      local.get 3
  #|      i32.const 1
  #|      i32.shr_u
  #|      local.get 3
  #|      i32.const 1
  #|      i32.and
  #|      i32.const -306674912
  #|      i32.mul
  #|      i32.xor
  #|      local.set 3
  #|      local.get 3
  #|      i32.const 1
  #|      i32.shr_u
  #|      local.get 3
  #|      i32.const 1
  #|      i32.and
  #|      i32.const -306674912
  #|      i32.mul
  #|      i32.xor
  #|      local.set 3
  #|      local.get 0
  #|      local.get 2
  #|      i32.const 2
  #|      i32.shl
  #|      i32.add
  #|      local.get 3
  #|      i32.store
  #|      local.get 2
  #|      i32.const 1
  #|      i32.add
  #|      local.set 2
  #|      br 1
  #|    end
  #|  end
  #|  i32.const 0
  #|  local.set 2
  #|  loop
  #|    local.get 2
  #|    i32.const 1792
  #|    i32.lt_u
  #|    if
  #|      local.get 0
  #|      local.get 2
  #|      i32.const 2
  #|      i32.shl
  #|      i32.add
  #|      local.get 0
  #|      local.get 2
  #|      i32.const 2
  #|      i32.shl
  #|      i32.add
  #|      i32.load
  #|      local.tee 3
  #|      i32.const 8
  #|      i32.shr_u
  #|      local.get 0
  #|      local.get 3
  #|      i32.const 255
  #|      i32.and
  #|      i32.const 2
  #|      i32.shl
  #|      i32.add
  #|      i32.load
  #|      i32.xor
  #|      i32.store offset=1024
  #|      local.get 2
  #|      i32.const 1
  #|      i32.add
  #|      local.set 2
  #|      br 1
  #|    end
  #|  end
  #|  i32.const 0)

///|
/// Local 1 advances through the slice, local 3 counts bytes remaining.
/// Process 4096-byte blocks as four 1024-byte slicing-by-8 stripes in
/// parallel (c0 in local 0, c1..c3 in locals 5..7), then combine via
/// GF(2) shift-1024 using K1024 = crc_bits(8192, 0x80000000) = 1680310286
/// without needing any extra table bytes beyond the 8192-byte slice table.
/// Remaining bytes fall through to 8-byte slicing and a 1-byte tail.
#hol.wat
#borrow(src, table)
extern "wasm" fn crc32_update_raw(
  crc : Int,
  src : Bytes,
  off : Int,
  len : Int,
  table : FixedArray[Byte],
) -> Int =
  #|(func (param i32 i32 i32 i32 i32) (result i32)
  #|  (local i32) (local i32) (local i32) (local i32) (local i32)
  #|  local.get 0
  #|  i32.const -1
  #|  i32.xor
  #|  local.set 0
  #|  local.get 1
  #|  local.get 2
  #|  i32.add
  #|  local.set 1
  #|  block
  #|    loop
  #|      local.get 3
  #|      i32.const 4096
  #|      i32.lt_u
  #|      br_if 1
  #|      i32.const 0
  #|      local.set 5
  #|      i32.const 0
  #|      local.set 6
  #|      i32.const 0
  #|      local.set 7
  #|      i32.const 1024
  #|      local.set 8
  #|      loop
  #|        local.get 8
  #|        if
  #|          local.get 0
  #|          local.get 1
  #|          i32.load
  #|          i32.xor
  #|          local.set 0
  #|          local.get 1
  #|          i32.load offset=4
  #|          local.set 2
  #|          local.get 4
  #|          local.get 0
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=7168
  #|          local.get 4
  #|          local.get 0
  #|          i32.const 8
  #|          i32.shr_u
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=6144
  #|          i32.xor
  #|          local.get 4
  #|          local.get 0
  #|          i32.const 16
  #|          i32.shr_u
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=5120
  #|          local.get 4
  #|          local.get 0
  #|          i32.const 24
  #|          i32.shr_u
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=4096
  #|          i32.xor
  #|          i32.xor
  #|          local.get 4
  #|          local.get 2
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=3072
  #|          local.get 4
  #|          local.get 2
  #|          i32.const 8
  #|          i32.shr_u
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=2048
  #|          i32.xor
  #|          local.get 4
  #|          local.get 2
  #|          i32.const 16
  #|          i32.shr_u
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=1024
  #|          local.get 4
  #|          local.get 2
  #|          i32.const 24
  #|          i32.shr_u
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load
  #|          i32.xor
  #|          i32.xor
  #|          i32.xor
  #|          local.set 0
  #|          local.get 5
  #|          local.get 1
  #|          i32.load offset=1024
  #|          i32.xor
  #|          local.set 5
  #|          local.get 1
  #|          i32.load offset=1028
  #|          local.set 2
  #|          local.get 4
  #|          local.get 5
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=7168
  #|          local.get 4
  #|          local.get 5
  #|          i32.const 8
  #|          i32.shr_u
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=6144
  #|          i32.xor
  #|          local.get 4
  #|          local.get 5
  #|          i32.const 16
  #|          i32.shr_u
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=5120
  #|          local.get 4
  #|          local.get 5
  #|          i32.const 24
  #|          i32.shr_u
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=4096
  #|          i32.xor
  #|          i32.xor
  #|          local.get 4
  #|          local.get 2
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=3072
  #|          local.get 4
  #|          local.get 2
  #|          i32.const 8
  #|          i32.shr_u
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=2048
  #|          i32.xor
  #|          local.get 4
  #|          local.get 2
  #|          i32.const 16
  #|          i32.shr_u
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=1024
  #|          local.get 4
  #|          local.get 2
  #|          i32.const 24
  #|          i32.shr_u
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load
  #|          i32.xor
  #|          i32.xor
  #|          i32.xor
  #|          local.set 5
  #|          local.get 6
  #|          local.get 1
  #|          i32.load offset=2048
  #|          i32.xor
  #|          local.set 6
  #|          local.get 1
  #|          i32.load offset=2052
  #|          local.set 2
  #|          local.get 4
  #|          local.get 6
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=7168
  #|          local.get 4
  #|          local.get 6
  #|          i32.const 8
  #|          i32.shr_u
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=6144
  #|          i32.xor
  #|          local.get 4
  #|          local.get 6
  #|          i32.const 16
  #|          i32.shr_u
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=5120
  #|          local.get 4
  #|          local.get 6
  #|          i32.const 24
  #|          i32.shr_u
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=4096
  #|          i32.xor
  #|          i32.xor
  #|          local.get 4
  #|          local.get 2
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=3072
  #|          local.get 4
  #|          local.get 2
  #|          i32.const 8
  #|          i32.shr_u
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=2048
  #|          i32.xor
  #|          local.get 4
  #|          local.get 2
  #|          i32.const 16
  #|          i32.shr_u
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=1024
  #|          local.get 4
  #|          local.get 2
  #|          i32.const 24
  #|          i32.shr_u
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load
  #|          i32.xor
  #|          i32.xor
  #|          i32.xor
  #|          local.set 6
  #|          local.get 7
  #|          local.get 1
  #|          i32.load offset=3072
  #|          i32.xor
  #|          local.set 7
  #|          local.get 1
  #|          i32.load offset=3076
  #|          local.set 2
  #|          local.get 4
  #|          local.get 7
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=7168
  #|          local.get 4
  #|          local.get 7
  #|          i32.const 8
  #|          i32.shr_u
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=6144
  #|          i32.xor
  #|          local.get 4
  #|          local.get 7
  #|          i32.const 16
  #|          i32.shr_u
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=5120
  #|          local.get 4
  #|          local.get 7
  #|          i32.const 24
  #|          i32.shr_u
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=4096
  #|          i32.xor
  #|          i32.xor
  #|          local.get 4
  #|          local.get 2
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=3072
  #|          local.get 4
  #|          local.get 2
  #|          i32.const 8
  #|          i32.shr_u
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=2048
  #|          i32.xor
  #|          local.get 4
  #|          local.get 2
  #|          i32.const 16
  #|          i32.shr_u
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=1024
  #|          local.get 4
  #|          local.get 2
  #|          i32.const 24
  #|          i32.shr_u
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load
  #|          i32.xor
  #|          i32.xor
  #|          i32.xor
  #|          local.set 7
  #|          local.get 1
  #|          i32.const 8
  #|          i32.add
  #|          local.set 1
  #|          local.get 8
  #|          i32.const 8
  #|          i32.sub
  #|          local.set 8
  #|          br 1
  #|        end
  #|      end
  #|      i32.const 1680310286
  #|      local.set 9
  #|      i32.const 0
  #|      local.set 2
  #|      i32.const 32
  #|      local.set 8
  #|      loop
  #|        local.get 8
  #|        if
  #|          local.get 2
  #|          local.get 9
  #|          local.get 0
  #|          i32.const 31
  #|          i32.shr_u
  #|          i32.mul
  #|          i32.xor
  #|          local.set 2
  #|          local.get 0
  #|          i32.const 1
  #|          i32.shl
  #|          local.set 0
  #|          local.get 9
  #|          i32.const 1
  #|          i32.shr_u
  #|          local.get 9
  #|          i32.const 1
  #|          i32.and
  #|          i32.const -306674912
  #|          i32.mul
  #|          i32.xor
  #|          local.set 9
  #|          local.get 8
  #|          i32.const 1
  #|          i32.sub
  #|          local.set 8
  #|          br 1
  #|        end
  #|      end
  #|      local.get 2
  #|      local.get 5
  #|      i32.xor
  #|      local.set 0
  #|      i32.const 1680310286
  #|      local.set 9
  #|      i32.const 0
  #|      local.set 2
  #|      i32.const 32
  #|      local.set 8
  #|      loop
  #|        local.get 8
  #|        if
  #|          local.get 2
  #|          local.get 9
  #|          local.get 0
  #|          i32.const 31
  #|          i32.shr_u
  #|          i32.mul
  #|          i32.xor
  #|          local.set 2
  #|          local.get 0
  #|          i32.const 1
  #|          i32.shl
  #|          local.set 0
  #|          local.get 9
  #|          i32.const 1
  #|          i32.shr_u
  #|          local.get 9
  #|          i32.const 1
  #|          i32.and
  #|          i32.const -306674912
  #|          i32.mul
  #|          i32.xor
  #|          local.set 9
  #|          local.get 8
  #|          i32.const 1
  #|          i32.sub
  #|          local.set 8
  #|          br 1
  #|        end
  #|      end
  #|      local.get 2
  #|      local.get 6
  #|      i32.xor
  #|      local.set 0
  #|      i32.const 1680310286
  #|      local.set 9
  #|      i32.const 0
  #|      local.set 2
  #|      i32.const 32
  #|      local.set 8
  #|      loop
  #|        local.get 8
  #|        if
  #|          local.get 2
  #|          local.get 9
  #|          local.get 0
  #|          i32.const 31
  #|          i32.shr_u
  #|          i32.mul
  #|          i32.xor
  #|          local.set 2
  #|          local.get 0
  #|          i32.const 1
  #|          i32.shl
  #|          local.set 0
  #|          local.get 9
  #|          i32.const 1
  #|          i32.shr_u
  #|          local.get 9
  #|          i32.const 1
  #|          i32.and
  #|          i32.const -306674912
  #|          i32.mul
  #|          i32.xor
  #|          local.set 9
  #|          local.get 8
  #|          i32.const 1
  #|          i32.sub
  #|          local.set 8
  #|          br 1
  #|        end
  #|      end
  #|      local.get 2
  #|      local.get 7
  #|      i32.xor
  #|      local.set 0
  #|      local.get 1
  #|      i32.const 3072
  #|      i32.add
  #|      local.set 1
  #|      local.get 3
  #|      i32.const 4096
  #|      i32.sub
  #|      local.set 3
  #|      br 0
  #|    end
  #|  end
  #|  loop
  #|    local.get 3
  #|    i32.const 7
  #|    i32.gt_u
  #|    if
  #|      local.get 0
  #|      local.get 1
  #|      i32.load
  #|      i32.xor
  #|      local.set 0
  #|      local.get 1
  #|      i32.load offset=4
  #|      local.set 2
  #|      local.get 4
  #|      local.get 0
  #|      i32.const 255
  #|      i32.and
  #|      i32.const 2
  #|      i32.shl
  #|      i32.add
  #|      i32.load offset=7168
  #|      local.get 4
  #|      local.get 0
  #|      i32.const 8
  #|      i32.shr_u
  #|      i32.const 255
  #|      i32.and
  #|      i32.const 2
  #|      i32.shl
  #|      i32.add
  #|      i32.load offset=6144
  #|      i32.xor
  #|      local.get 4
  #|      local.get 0
  #|      i32.const 16
  #|      i32.shr_u
  #|      i32.const 255
  #|      i32.and
  #|      i32.const 2
  #|      i32.shl
  #|      i32.add
  #|      i32.load offset=5120
  #|      local.get 4
  #|      local.get 0
  #|      i32.const 24
  #|      i32.shr_u
  #|      i32.const 2
  #|      i32.shl
  #|      i32.add
  #|      i32.load offset=4096
  #|      i32.xor
  #|      i32.xor
  #|      local.get 4
  #|      local.get 2
  #|      i32.const 255
  #|      i32.and
  #|      i32.const 2
  #|      i32.shl
  #|      i32.add
  #|      i32.load offset=3072
  #|      local.get 4
  #|      local.get 2
  #|      i32.const 8
  #|      i32.shr_u
  #|      i32.const 255
  #|      i32.and
  #|      i32.const 2
  #|      i32.shl
  #|      i32.add
  #|      i32.load offset=2048
  #|      i32.xor
  #|      local.get 4
  #|      local.get 2
  #|      i32.const 16
  #|      i32.shr_u
  #|      i32.const 255
  #|      i32.and
  #|      i32.const 2
  #|      i32.shl
  #|      i32.add
  #|      i32.load offset=1024
  #|      local.get 4
  #|      local.get 2
  #|      i32.const 24
  #|      i32.shr_u
  #|      i32.const 2
  #|      i32.shl
  #|      i32.add
  #|      i32.load
  #|      i32.xor
  #|      i32.xor
  #|      i32.xor
  #|      local.set 0
  #|      local.get 1
  #|      i32.const 8
  #|      i32.add
  #|      local.set 1
  #|      local.get 3
  #|      i32.const 8
  #|      i32.sub
  #|      local.set 3
  #|      br 1
  #|    end
  #|  end
  #|  loop
  #|    local.get 3
  #|    if
  #|      local.get 4
  #|      local.get 0
  #|      local.get 1
  #|      i32.load8_u
  #|      i32.xor
  #|      i32.const 255
  #|      i32.and
  #|      i32.const 2
  #|      i32.shl
  #|      i32.add
  #|      i32.load
  #|      local.get 0
  #|      i32.const 8
  #|      i32.shr_u
  #|      i32.xor
  #|      local.set 0
  #|      local.get 1
  #|      i32.const 1
  #|      i32.add
  #|      local.set 1
  #|      local.get 3
  #|      i32.const 1
  #|      i32.sub
  #|      local.set 3
  #|      br 1
  #|    end
  #|  end
  #|  local.get 0
  #|  i32.const -1
  #|  i32.xor)
