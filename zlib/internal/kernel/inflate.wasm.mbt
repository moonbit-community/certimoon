///|
/// Locals 6..10 hold ip, out_pos, the low-bit-first buffer, its width
/// and the CINFO window. 11..12 hold BFINAL and the token/header switch.
/// 13..18 are code, depth, base, extra width, length and distance.
/// Each refill appends one byte only while a field is incomplete, so
/// at most 20 bits are live and fewer than eight remain after a field.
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
  #|  (local i32) (local i32) (local i32) (local i32)
  #|  (local i32) (local i32) (local i32) (local i32)
  #|  (local i32)
  #|  ;; Reject a short workspace before touching any buffer.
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
  #|  ;; RFC 1950 window = 2^(CINFO + 8).
  #|  i32.const 1
  #|  local.get 0
  #|  local.get 6
  #|  i32.add
  #|  i32.load8_u
  #|  i32.const 4
  #|  i32.shr_u
  #|  i32.const 8
  #|  i32.add
  #|  i32.shl
  #|  local.set 10
  #|  i32.const 2
  #|  local.set 6
  #|  ;; One iteration handles a header, a fixed token, or both.
  #|  loop
  #|    block
  #|      block
  #|        local.get 12
  #|        br_if 0
  #|        ;; Refill for BFINAL and BTYPE at the current bit position.
  #|        loop
  #|          local.get 9
  #|          i32.const 3
  #|          i32.lt_u
  #|          if
  #|            i32.const -1
  #|            local.get 6
  #|            local.get 1
  #|            i32.ge_u
  #|            br_if 5
  #|            drop
  #|            local.get 8
  #|            local.get 0
  #|            local.get 6
  #|            i32.add
  #|            i32.load8_u
  #|            local.get 9
  #|            i32.shl
  #|            i32.add
  #|            local.set 8
  #|            local.get 6
  #|            i32.const 1
  #|            i32.add
  #|            local.set 6
  #|            local.get 9
  #|            i32.const 8
  #|            i32.add
  #|            local.set 9
  #|            br 1
  #|          end
  #|        end
  #|        local.get 8
  #|        i32.const 1
  #|        i32.and
  #|        local.set 11
  #|        local.get 8
  #|        i32.const 1
  #|        i32.shr_u
  #|        i32.const 3
  #|        i32.and
  #|        local.set 13
  #|        local.get 8
  #|        i32.const 3
  #|        i32.shr_u
  #|        local.set 8
  #|        local.get 9
  #|        i32.const 3
  #|        i32.sub
  #|        local.set 9
  #|        i32.const -1
  #|        local.get 13
  #|        i32.const 1
  #|        i32.gt_u
  #|        br_if 3
  #|        drop
  #|        local.get 13
  #|        local.set 12
  #|        local.get 12
  #|        br_if 0
  #|        ;; Stored block. Rewind whole buffered bytes and discard padding.
  #|        local.get 6
  #|        local.get 9
  #|        i32.const 3
  #|        i32.shr_u
  #|        i32.sub
  #|        local.set 6
  #|        i32.const 0
  #|        local.set 8
  #|        i32.const 0
  #|        local.set 9
  #|        i32.const -1
  #|        local.get 1
  #|        local.get 6
  #|        i32.sub
  #|        i32.const 4
  #|        i32.lt_u
  #|        br_if 3
  #|        drop
  #|        i32.const -1
  #|        local.get 0
  #|        local.get 6
  #|        i32.add
  #|        i32.load8_u offset=0
  #|        i32.const 256
  #|        local.get 0
  #|        local.get 6
  #|        i32.add
  #|        i32.load8_u offset=1
  #|        i32.mul
  #|        i32.add
  #|        local.tee 17
  #|        local.get 0
  #|        local.get 6
  #|        i32.add
  #|        i32.load8_u offset=2
  #|        i32.const 256
  #|        local.get 0
  #|        local.get 6
  #|        i32.add
  #|        i32.load8_u offset=3
  #|        i32.mul
  #|        i32.add
  #|        i32.xor
  #|        i32.const 65535
  #|        i32.ne
  #|        br_if 3
  #|        drop
  #|        local.get 6
  #|        i32.const 4
  #|        i32.add
  #|        local.set 6
  #|        ;; Validate the complete payload before testing destination space.
  #|        i32.const -1
  #|        local.get 1
  #|        local.get 6
  #|        i32.sub
  #|        local.get 17
  #|        i32.lt_u
  #|        br_if 3
  #|        drop
  #|        i32.const -2
  #|        local.get 3
  #|        local.get 7
  #|        i32.sub
  #|        local.get 17
  #|        i32.lt_u
  #|        br_if 3
  #|        drop
  #|        loop
  #|          local.get 17
  #|          if
  #|            local.get 2
  #|            local.get 7
  #|            i32.add
  #|            local.get 0
  #|            local.get 6
  #|            i32.add
  #|            i32.load8_u
  #|            i32.store8
  #|            local.get 6
  #|            i32.const 1
  #|            i32.add
  #|            local.set 6
  #|            local.get 7
  #|            i32.const 1
  #|            i32.add
  #|            local.set 7
  #|            local.get 17
  #|            i32.const 1
  #|            i32.sub
  #|            local.set 17
  #|            br 1
  #|          end
  #|        end
  #|        br 1
  #|      end
  #|      ;; Fixed literal/length. Append one bit at a time in code order.
  #|      i32.const 0
  #|      local.set 13
  #|      i32.const 0
  #|      local.set 14
  #|      loop
  #|        local.get 9
  #|        i32.eqz
  #|        if
  #|          i32.const -1
  #|          local.get 6
  #|          local.get 1
  #|          i32.ge_u
  #|          br_if 4
  #|          drop
  #|          local.get 0
  #|          local.get 6
  #|          i32.add
  #|          i32.load8_u
  #|          local.set 8
  #|          local.get 6
  #|          i32.const 1
  #|          i32.add
  #|          local.set 6
  #|          i32.const 8
  #|          local.set 9
  #|        end
  #|        local.get 13
  #|        i32.const 2
  #|        i32.mul
  #|        local.get 8
  #|        i32.const 1
  #|        i32.and
  #|        i32.add
  #|        local.set 13
  #|        local.get 8
  #|        i32.const 1
  #|        i32.shr_u
  #|        local.set 8
  #|        local.get 9
  #|        i32.const 1
  #|        i32.sub
  #|        local.set 9
  #|        local.get 14
  #|        i32.const 1
  #|        i32.add
  #|        local.set 14
  #|        ;; Canonical first + count at depths below 7, 7, 8, 9 is 0, 24, 200, 512.
  #|        local.get 13
  #|        i32.const 0
  #|        i32.const 24
  #|        i32.const 200
  #|        i32.const 512
  #|        local.get 14
  #|        i32.const 8
  #|        i32.eq
  #|        select
  #|        local.get 14
  #|        i32.const 7
  #|        i32.eq
  #|        select
  #|        local.get 14
  #|        i32.const 7
  #|        i32.lt_u
  #|        select
  #|        i32.ge_u
  #|        br_if 0
  #|      end
  #|      ;; Invert the rank within the 7-, 8- or 9-bit canonical run.
  #|      local.get 13
  #|      i32.const 256
  #|      i32.add
  #|      local.get 13
  #|      i32.const 48
  #|      i32.sub
  #|      local.get 13
  #|      i32.const 88
  #|      i32.add
  #|      local.get 13
  #|      i32.const 256
  #|      i32.sub
  #|      local.get 14
  #|      i32.const 8
  #|      i32.eq
  #|      select
  #|      local.get 13
  #|      i32.const 192
  #|      i32.lt_u
  #|      select
  #|      local.get 14
  #|      i32.const 7
  #|      i32.eq
  #|      select
  #|      local.set 13
  #|      i32.const -1
  #|      local.get 13
  #|      i32.const 285
  #|      i32.gt_u
  #|      br_if 2
  #|      drop
  #|      local.get 13
  #|      i32.const 256
  #|      i32.eq
  #|      if
  #|        i32.const 0
  #|        local.set 12
  #|        br 1
  #|      end
  #|      local.get 13
  #|      i32.const 256
  #|      i32.lt_u
  #|      if
  #|        i32.const -2
  #|        local.get 3
  #|        local.get 7
  #|        i32.eq
  #|        br_if 3
  #|        drop
  #|        local.get 2
  #|        local.get 7
  #|        i32.add
  #|        local.get 13
  #|        i32.store8
  #|        local.get 7
  #|        i32.const 1
  #|        i32.add
  #|        local.set 7
  #|        br 2
  #|      end
  #|      ;; Length index = symbol - 257. Index 28 has no extra bits.
  #|      local.get 13
  #|      i32.const 257
  #|      i32.sub
  #|      local.set 13
  #|      i32.const 0
  #|      i32.const 0
  #|      local.get 13
  #|      i32.const 2
  #|      i32.shr_u
  #|      i32.const 1
  #|      i32.sub
  #|      local.get 13
  #|      i32.const 8
  #|      i32.lt_u
  #|      select
  #|      local.get 13
  #|      i32.const 28
  #|      i32.eq
  #|      select
  #|      local.set 16
  #|      i32.const 258
  #|      i32.const 3
  #|      local.get 13
  #|      local.get 13
  #|      i32.const 3
  #|      i32.and
  #|      i32.const 4
  #|      i32.add
  #|      local.get 16
  #|      i32.shl
  #|      local.get 13
  #|      i32.const 8
  #|      i32.lt_u
  #|      select
  #|      i32.add
  #|      local.get 13
  #|      i32.const 28
  #|      i32.eq
  #|      select
  #|      local.set 15
  #|      ;; Read the length extra field in little-endian bit order.
  #|      loop
  #|        local.get 9
  #|        local.get 16
  #|        i32.lt_u
  #|        if
  #|          i32.const -1
  #|          local.get 6
  #|          local.get 1
  #|          i32.ge_u
  #|          br_if 4
  #|          drop
  #|          local.get 8
  #|          local.get 0
  #|          local.get 6
  #|          i32.add
  #|          i32.load8_u
  #|          local.get 9
  #|          i32.shl
  #|          i32.add
  #|          local.set 8
  #|          local.get 6
  #|          i32.const 1
  #|          i32.add
  #|          local.set 6
  #|          local.get 9
  #|          i32.const 8
  #|          i32.add
  #|          local.set 9
  #|          br 1
  #|        end
  #|      end
  #|      local.get 15
  #|      local.get 8
  #|      i32.const 1
  #|      local.get 16
  #|      i32.shl
  #|      i32.const 1
  #|      i32.sub
  #|      i32.and
  #|      i32.add
  #|      local.set 17
  #|      local.get 8
  #|      local.get 16
  #|      i32.shr_u
  #|      local.set 8
  #|      local.get 9
  #|      local.get 16
  #|      i32.sub
  #|      local.set 9
  #|      ;; Fixed distances have one canonical run of 32 five-bit codes.
  #|      i32.const 0
  #|      local.set 13
  #|      i32.const 0
  #|      local.set 14
  #|      loop
  #|        local.get 9
  #|        i32.eqz
  #|        if
  #|          i32.const -1
  #|          local.get 6
  #|          local.get 1
  #|          i32.ge_u
  #|          br_if 4
  #|          drop
  #|          local.get 0
  #|          local.get 6
  #|          i32.add
  #|          i32.load8_u
  #|          local.set 8
  #|          local.get 6
  #|          i32.const 1
  #|          i32.add
  #|          local.set 6
  #|          i32.const 8
  #|          local.set 9
  #|        end
  #|        local.get 13
  #|        i32.const 2
  #|        i32.mul
  #|        local.get 8
  #|        i32.const 1
  #|        i32.and
  #|        i32.add
  #|        local.set 13
  #|        local.get 8
  #|        i32.const 1
  #|        i32.shr_u
  #|        local.set 8
  #|        local.get 9
  #|        i32.const 1
  #|        i32.sub
  #|        local.set 9
  #|        local.get 14
  #|        i32.const 1
  #|        i32.add
  #|        local.set 14
  #|        local.get 14
  #|        i32.const 5
  #|        i32.lt_u
  #|        br_if 0
  #|      end
  #|      i32.const -1
  #|      local.get 13
  #|      i32.const 29
  #|      i32.gt_u
  #|      br_if 2
  #|      drop
  #|      ;; Distance base and extra width. Codes 30 and 31 were rejected above.
  #|      i32.const 0
  #|      local.get 13
  #|      i32.const 1
  #|      i32.shr_u
  #|      i32.const 1
  #|      i32.sub
  #|      local.get 13
  #|      i32.const 4
  #|      i32.lt_u
  #|      select
  #|      local.set 16
  #|      i32.const 1
  #|      local.get 13
  #|      local.get 13
  #|      i32.const 1
  #|      i32.and
  #|      i32.const 2
  #|      i32.add
  #|      local.get 16
  #|      i32.shl
  #|      local.get 13
  #|      i32.const 4
  #|      i32.lt_u
  #|      select
  #|      i32.add
  #|      local.set 15
  #|      loop
  #|        local.get 9
  #|        local.get 16
  #|        i32.lt_u
  #|        if
  #|          i32.const -1
  #|          local.get 6
  #|          local.get 1
  #|          i32.ge_u
  #|          br_if 4
  #|          drop
  #|          local.get 8
  #|          local.get 0
  #|          local.get 6
  #|          i32.add
  #|          i32.load8_u
  #|          local.get 9
  #|          i32.shl
  #|          i32.add
  #|          local.set 8
  #|          local.get 6
  #|          i32.const 1
  #|          i32.add
  #|          local.set 6
  #|          local.get 9
  #|          i32.const 8
  #|          i32.add
  #|          local.set 9
  #|          br 1
  #|        end
  #|      end
  #|      local.get 15
  #|      local.get 8
  #|      i32.const 1
  #|      local.get 16
  #|      i32.shl
  #|      i32.const 1
  #|      i32.sub
  #|      i32.and
  #|      i32.add
  #|      local.set 18
  #|      local.get 8
  #|      local.get 16
  #|      i32.shr_u
  #|      local.set 8
  #|      local.get 9
  #|      local.get 16
  #|      i32.sub
  #|      local.set 9
  #|      ;; Check history and window before testing space for the entire match.
  #|      i32.const -1
  #|      local.get 18
  #|      local.get 7
  #|      i32.gt_u
  #|      br_if 2
  #|      drop
  #|      i32.const -1
  #|      local.get 18
  #|      local.get 10
  #|      i32.gt_u
  #|      br_if 2
  #|      drop
  #|      i32.const -2
  #|      local.get 3
  #|      local.get 7
  #|      i32.sub
  #|      local.get 17
  #|      i32.lt_u
  #|      br_if 2
  #|      drop
  #|      ;; Each read sees earlier writes, including those in this match.
  #|      loop
  #|        local.get 17
  #|        if
  #|          local.get 2
  #|          local.get 7
  #|          i32.add
  #|          local.get 2
  #|          local.get 7
  #|          local.get 18
  #|          i32.sub
  #|          i32.add
  #|          i32.load8_u
  #|          i32.store8
  #|          local.get 7
  #|          i32.const 1
  #|          i32.add
  #|          local.set 7
  #|          local.get 17
  #|          i32.const 1
  #|          i32.sub
  #|          local.set 17
  #|          br 1
  #|        end
  #|      end
  #|      br 1
  #|    end
  #|    ;; EOB or stored block end. Preserve the history for the next block.
  #|    local.get 11
  #|    i32.eqz
  #|    br_if 0
  #|  end
  #|  ;; Align to the trailer. The first unconsumed byte is ip - (nbits >> 3) + 4.
  #|  local.get 6
  #|  local.get 9
  #|  i32.const 3
  #|  i32.shr_u
  #|  i32.sub
  #|  local.set 6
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
