///|
/// Locals 6..10 hold ip, out_pos, the low-bit-first buffer, its width
/// and the CINFO window. 11..12 hold BFINAL and the token/header switch.
/// 13..18 are code, depth, base, extra width, length and distance.
/// 19..21 hold nLL, nD and nCL. 22..28 are scratch registers.
/// Scratch word indices below are relative to work + 8. Widths occupy
/// 0..317 and 320..338. Each table (340, 412, 752) has counts, first
/// codes, offsets and sorted symbols at +0, +16, +32 and +48. The
/// builders reuse the cursor array at 840 after clearing it.
/// Once both trees are validated the width vector is dead. Reuse 0..255
/// and 256..319 for the literal and distance roots. Speculative refills
/// keep at most 31 bits. EOB rewinds whole unread bytes before dispatch.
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
  #|  (local i32) (local i32) (local i32) (local i32) (local i32)
  #|  (local i32) (local i32) (local i32) (local i32) (local i32)
  #|  ;; Reject a short workspace before touching any buffer.
  #|  i32.const -4
  #|  local.get 5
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
  #|  ;; One iteration handles a header, a compressed token, or both.
  #|  loop
  #|    block
  #|      block
  #|        block
  #|          local.get 12
  #|          br_if 1
  #|          ;; Refill for BFINAL and BTYPE at the current bit position.
  #|          loop
  #|            local.get 9
  #|            i32.const 3
  #|            i32.lt_u
  #|            if
  #|              i32.const -1
  #|              local.get 6
  #|              local.get 1
  #|              i32.ge_u
  #|              br_if 6
  #|              drop
  #|              local.get 8
  #|              local.get 0
  #|              local.get 6
  #|              i32.add
  #|              i32.load8_u
  #|              local.get 9
  #|              i32.shl
  #|              i32.add
  #|              local.set 8
  #|              local.get 6
  #|              i32.const 1
  #|              i32.add
  #|              local.set 6
  #|              local.get 9
  #|              i32.const 8
  #|              i32.add
  #|              local.set 9
  #|              br 1
  #|            end
  #|          end
  #|          local.get 8
  #|          i32.const 1
  #|          i32.and
  #|          local.set 11
  #|          local.get 8
  #|          i32.const 1
  #|          i32.shr_u
  #|          i32.const 3
  #|          i32.and
  #|          local.set 13
  #|          local.get 8
  #|          i32.const 3
  #|          i32.shr_u
  #|          local.set 8
  #|          local.get 9
  #|          i32.const 3
  #|          i32.sub
  #|          local.set 9
  #|          i32.const -1
  #|          local.get 13
  #|          i32.const 2
  #|          i32.gt_u
  #|          br_if 4
  #|          drop
  #|          local.get 13
  #|          local.set 12
  #|          local.get 12
  #|          i32.const 2
  #|          i32.eq
  #|          br_if 0
  #|          local.get 12
  #|          br_if 1
  #|          ;; Stored block. Rewind whole buffered bytes and discard padding.
  #|          local.get 6
  #|          local.get 9
  #|          i32.const 3
  #|          i32.shr_u
  #|          i32.sub
  #|          local.set 6
  #|          i32.const 0
  #|          local.set 8
  #|          i32.const 0
  #|          local.set 9
  #|          i32.const -1
  #|          local.get 1
  #|          local.get 6
  #|          i32.sub
  #|          i32.const 4
  #|          i32.lt_u
  #|          br_if 4
  #|          drop
  #|          i32.const -1
  #|          local.get 0
  #|          local.get 6
  #|          i32.add
  #|          i32.load8_u offset=0
  #|          i32.const 256
  #|          local.get 0
  #|          local.get 6
  #|          i32.add
  #|          i32.load8_u offset=1
  #|          i32.mul
  #|          i32.add
  #|          local.tee 17
  #|          local.get 0
  #|          local.get 6
  #|          i32.add
  #|          i32.load8_u offset=2
  #|          i32.const 256
  #|          local.get 0
  #|          local.get 6
  #|          i32.add
  #|          i32.load8_u offset=3
  #|          i32.mul
  #|          i32.add
  #|          i32.xor
  #|          i32.const 65535
  #|          i32.ne
  #|          br_if 4
  #|          drop
  #|          local.get 6
  #|          i32.const 4
  #|          i32.add
  #|          local.set 6
  #|          ;; Validate the complete payload before testing destination space.
  #|          i32.const -1
  #|          local.get 1
  #|          local.get 6
  #|          i32.sub
  #|          local.get 17
  #|          i32.lt_u
  #|          br_if 4
  #|          drop
  #|          i32.const -2
  #|          local.get 3
  #|          local.get 7
  #|          i32.sub
  #|          local.get 17
  #|          i32.lt_u
  #|          br_if 4
  #|          drop
  #|          ;; Copy whole words only inside the validated payload.
  #|          loop
  #|            local.get 17
  #|            i32.const 4
  #|            i32.ge_u
  #|            if
  #|              local.get 2
  #|              local.get 7
  #|              i32.add
  #|              local.get 0
  #|              local.get 6
  #|              i32.add
  #|              i32.load
  #|              i32.store
  #|              local.get 6
  #|              i32.const 4
  #|              i32.add
  #|              local.set 6
  #|              local.get 7
  #|              i32.const 4
  #|              i32.add
  #|              local.set 7
  #|              local.get 17
  #|              i32.const 4
  #|              i32.sub
  #|              local.set 17
  #|              br 1
  #|            end
  #|          end
  #|          loop
  #|            local.get 17
  #|            if
  #|              local.get 2
  #|              local.get 7
  #|              i32.add
  #|              local.get 0
  #|              local.get 6
  #|              i32.add
  #|              i32.load8_u
  #|              i32.store8
  #|              local.get 6
  #|              i32.const 1
  #|              i32.add
  #|              local.set 6
  #|              local.get 7
  #|              i32.const 1
  #|              i32.add
  #|              local.set 7
  #|              local.get 17
  #|              i32.const 1
  #|              i32.sub
  #|              local.set 17
  #|              br 1
  #|            end
  #|          end
  #|          br 2
  #|        end
  #|        ;; Read HLIT, HDIST and HCLEN. Refill separately to keep the buffer below 21 bits.
  #|        loop
  #|          local.get 9
  #|          i32.const 5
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
  #|        i32.const 257
  #|        local.get 8
  #|        i32.const 1
  #|        i32.const 5
  #|        i32.shl
  #|        i32.const 1
  #|        i32.sub
  #|        i32.and
  #|        i32.add
  #|        local.set 19
  #|        local.get 8
  #|        i32.const 5
  #|        i32.shr_u
  #|        local.set 8
  #|        local.get 9
  #|        i32.const 5
  #|        i32.sub
  #|        local.set 9
  #|        loop
  #|          local.get 9
  #|          i32.const 5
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
  #|        i32.const 1
  #|        local.get 8
  #|        i32.const 1
  #|        i32.const 5
  #|        i32.shl
  #|        i32.const 1
  #|        i32.sub
  #|        i32.and
  #|        i32.add
  #|        local.set 20
  #|        local.get 8
  #|        i32.const 5
  #|        i32.shr_u
  #|        local.set 8
  #|        local.get 9
  #|        i32.const 5
  #|        i32.sub
  #|        local.set 9
  #|        loop
  #|          local.get 9
  #|          i32.const 4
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
  #|        i32.const 4
  #|        local.get 8
  #|        i32.const 1
  #|        i32.const 4
  #|        i32.shl
  #|        i32.const 1
  #|        i32.sub
  #|        i32.and
  #|        i32.add
  #|        local.set 21
  #|        local.get 8
  #|        i32.const 4
  #|        i32.shr_u
  #|        local.set 8
  #|        local.get 9
  #|        i32.const 4
  #|        i32.sub
  #|        local.set 9
  #|        i32.const -1
  #|        local.get 19
  #|        i32.const 286
  #|        i32.gt_u
  #|        br_if 3
  #|        drop
  #|        ;; The omitted code-length widths are zero, even on a reused workspace.
  #|        i32.const 0
  #|        local.set 22
  #|        loop
  #|          local.get 4
  #|          local.get 22
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.const 0
  #|          i32.store offset=1288
  #|          local.get 22
  #|          i32.const 1
  #|          i32.add
  #|          local.set 22
  #|          local.get 22
  #|          i32.const 19
  #|          i32.lt_u
  #|          br_if 0
  #|        end
  #|        i32.const 0
  #|        local.set 22
  #|        loop
  #|          loop
  #|            local.get 9
  #|            i32.const 3
  #|            i32.lt_u
  #|            if
  #|              i32.const -1
  #|              local.get 6
  #|              local.get 1
  #|              i32.ge_u
  #|              br_if 6
  #|              drop
  #|              local.get 8
  #|              local.get 0
  #|              local.get 6
  #|              i32.add
  #|              i32.load8_u
  #|              local.get 9
  #|              i32.shl
  #|              i32.add
  #|              local.set 8
  #|              local.get 6
  #|              i32.const 1
  #|              i32.add
  #|              local.set 6
  #|              local.get 9
  #|              i32.const 8
  #|              i32.add
  #|              local.set 9
  #|              br 1
  #|            end
  #|          end
  #|          local.get 4
  #|          local.get 22
  #|          i32.const 16
  #|          i32.add
  #|          i32.const 0
  #|          local.get 22
  #|          i32.const 1
  #|          i32.shr_u
  #|          i32.const 6
  #|          i32.add
  #|          i32.const 9
  #|          local.get 22
  #|          i32.const 1
  #|          i32.shr_u
  #|          i32.sub
  #|          local.get 22
  #|          i32.const 1
  #|          i32.and
  #|          i32.eqz
  #|          select
  #|          local.get 22
  #|          i32.const 3
  #|          i32.eq
  #|          select
  #|          local.get 22
  #|          i32.const 3
  #|          i32.lt_u
  #|          select
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          local.get 8
  #|          i32.const 1
  #|          i32.const 3
  #|          i32.shl
  #|          i32.const 1
  #|          i32.sub
  #|          i32.and
  #|          i32.store offset=1288
  #|          local.get 8
  #|          i32.const 3
  #|          i32.shr_u
  #|          local.set 8
  #|          local.get 9
  #|          i32.const 3
  #|          i32.sub
  #|          local.set 9
  #|          local.get 22
  #|          i32.const 1
  #|          i32.add
  #|          local.set 22
  #|          local.get 22
  #|          local.get 21
  #|          i32.lt_u
  #|          br_if 0
  #|        end
  #|        ;; Code-length alphabet. Count all widths, including unused symbols.
  #|        i32.const 0
  #|        local.set 22
  #|        loop
  #|          local.get 4
  #|          local.get 22
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.const 0
  #|          i32.store offset=1368
  #|          local.get 22
  #|          i32.const 1
  #|          i32.add
  #|          local.set 22
  #|          local.get 22
  #|          i32.const 8
  #|          i32.lt_u
  #|          br_if 0
  #|        end
  #|        i32.const 0
  #|        local.set 22
  #|        loop
  #|          local.get 4
  #|          local.get 22
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=1288
  #|          local.set 23
  #|          local.get 4
  #|          local.get 23
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          local.get 4
  #|          local.get 23
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=1368
  #|          i32.const 1
  #|          i32.add
  #|          i32.store offset=1368
  #|          local.get 22
  #|          i32.const 1
  #|          i32.add
  #|          local.set 22
  #|          local.get 22
  #|          i32.const 19
  #|          i32.lt_u
  #|          br_if 0
  #|        end
  #|        ;; Compute the first code and starting rank of each nonzero width.
  #|        i32.const 1
  #|        local.set 23
  #|        i32.const 0
  #|        local.set 24
  #|        i32.const 0
  #|        local.set 25
  #|        loop
  #|          local.get 4
  #|          local.get 23
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          local.get 24
  #|          i32.store offset=1432
  #|          local.get 4
  #|          local.get 23
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          local.get 25
  #|          i32.store offset=1496
  #|          local.get 4
  #|          local.get 23
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=1368
  #|          local.set 26
  #|          local.get 24
  #|          local.get 26
  #|          i32.add
  #|          i32.const 1
  #|          i32.shl
  #|          local.set 24
  #|          local.get 25
  #|          local.get 26
  #|          i32.add
  #|          local.set 25
  #|          local.get 23
  #|          i32.const 1
  #|          i32.add
  #|          local.set 23
  #|          local.get 23
  #|          i32.const 7
  #|          i32.le_u
  #|          br_if 0
  #|        end
  #|        ;; Twice the terminal code space fits in i32 even before validation.
  #|        i32.const -1
  #|        local.get 24
  #|        i32.const 256
  #|        i32.ne
  #|        br_if 3
  #|        drop
  #|        ;; Scatter in symbol order using a fresh per-width cursor.
  #|        i32.const 0
  #|        local.set 22
  #|        loop
  #|          local.get 4
  #|          local.get 22
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.const 0
  #|          i32.store offset=3368
  #|          local.get 22
  #|          i32.const 1
  #|          i32.add
  #|          local.set 22
  #|          local.get 22
  #|          i32.const 8
  #|          i32.lt_u
  #|          br_if 0
  #|        end
  #|        i32.const 0
  #|        local.set 22
  #|        loop
  #|          local.get 4
  #|          local.get 22
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=1288
  #|          local.set 23
  #|          local.get 23
  #|          if
  #|            local.get 4
  #|            local.get 23
  #|            i32.const 2
  #|            i32.shl
  #|            i32.add
  #|            i32.load offset=3368
  #|            local.set 27
  #|            local.get 4
  #|            local.get 4
  #|            local.get 23
  #|            i32.const 2
  #|            i32.shl
  #|            i32.add
  #|            i32.load offset=1496
  #|            local.get 27
  #|            i32.add
  #|            i32.const 2
  #|            i32.shl
  #|            i32.add
  #|            local.get 22
  #|            i32.store offset=1560
  #|            local.get 4
  #|            local.get 23
  #|            i32.const 2
  #|            i32.shl
  #|            i32.add
  #|            local.get 27
  #|            i32.const 1
  #|            i32.add
  #|            i32.store offset=3368
  #|          end
  #|          local.get 22
  #|          i32.const 1
  #|          i32.add
  #|          local.set 22
  #|          local.get 22
  #|          i32.const 19
  #|          i32.lt_u
  #|          br_if 0
  #|        end
  #|        ;; Expand both alphabets in one pass. 22 is the next index, 28 the previous width.
  #|        i32.const 0
  #|        local.set 22
  #|        i32.const 0
  #|        local.set 28
  #|        loop
  #|          i32.const 0
  #|          local.set 13
  #|          i32.const 0
  #|          local.set 14
  #|          loop
  #|            i32.const -1
  #|            local.get 14
  #|            i32.const 7
  #|            i32.ge_u
  #|            br_if 5
  #|            drop
  #|            local.get 9
  #|            i32.eqz
  #|            if
  #|              i32.const -1
  #|              local.get 6
  #|              local.get 1
  #|              i32.ge_u
  #|              br_if 6
  #|              drop
  #|              local.get 0
  #|              local.get 6
  #|              i32.add
  #|              i32.load8_u
  #|              local.set 8
  #|              local.get 6
  #|              i32.const 1
  #|              i32.add
  #|              local.set 6
  #|              i32.const 8
  #|              local.set 9
  #|            end
  #|            local.get 13
  #|            i32.const 2
  #|            i32.mul
  #|            local.get 8
  #|            i32.const 1
  #|            i32.and
  #|            i32.add
  #|            local.set 13
  #|            local.get 8
  #|            i32.const 1
  #|            i32.shr_u
  #|            local.set 8
  #|            local.get 9
  #|            i32.const 1
  #|            i32.sub
  #|            local.set 9
  #|            local.get 14
  #|            i32.const 1
  #|            i32.add
  #|            local.set 14
  #|            local.get 4
  #|            local.get 14
  #|            i32.const 2
  #|            i32.shl
  #|            i32.add
  #|            i32.load offset=1432
  #|            local.set 24
  #|            local.get 13
  #|            local.get 24
  #|            local.get 4
  #|            local.get 14
  #|            i32.const 2
  #|            i32.shl
  #|            i32.add
  #|            i32.load offset=1368
  #|            i32.add
  #|            i32.ge_u
  #|            br_if 0
  #|          end
  #|          local.get 4
  #|          local.get 4
  #|          local.get 14
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=1496
  #|          local.get 13
  #|          local.get 24
  #|          i32.sub
  #|          i32.add
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=1560
  #|          local.set 13
  #|          i32.const -1
  #|          local.get 13
  #|          i32.const 16
  #|          i32.eq
  #|          local.get 22
  #|          i32.eqz
  #|          i32.and
  #|          br_if 4
  #|          drop
  #|          local.get 13
  #|          local.get 28
  #|          i32.const 0
  #|          local.get 13
  #|          i32.const 16
  #|          i32.eq
  #|          select
  #|          local.get 13
  #|          i32.const 16
  #|          i32.lt_u
  #|          select
  #|          local.set 28
  #|          i32.const 0
  #|          i32.const 2
  #|          i32.const 3
  #|          i32.const 7
  #|          local.get 13
  #|          i32.const 17
  #|          i32.eq
  #|          select
  #|          local.get 13
  #|          i32.const 16
  #|          i32.eq
  #|          select
  #|          local.get 13
  #|          i32.const 16
  #|          i32.lt_u
  #|          select
  #|          local.set 16
  #|          i32.const 1
  #|          i32.const 11
  #|          i32.const 3
  #|          local.get 13
  #|          i32.const 18
  #|          i32.eq
  #|          select
  #|          local.get 13
  #|          i32.const 16
  #|          i32.lt_u
  #|          select
  #|          local.set 15
  #|          loop
  #|            local.get 9
  #|            local.get 16
  #|            i32.lt_u
  #|            if
  #|              i32.const -1
  #|              local.get 6
  #|              local.get 1
  #|              i32.ge_u
  #|              br_if 6
  #|              drop
  #|              local.get 8
  #|              local.get 0
  #|              local.get 6
  #|              i32.add
  #|              i32.load8_u
  #|              local.get 9
  #|              i32.shl
  #|              i32.add
  #|              local.set 8
  #|              local.get 6
  #|              i32.const 1
  #|              i32.add
  #|              local.set 6
  #|              local.get 9
  #|              i32.const 8
  #|              i32.add
  #|              local.set 9
  #|              br 1
  #|            end
  #|          end
  #|          local.get 15
  #|          local.get 8
  #|          i32.const 1
  #|          local.get 16
  #|          i32.shl
  #|          i32.const 1
  #|          i32.sub
  #|          i32.and
  #|          i32.add
  #|          local.set 26
  #|          local.get 8
  #|          local.get 16
  #|          i32.shr_u
  #|          local.set 8
  #|          local.get 9
  #|          local.get 16
  #|          i32.sub
  #|          local.set 9
  #|          i32.const -1
  #|          local.get 22
  #|          local.get 26
  #|          i32.add
  #|          local.get 19
  #|          local.get 20
  #|          i32.add
  #|          i32.gt_u
  #|          br_if 4
  #|          drop
  #|          loop
  #|            local.get 4
  #|            local.get 22
  #|            i32.const 2
  #|            i32.shl
  #|            i32.add
  #|            local.get 28
  #|            i32.store offset=8
  #|            local.get 22
  #|            i32.const 1
  #|            i32.add
  #|            local.set 22
  #|            local.get 26
  #|            i32.const 1
  #|            i32.sub
  #|            local.set 26
  #|            local.get 26
  #|            br_if 0
  #|          end
  #|          local.get 22
  #|          local.get 19
  #|          local.get 20
  #|          i32.add
  #|          i32.lt_u
  #|          br_if 0
  #|        end
  #|        i32.const -1
  #|        local.get 4
  #|        i32.const 256
  #|        i32.const 2
  #|        i32.shl
  #|        i32.add
  #|        i32.load offset=8
  #|        i32.eqz
  #|        br_if 3
  #|        drop
  #|        ;; Literal/length alphabet. Count all widths, including unused symbols.
  #|        i32.const 0
  #|        local.set 22
  #|        loop
  #|          local.get 4
  #|          local.get 22
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.const 0
  #|          i32.store offset=1656
  #|          local.get 22
  #|          i32.const 1
  #|          i32.add
  #|          local.set 22
  #|          local.get 22
  #|          i32.const 16
  #|          i32.lt_u
  #|          br_if 0
  #|        end
  #|        i32.const 0
  #|        local.set 22
  #|        loop
  #|          local.get 4
  #|          local.get 22
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=8
  #|          local.set 23
  #|          local.get 4
  #|          local.get 23
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          local.get 4
  #|          local.get 23
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=1656
  #|          i32.const 1
  #|          i32.add
  #|          i32.store offset=1656
  #|          local.get 22
  #|          i32.const 1
  #|          i32.add
  #|          local.set 22
  #|          local.get 22
  #|          local.get 19
  #|          i32.lt_u
  #|          br_if 0
  #|        end
  #|        ;; Compute the first code and starting rank of each nonzero width.
  #|        i32.const 1
  #|        local.set 23
  #|        i32.const 0
  #|        local.set 24
  #|        i32.const 0
  #|        local.set 25
  #|        loop
  #|          local.get 4
  #|          local.get 23
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          local.get 24
  #|          i32.store offset=1720
  #|          local.get 4
  #|          local.get 23
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          local.get 25
  #|          i32.store offset=1784
  #|          local.get 4
  #|          local.get 23
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=1656
  #|          local.set 26
  #|          local.get 24
  #|          local.get 26
  #|          i32.add
  #|          i32.const 1
  #|          i32.shl
  #|          local.set 24
  #|          local.get 25
  #|          local.get 26
  #|          i32.add
  #|          local.set 25
  #|          local.get 23
  #|          i32.const 1
  #|          i32.add
  #|          local.set 23
  #|          local.get 23
  #|          i32.const 15
  #|          i32.le_u
  #|          br_if 0
  #|        end
  #|        ;; Twice the terminal code space fits in i32 even before validation.
  #|        i32.const -1
  #|        local.get 24
  #|        i32.const 65536
  #|        i32.ne
  #|        local.get 25
  #|        i32.const 1
  #|        i32.eq
  #|        local.get 4
  #|        i32.const 1
  #|        i32.const 2
  #|        i32.shl
  #|        i32.add
  #|        i32.load offset=1656
  #|        i32.const 1
  #|        i32.eq
  #|        i32.and
  #|        i32.eqz
  #|        i32.and
  #|        br_if 3
  #|        drop
  #|        ;; Scatter in symbol order using a fresh per-width cursor.
  #|        i32.const 0
  #|        local.set 22
  #|        loop
  #|          local.get 4
  #|          local.get 22
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.const 0
  #|          i32.store offset=3368
  #|          local.get 22
  #|          i32.const 1
  #|          i32.add
  #|          local.set 22
  #|          local.get 22
  #|          i32.const 16
  #|          i32.lt_u
  #|          br_if 0
  #|        end
  #|        i32.const 0
  #|        local.set 22
  #|        loop
  #|          local.get 4
  #|          local.get 22
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=8
  #|          local.set 23
  #|          local.get 23
  #|          if
  #|            local.get 4
  #|            local.get 23
  #|            i32.const 2
  #|            i32.shl
  #|            i32.add
  #|            i32.load offset=3368
  #|            local.set 27
  #|            local.get 4
  #|            local.get 4
  #|            local.get 23
  #|            i32.const 2
  #|            i32.shl
  #|            i32.add
  #|            i32.load offset=1784
  #|            local.get 27
  #|            i32.add
  #|            i32.const 2
  #|            i32.shl
  #|            i32.add
  #|            local.get 22
  #|            i32.store offset=1848
  #|            local.get 4
  #|            local.get 23
  #|            i32.const 2
  #|            i32.shl
  #|            i32.add
  #|            local.get 27
  #|            i32.const 1
  #|            i32.add
  #|            i32.store offset=3368
  #|          end
  #|          local.get 22
  #|          i32.const 1
  #|          i32.add
  #|          local.set 22
  #|          local.get 22
  #|          local.get 19
  #|          i32.lt_u
  #|          br_if 0
  #|        end
  #|        ;; Distance alphabet. Count all widths, including unused symbols.
  #|        i32.const 0
  #|        local.set 22
  #|        loop
  #|          local.get 4
  #|          local.get 22
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.const 0
  #|          i32.store offset=3016
  #|          local.get 22
  #|          i32.const 1
  #|          i32.add
  #|          local.set 22
  #|          local.get 22
  #|          i32.const 16
  #|          i32.lt_u
  #|          br_if 0
  #|        end
  #|        i32.const 0
  #|        local.set 22
  #|        loop
  #|          local.get 4
  #|          local.get 19
  #|          local.get 22
  #|          i32.add
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=8
  #|          local.set 23
  #|          local.get 4
  #|          local.get 23
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          local.get 4
  #|          local.get 23
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=3016
  #|          i32.const 1
  #|          i32.add
  #|          i32.store offset=3016
  #|          local.get 22
  #|          i32.const 1
  #|          i32.add
  #|          local.set 22
  #|          local.get 22
  #|          local.get 20
  #|          i32.lt_u
  #|          br_if 0
  #|        end
  #|        ;; Compute the first code and starting rank of each nonzero width.
  #|        i32.const 1
  #|        local.set 23
  #|        i32.const 0
  #|        local.set 24
  #|        i32.const 0
  #|        local.set 25
  #|        loop
  #|          local.get 4
  #|          local.get 23
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          local.get 24
  #|          i32.store offset=3080
  #|          local.get 4
  #|          local.get 23
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          local.get 25
  #|          i32.store offset=3144
  #|          local.get 4
  #|          local.get 23
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=3016
  #|          local.set 26
  #|          local.get 24
  #|          local.get 26
  #|          i32.add
  #|          i32.const 1
  #|          i32.shl
  #|          local.set 24
  #|          local.get 25
  #|          local.get 26
  #|          i32.add
  #|          local.set 25
  #|          local.get 23
  #|          i32.const 1
  #|          i32.add
  #|          local.set 23
  #|          local.get 23
  #|          i32.const 15
  #|          i32.le_u
  #|          br_if 0
  #|        end
  #|        ;; Twice the terminal code space fits in i32 even before validation.
  #|        i32.const -1
  #|        local.get 24
  #|        i32.const 65536
  #|        i32.ne
  #|        local.get 25
  #|        i32.const 1
  #|        i32.eq
  #|        local.get 4
  #|        i32.const 1
  #|        i32.const 2
  #|        i32.shl
  #|        i32.add
  #|        i32.load offset=3016
  #|        i32.const 1
  #|        i32.eq
  #|        i32.and
  #|        i32.eqz
  #|        i32.and
  #|        local.get 25
  #|        i32.const 0
  #|        i32.ne
  #|        i32.and
  #|        br_if 3
  #|        drop
  #|        ;; Scatter in symbol order using a fresh per-width cursor.
  #|        i32.const 0
  #|        local.set 22
  #|        loop
  #|          local.get 4
  #|          local.get 22
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.const 0
  #|          i32.store offset=3368
  #|          local.get 22
  #|          i32.const 1
  #|          i32.add
  #|          local.set 22
  #|          local.get 22
  #|          i32.const 16
  #|          i32.lt_u
  #|          br_if 0
  #|        end
  #|        i32.const 0
  #|        local.set 22
  #|        loop
  #|          local.get 4
  #|          local.get 19
  #|          local.get 22
  #|          i32.add
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=8
  #|          local.set 23
  #|          local.get 23
  #|          if
  #|            local.get 4
  #|            local.get 23
  #|            i32.const 2
  #|            i32.shl
  #|            i32.add
  #|            i32.load offset=3368
  #|            local.set 27
  #|            local.get 4
  #|            local.get 4
  #|            local.get 23
  #|            i32.const 2
  #|            i32.shl
  #|            i32.add
  #|            i32.load offset=3144
  #|            local.get 27
  #|            i32.add
  #|            i32.const 2
  #|            i32.shl
  #|            i32.add
  #|            local.get 22
  #|            i32.store offset=3208
  #|            local.get 4
  #|            local.get 23
  #|            i32.const 2
  #|            i32.shl
  #|            i32.add
  #|            local.get 27
  #|            i32.const 1
  #|            i32.add
  #|            i32.store offset=3368
  #|          end
  #|          local.get 22
  #|          i32.const 1
  #|          i32.add
  #|          local.set 22
  #|          local.get 22
  #|          local.get 20
  #|          i32.lt_u
  #|          br_if 0
  #|        end
  #|        ;; Walk each 8-bit prefix in transmission order. Stop at the
  #|        ;; first assigned depth, or write zero for canonical fallback.
  #|        i32.const 0
  #|        local.set 22
  #|        loop
  #|          i32.const 0
  #|          local.set 13
  #|          i32.const 0
  #|          local.set 14
  #|          loop
  #|            local.get 13
  #|            i32.const 1
  #|            i32.shl
  #|            local.get 22
  #|            local.get 14
  #|            i32.shr_u
  #|            i32.const 1
  #|            i32.and
  #|            i32.add
  #|            local.set 13
  #|            local.get 14
  #|            i32.const 1
  #|            i32.add
  #|            local.set 14
  #|            local.get 4
  #|            local.get 14
  #|            i32.const 2
  #|            i32.shl
  #|            i32.add
  #|            i32.load offset=1720
  #|            local.set 24
  #|            local.get 13
  #|            local.get 24
  #|            local.get 4
  #|            local.get 14
  #|            i32.const 2
  #|            i32.shl
  #|            i32.add
  #|            i32.load offset=1656
  #|            i32.add
  #|            i32.lt_u
  #|            if
  #|              local.get 4
  #|              local.get 22
  #|              i32.const 2
  #|              i32.shl
  #|              i32.add
  #|              local.get 4
  #|              local.get 4
  #|              local.get 14
  #|              i32.const 2
  #|              i32.shl
  #|              i32.add
  #|              i32.load offset=1784
  #|              local.get 13
  #|              local.get 24
  #|              i32.sub
  #|              i32.add
  #|              i32.const 2
  #|              i32.shl
  #|              i32.add
  #|              i32.load offset=1848
  #|              i32.const 4
  #|              i32.shl
  #|              local.get 14
  #|              i32.add
  #|              i32.store offset=8
  #|            else
  #|              local.get 14
  #|              i32.const 8
  #|              i32.lt_u
  #|              br_if 1
  #|              local.get 4
  #|              local.get 22
  #|              i32.const 2
  #|              i32.shl
  #|              i32.add
  #|              i32.const 0
  #|              i32.store offset=8
  #|            end
  #|          end
  #|          local.get 22
  #|          i32.const 1
  #|          i32.add
  #|          local.set 22
  #|          local.get 22
  #|          i32.const 256
  #|          i32.lt_u
  #|          br_if 0
  #|        end
  #|        ;; Walk each 6-bit prefix in transmission order. Stop at the
  #|        ;; first assigned depth, or write zero for canonical fallback.
  #|        i32.const 0
  #|        local.set 22
  #|        loop
  #|          i32.const 0
  #|          local.set 13
  #|          i32.const 0
  #|          local.set 14
  #|          loop
  #|            local.get 13
  #|            i32.const 1
  #|            i32.shl
  #|            local.get 22
  #|            local.get 14
  #|            i32.shr_u
  #|            i32.const 1
  #|            i32.and
  #|            i32.add
  #|            local.set 13
  #|            local.get 14
  #|            i32.const 1
  #|            i32.add
  #|            local.set 14
  #|            local.get 4
  #|            local.get 14
  #|            i32.const 2
  #|            i32.shl
  #|            i32.add
  #|            i32.load offset=3080
  #|            local.set 24
  #|            local.get 13
  #|            local.get 24
  #|            local.get 4
  #|            local.get 14
  #|            i32.const 2
  #|            i32.shl
  #|            i32.add
  #|            i32.load offset=3016
  #|            i32.add
  #|            i32.lt_u
  #|            if
  #|              local.get 4
  #|              local.get 22
  #|              i32.const 2
  #|              i32.shl
  #|              i32.add
  #|              local.get 4
  #|              local.get 4
  #|              local.get 14
  #|              i32.const 2
  #|              i32.shl
  #|              i32.add
  #|              i32.load offset=3144
  #|              local.get 13
  #|              local.get 24
  #|              i32.sub
  #|              i32.add
  #|              i32.const 2
  #|              i32.shl
  #|              i32.add
  #|              i32.load offset=3208
  #|              i32.const 4
  #|              i32.shl
  #|              local.get 14
  #|              i32.add
  #|              i32.store offset=1032
  #|            else
  #|              local.get 14
  #|              i32.const 6
  #|              i32.lt_u
  #|              br_if 1
  #|              local.get 4
  #|              local.get 22
  #|              i32.const 2
  #|              i32.shl
  #|              i32.add
  #|              i32.const 0
  #|              i32.store offset=1032
  #|            end
  #|          end
  #|          local.get 22
  #|          i32.const 1
  #|          i32.add
  #|          local.set 22
  #|          local.get 22
  #|          i32.const 64
  #|          i32.lt_u
  #|          br_if 0
  #|        end
  #|      end
  #|      block
  #|        block
  #|          local.get 12
  #|          i32.const 2
  #|          i32.eq
  #|          br_if 0
  #|          ;; Fixed literal/length. Append one bit at a time in code order.
  #|          i32.const 0
  #|          local.set 13
  #|          i32.const 0
  #|          local.set 14
  #|          loop
  #|            local.get 9
  #|            i32.const 24
  #|            i32.lt_u
  #|            local.get 6
  #|            local.get 1
  #|            i32.lt_u
  #|            i32.and
  #|            if
  #|              local.get 8
  #|              local.get 0
  #|              local.get 6
  #|              i32.add
  #|              i32.load8_u
  #|              local.get 9
  #|              i32.shl
  #|              i32.add
  #|              local.set 8
  #|              local.get 6
  #|              i32.const 1
  #|              i32.add
  #|              local.set 6
  #|              local.get 9
  #|              i32.const 8
  #|              i32.add
  #|              local.set 9
  #|              br 1
  #|            end
  #|          end
  #|          ;; No fixed code can end in the first 6 bits.
  #|          local.get 9
  #|          i32.const 6
  #|          i32.ge_u
  #|          if
  #|            local.get 13
  #|            i32.const 1
  #|            i32.shl
  #|            local.get 8
  #|            i32.const 1
  #|            i32.and
  #|            i32.add
  #|            local.set 13
  #|            local.get 8
  #|            i32.const 1
  #|            i32.shr_u
  #|            local.set 8
  #|            local.get 13
  #|            i32.const 1
  #|            i32.shl
  #|            local.get 8
  #|            i32.const 1
  #|            i32.and
  #|            i32.add
  #|            local.set 13
  #|            local.get 8
  #|            i32.const 1
  #|            i32.shr_u
  #|            local.set 8
  #|            local.get 13
  #|            i32.const 1
  #|            i32.shl
  #|            local.get 8
  #|            i32.const 1
  #|            i32.and
  #|            i32.add
  #|            local.set 13
  #|            local.get 8
  #|            i32.const 1
  #|            i32.shr_u
  #|            local.set 8
  #|            local.get 13
  #|            i32.const 1
  #|            i32.shl
  #|            local.get 8
  #|            i32.const 1
  #|            i32.and
  #|            i32.add
  #|            local.set 13
  #|            local.get 8
  #|            i32.const 1
  #|            i32.shr_u
  #|            local.set 8
  #|            local.get 13
  #|            i32.const 1
  #|            i32.shl
  #|            local.get 8
  #|            i32.const 1
  #|            i32.and
  #|            i32.add
  #|            local.set 13
  #|            local.get 8
  #|            i32.const 1
  #|            i32.shr_u
  #|            local.set 8
  #|            local.get 13
  #|            i32.const 1
  #|            i32.shl
  #|            local.get 8
  #|            i32.const 1
  #|            i32.and
  #|            i32.add
  #|            local.set 13
  #|            local.get 8
  #|            i32.const 1
  #|            i32.shr_u
  #|            local.set 8
  #|            local.get 9
  #|            i32.const 6
  #|            i32.sub
  #|            local.set 9
  #|            i32.const 6
  #|            local.set 14
  #|          end
  #|          loop
  #|            local.get 9
  #|            i32.eqz
  #|            if
  #|              i32.const -1
  #|              local.get 6
  #|              local.get 1
  #|              i32.ge_u
  #|              br_if 6
  #|              drop
  #|              local.get 0
  #|              local.get 6
  #|              i32.add
  #|              i32.load8_u
  #|              local.set 8
  #|              local.get 6
  #|              i32.const 1
  #|              i32.add
  #|              local.set 6
  #|              i32.const 8
  #|              local.set 9
  #|            end
  #|            local.get 13
  #|            i32.const 2
  #|            i32.mul
  #|            local.get 8
  #|            i32.const 1
  #|            i32.and
  #|            i32.add
  #|            local.set 13
  #|            local.get 8
  #|            i32.const 1
  #|            i32.shr_u
  #|            local.set 8
  #|            local.get 9
  #|            i32.const 1
  #|            i32.sub
  #|            local.set 9
  #|            local.get 14
  #|            i32.const 1
  #|            i32.add
  #|            local.set 14
  #|            ;; Canonical first + count at depths below 7, 7, 8, 9 is 0, 24, 200, 512.
  #|            local.get 13
  #|            i32.const 0
  #|            i32.const 24
  #|            i32.const 200
  #|            i32.const 512
  #|            local.get 14
  #|            i32.const 8
  #|            i32.eq
  #|            select
  #|            local.get 14
  #|            i32.const 7
  #|            i32.eq
  #|            select
  #|            local.get 14
  #|            i32.const 7
  #|            i32.lt_u
  #|            select
  #|            i32.ge_u
  #|            br_if 0
  #|          end
  #|          ;; Invert the rank within the 7-, 8- or 9-bit canonical run.
  #|          local.get 13
  #|          i32.const 256
  #|          i32.add
  #|          local.get 13
  #|          i32.const 48
  #|          i32.sub
  #|          local.get 13
  #|          i32.const 88
  #|          i32.add
  #|          local.get 13
  #|          i32.const 256
  #|          i32.sub
  #|          local.get 14
  #|          i32.const 8
  #|          i32.eq
  #|          select
  #|          local.get 13
  #|          i32.const 192
  #|          i32.lt_u
  #|          select
  #|          local.get 14
  #|          i32.const 7
  #|          i32.eq
  #|          select
  #|          local.set 13
  #|          i32.const -1
  #|          local.get 13
  #|          i32.const 285
  #|          i32.gt_u
  #|          br_if 4
  #|          drop
  #|          br 1
  #|        end
  #|        ;; Refill without demanding another byte. A short prefix at EOF
  #|        ;; still goes through the bit-by-bit decoder with its cursor intact.
  #|        loop
  #|          local.get 9
  #|          i32.const 24
  #|          i32.lt_u
  #|          local.get 6
  #|          local.get 1
  #|          i32.lt_u
  #|          i32.and
  #|          if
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
  #|        local.get 9
  #|        i32.const 8
  #|        i32.ge_u
  #|        if
  #|          local.get 4
  #|          local.get 8
  #|          i32.const 255
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=8
  #|          local.tee 13
  #|          if
  #|            local.get 13
  #|            i32.const 15
  #|            i32.and
  #|            local.set 14
  #|            local.get 8
  #|            local.get 14
  #|            i32.shr_u
  #|            local.set 8
  #|            local.get 9
  #|            local.get 14
  #|            i32.sub
  #|            local.set 9
  #|            local.get 13
  #|            i32.const 4
  #|            i32.shr_u
  #|            local.set 13
  #|            br 2
  #|          end
  #|        end
  #|        ;; Dynamic canonical lookup. Misses at depth 15 are invalid.
  #|        i32.const 0
  #|        local.set 13
  #|        i32.const 0
  #|        local.set 14
  #|        loop
  #|          i32.const -1
  #|          local.get 14
  #|          i32.const 15
  #|          i32.ge_u
  #|          br_if 4
  #|          drop
  #|          local.get 9
  #|          i32.eqz
  #|          if
  #|            i32.const -1
  #|            local.get 6
  #|            local.get 1
  #|            i32.ge_u
  #|            br_if 5
  #|            drop
  #|            local.get 0
  #|            local.get 6
  #|            i32.add
  #|            i32.load8_u
  #|            local.set 8
  #|            local.get 6
  #|            i32.const 1
  #|            i32.add
  #|            local.set 6
  #|            i32.const 8
  #|            local.set 9
  #|          end
  #|          local.get 13
  #|          i32.const 2
  #|          i32.mul
  #|          local.get 8
  #|          i32.const 1
  #|          i32.and
  #|          i32.add
  #|          local.set 13
  #|          local.get 8
  #|          i32.const 1
  #|          i32.shr_u
  #|          local.set 8
  #|          local.get 9
  #|          i32.const 1
  #|          i32.sub
  #|          local.set 9
  #|          local.get 14
  #|          i32.const 1
  #|          i32.add
  #|          local.set 14
  #|          local.get 4
  #|          local.get 14
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=1720
  #|          local.set 24
  #|          local.get 13
  #|          local.get 24
  #|          local.get 4
  #|          local.get 14
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=1656
  #|          i32.add
  #|          i32.ge_u
  #|          br_if 0
  #|        end
  #|        local.get 4
  #|        local.get 4
  #|        local.get 14
  #|        i32.const 2
  #|        i32.shl
  #|        i32.add
  #|        i32.load offset=1784
  #|        local.get 13
  #|        local.get 24
  #|        i32.sub
  #|        i32.add
  #|        i32.const 2
  #|        i32.shl
  #|        i32.add
  #|        i32.load offset=1848
  #|        local.set 13
  #|      end
  #|      local.get 13
  #|      i32.const 256
  #|      i32.eq
  #|      if
  #|        ;; Retain only the partial byte, including for a following block.
  #|        local.get 6
  #|        local.get 9
  #|        i32.const 3
  #|        i32.shr_u
  #|        i32.sub
  #|        local.set 6
  #|        local.get 9
  #|        i32.const 7
  #|        i32.and
  #|        local.set 9
  #|        local.get 8
  #|        i32.const 1
  #|        local.get 9
  #|        i32.shl
  #|        i32.const 1
  #|        i32.sub
  #|        i32.and
  #|        local.set 8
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
  #|      block
  #|        block
  #|          local.get 12
  #|          i32.const 2
  #|          i32.eq
  #|          br_if 0
  #|          ;; Fixed distances have one canonical run of 32 five-bit codes.
  #|          i32.const 0
  #|          local.set 13
  #|          i32.const 0
  #|          local.set 14
  #|          loop
  #|            local.get 9
  #|            i32.const 24
  #|            i32.lt_u
  #|            local.get 6
  #|            local.get 1
  #|            i32.lt_u
  #|            i32.and
  #|            if
  #|              local.get 8
  #|              local.get 0
  #|              local.get 6
  #|              i32.add
  #|              i32.load8_u
  #|              local.get 9
  #|              i32.shl
  #|              i32.add
  #|              local.set 8
  #|              local.get 6
  #|              i32.const 1
  #|              i32.add
  #|              local.set 6
  #|              local.get 9
  #|              i32.const 8
  #|              i32.add
  #|              local.set 9
  #|              br 1
  #|            end
  #|          end
  #|          ;; No fixed code can end in the first 4 bits.
  #|          local.get 9
  #|          i32.const 4
  #|          i32.ge_u
  #|          if
  #|            local.get 13
  #|            i32.const 1
  #|            i32.shl
  #|            local.get 8
  #|            i32.const 1
  #|            i32.and
  #|            i32.add
  #|            local.set 13
  #|            local.get 8
  #|            i32.const 1
  #|            i32.shr_u
  #|            local.set 8
  #|            local.get 13
  #|            i32.const 1
  #|            i32.shl
  #|            local.get 8
  #|            i32.const 1
  #|            i32.and
  #|            i32.add
  #|            local.set 13
  #|            local.get 8
  #|            i32.const 1
  #|            i32.shr_u
  #|            local.set 8
  #|            local.get 13
  #|            i32.const 1
  #|            i32.shl
  #|            local.get 8
  #|            i32.const 1
  #|            i32.and
  #|            i32.add
  #|            local.set 13
  #|            local.get 8
  #|            i32.const 1
  #|            i32.shr_u
  #|            local.set 8
  #|            local.get 13
  #|            i32.const 1
  #|            i32.shl
  #|            local.get 8
  #|            i32.const 1
  #|            i32.and
  #|            i32.add
  #|            local.set 13
  #|            local.get 8
  #|            i32.const 1
  #|            i32.shr_u
  #|            local.set 8
  #|            local.get 9
  #|            i32.const 4
  #|            i32.sub
  #|            local.set 9
  #|            i32.const 4
  #|            local.set 14
  #|          end
  #|          loop
  #|            local.get 9
  #|            i32.eqz
  #|            if
  #|              i32.const -1
  #|              local.get 6
  #|              local.get 1
  #|              i32.ge_u
  #|              br_if 6
  #|              drop
  #|              local.get 0
  #|              local.get 6
  #|              i32.add
  #|              i32.load8_u
  #|              local.set 8
  #|              local.get 6
  #|              i32.const 1
  #|              i32.add
  #|              local.set 6
  #|              i32.const 8
  #|              local.set 9
  #|            end
  #|            local.get 13
  #|            i32.const 2
  #|            i32.mul
  #|            local.get 8
  #|            i32.const 1
  #|            i32.and
  #|            i32.add
  #|            local.set 13
  #|            local.get 8
  #|            i32.const 1
  #|            i32.shr_u
  #|            local.set 8
  #|            local.get 9
  #|            i32.const 1
  #|            i32.sub
  #|            local.set 9
  #|            local.get 14
  #|            i32.const 1
  #|            i32.add
  #|            local.set 14
  #|            local.get 14
  #|            i32.const 5
  #|            i32.lt_u
  #|            br_if 0
  #|          end
  #|          br 1
  #|        end
  #|        ;; Refill without demanding another byte. A short prefix at EOF
  #|        ;; still goes through the bit-by-bit decoder with its cursor intact.
  #|        loop
  #|          local.get 9
  #|          i32.const 24
  #|          i32.lt_u
  #|          local.get 6
  #|          local.get 1
  #|          i32.lt_u
  #|          i32.and
  #|          if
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
  #|        local.get 9
  #|        i32.const 6
  #|        i32.ge_u
  #|        if
  #|          local.get 4
  #|          local.get 8
  #|          i32.const 63
  #|          i32.and
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=1032
  #|          local.tee 13
  #|          if
  #|            local.get 13
  #|            i32.const 15
  #|            i32.and
  #|            local.set 14
  #|            local.get 8
  #|            local.get 14
  #|            i32.shr_u
  #|            local.set 8
  #|            local.get 9
  #|            local.get 14
  #|            i32.sub
  #|            local.set 9
  #|            local.get 13
  #|            i32.const 4
  #|            i32.shr_u
  #|            local.set 13
  #|            br 2
  #|          end
  #|        end
  #|        ;; Dynamic canonical lookup. Misses at depth 15 are invalid.
  #|        i32.const 0
  #|        local.set 13
  #|        i32.const 0
  #|        local.set 14
  #|        loop
  #|          i32.const -1
  #|          local.get 14
  #|          i32.const 15
  #|          i32.ge_u
  #|          br_if 4
  #|          drop
  #|          local.get 9
  #|          i32.eqz
  #|          if
  #|            i32.const -1
  #|            local.get 6
  #|            local.get 1
  #|            i32.ge_u
  #|            br_if 5
  #|            drop
  #|            local.get 0
  #|            local.get 6
  #|            i32.add
  #|            i32.load8_u
  #|            local.set 8
  #|            local.get 6
  #|            i32.const 1
  #|            i32.add
  #|            local.set 6
  #|            i32.const 8
  #|            local.set 9
  #|          end
  #|          local.get 13
  #|          i32.const 2
  #|          i32.mul
  #|          local.get 8
  #|          i32.const 1
  #|          i32.and
  #|          i32.add
  #|          local.set 13
  #|          local.get 8
  #|          i32.const 1
  #|          i32.shr_u
  #|          local.set 8
  #|          local.get 9
  #|          i32.const 1
  #|          i32.sub
  #|          local.set 9
  #|          local.get 14
  #|          i32.const 1
  #|          i32.add
  #|          local.set 14
  #|          local.get 4
  #|          local.get 14
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=3080
  #|          local.set 24
  #|          local.get 13
  #|          local.get 24
  #|          local.get 4
  #|          local.get 14
  #|          i32.const 2
  #|          i32.shl
  #|          i32.add
  #|          i32.load offset=3016
  #|          i32.add
  #|          i32.ge_u
  #|          br_if 0
  #|        end
  #|        local.get 4
  #|        local.get 4
  #|        local.get 14
  #|        i32.const 2
  #|        i32.shl
  #|        i32.add
  #|        i32.load offset=3144
  #|        local.get 13
  #|        local.get 24
  #|        i32.sub
  #|        i32.add
  #|        i32.const 2
  #|        i32.shl
  #|        i32.add
  #|        i32.load offset=3208
  #|        local.set 13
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
  #|      ;; Four bytes are already committed at the source.
  #|      loop
  #|        local.get 17
  #|        i32.const 4
  #|        i32.ge_u
  #|        local.get 18
  #|        i32.const 4
  #|        i32.ge_u
  #|        i32.and
  #|        if
  #|          local.get 2
  #|          local.get 7
  #|          i32.add
  #|          local.get 2
  #|          local.get 7
  #|          local.get 18
  #|          i32.sub
  #|          i32.add
  #|          i32.load
  #|          i32.store
  #|          local.get 7
  #|          i32.const 4
  #|          i32.add
  #|          local.set 7
  #|          local.get 17
  #|          i32.const 4
  #|          i32.sub
  #|          local.set 17
  #|          br 1
  #|        end
  #|      end
  #|      ;; Distance one repeats the previous byte in every lane.
  #|      loop
  #|        local.get 17
  #|        i32.const 4
  #|        i32.ge_u
  #|        local.get 18
  #|        i32.const 1
  #|        i32.eq
  #|        i32.and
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
  #|          i32.const 16843009
  #|          i32.mul
  #|          i32.store
  #|          local.get 7
  #|          i32.const 4
  #|          i32.add
  #|          local.set 7
  #|          local.get 17
  #|          i32.const 4
  #|          i32.sub
  #|          local.set 17
  #|          br 1
  #|        end
  #|      end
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
