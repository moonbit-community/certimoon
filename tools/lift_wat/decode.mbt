// Pluggable WAT assembly + validation frontend adapter (`wasm-tools` default)
// and direct MoonBit Wasm binary decoding into lossless `WasmFunc` IR.

///|
priv struct BinCursor {
  bytes : Bytes
  end : Int32
  mut pos : Int32
  loc : String
  fn_name : String
}

///|
fn[T] BinCursor::fail(self : BinCursor, msg : String) -> T raise LiftError {
  fail_lift(
    self.loc,
    "in `\{self.fn_name}` (wasm byte offset \{self.pos}): \{msg}",
  )
}

///|
fn BinCursor::read_byte(self : BinCursor) -> Byte raise LiftError {
  if self.pos >= self.end {
    self.fail("unexpected end of Wasm binary")
  }
  let b = self.bytes[self.pos]
  self.pos += 1
  b
}

///|
fn BinCursor::read_exact(
  self : BinCursor,
  len : Int32,
) -> Bytes raise LiftError {
  if len < 0 || self.pos + len > self.end {
    self.fail("unexpected end of Wasm binary reading \{len} bytes")
  }
  let out = Array(capacity=len)
  for i in 0..<len {
    out.push(self.bytes[self.pos + i])
  }
  self.pos += len
  Bytes::from_array(out)
}

///|
fn BinCursor::read_u32(self : BinCursor) -> UInt32 raise LiftError {
  let mut result = 0U
  for i in 0..<5 {
    let b = self.read_byte().to_int()
    if i == 4 && (b & 0xF0) != 0 {
      self.fail("u32 LEB128 overflow")
    }
    result = result | ((b & 0x7F).reinterpret_as_uint() << (7 * i))
    if (b & 0x80) == 0 {
      return result
    }
  }
  self.fail("unterminated u32 LEB128")
}

///|
/// Decode signed 32-bit LEB128 into its exact unsigned 32-bit two's-complement
/// bit pattern (`UInt`).
fn BinCursor::read_s32_bits(self : BinCursor) -> UInt32 raise LiftError {
  let mut result = 0U
  for i in 0..<5 {
    let b = self.read_byte().to_int()
    let shift = 7 * i
    if i == 4 {
      if (b & 0x80) != 0 {
        self.fail("unterminated s32 LEB128")
      }
      let sign_bit = (b & 0x08) != 0
      let upper = b & 0x70
      if (!sign_bit && upper != 0) || (sign_bit && upper != 0x70) {
        self.fail("s32 LEB128 overflow")
      }
      result = result | ((b & 0x0F).reinterpret_as_uint() << 28)
      return result
    }
    result = result | ((b & 0x7F).reinterpret_as_uint() << shift)
    if (b & 0x80) == 0 {
      if (b & 0x40) != 0 {
        result = result | (0xFFFF_FFFFU << (shift + 7))
      }
      return result
    }
  }
  self.fail("unterminated s32 LEB128")
}

///|
/// Decode signed 33-bit LEB128 (`blocktype`).
fn BinCursor::read_s33(self : BinCursor) -> Int64 raise LiftError {
  let mut result = 0UL
  for i in 0..<5 {
    let b = self.read_byte().to_int()
    let shift = 7 * i
    if i == 4 {
      if (b & 0x80) != 0 {
        self.fail("unterminated s33 LEB128")
      }
      let sign_bit = (b & 0x10) != 0
      let upper = b & 0x60
      if (!sign_bit && upper != 0) || (sign_bit && upper != 0x60) {
        self.fail("s33 LEB128 overflow")
      }
      result = result | ((b & 0x1F).to_uint64() << 28)
      if sign_bit {
        result = result | (0xFFFF_FFFF_FFFF_FFFFUL << 33)
      }
      return result.reinterpret_as_int64()
    }
    result = result | ((b & 0x7F).to_uint64() << shift)
    if (b & 0x80) == 0 {
      if (b & 0x40) != 0 {
        result = result | (0xFFFF_FFFF_FFFF_FFFFUL << (shift + 7))
      }
      return result.reinterpret_as_int64()
    }
  }
  self.fail("unterminated s33 LEB128")
}

///|
/// Decode signed 64-bit LEB128 into its exact unsigned 64-bit two's-complement
/// bit pattern (`UInt64`).
fn BinCursor::read_s64_bits(self : BinCursor) -> UInt64 raise LiftError {
  let mut result = 0UL
  for i in 0..<10 {
    let b = self.read_byte().to_int()
    let shift = 7 * i
    if i == 9 {
      if (b & 0x80) != 0 {
        self.fail("unterminated s64 LEB128")
      }
      let sign_bit = (b & 0x01) != 0
      let upper = b & 0x7E
      if (!sign_bit && upper != 0) || (sign_bit && upper != 0x7E) {
        self.fail("s64 LEB128 overflow")
      }
      result = result | ((b & 0x01).to_uint64() << 63)
      return result
    }
    result = result | ((b & 0x7F).to_uint64() << shift)
    if (b & 0x80) == 0 {
      if (b & 0x40) != 0 {
        result = result | (0xFFFF_FFFF_FFFF_FFFFUL << (shift + 7))
      }
      return result
    }
  }
  self.fail("unterminated s64 LEB128")
}

///|
fn BinCursor::read_f32_bits(self : BinCursor) -> UInt32 raise LiftError {
  let bs = self.read_exact(4)
  bs[0].to_int().reinterpret_as_uint() |
  (bs[1].to_int().reinterpret_as_uint() << 8) |
  (bs[2].to_int().reinterpret_as_uint() << 16) |
  (bs[3].to_int().reinterpret_as_uint() << 24)
}

///|
fn BinCursor::read_f64_bits(self : BinCursor) -> UInt64 raise LiftError {
  let bs = self.read_exact(8)
  let mut out = 0UL
  for k in 0..<8 {
    out = out | (bs[k].to_int().to_uint64() << (8 * k))
  }
  out
}

///|
fn BinCursor::read_valtype(self : BinCursor) -> ValType raise LiftError {
  let b = self.read_byte().to_int()
  match b {
    0x7F => I32
    0x7E => I64
    0x7D => F32
    0x7C => F64
    0x7B => V128
    0x70 => FuncRef
    0x6F => ExternRef
    _ => self.fail("unsupported value type byte 0x\{b.to_string(radix=16)}")
  }
}

///|
fn BinCursor::read_blocktype(self : BinCursor) -> WasmBlockType raise LiftError {
  let code = self.read_s33()
  if code == -64L {
    Empty
  } else if code == -1L {
    Result(I32)
  } else if code == -2L {
    Result(I64)
  } else if code == -3L {
    Result(F32)
  } else if code == -4L {
    Result(F64)
  } else if code == -5L {
    Result(V128)
  } else if code == -16L {
    Result(FuncRef)
  } else if code == -17L {
    Result(ExternRef)
  } else if code >= 0L && code <= 0xFFFF_FFFFL {
    TypeIndex(code.reinterpret_as_uint64().to_uint())
  } else {
    self.fail("unsupported blocktype s33 value \{code}")
  }
}

///|
fn BinCursor::check_mem0(
  self : BinCursor,
  memidx : UInt32,
) -> Unit raise LiftError {
  if memidx != 0U {
    self.fail(
      "unsupported non-zero memory index `\{memidx}` (WasmCert supports only memory index 0)",
    )
  }
}

///|
fn BinCursor::read_memarg(self : BinCursor) -> MemArg raise LiftError {
  let align_flags = self.read_u32()
  let (memidx, align_log2) = if (align_flags & 0x40U) != 0U {
    if (align_flags & 0xFFFF_FF80U) != 0U {
      self.fail("invalid multi-memory alignment flags \{align_flags}")
    }
    let idx = self.read_u32()
    (idx, align_flags & 0x3FU)
  } else {
    (0U, align_flags)
  }
  let offset = self.read_u32()
  self.check_mem0(memidx)
  { memidx, align_log2, offset, }
}

///|
priv enum BlockEnd {
  HitEnd
  HitElse
}

///|
fn BinCursor::read_instr_seq(
  self : BinCursor,
  allow_else : Bool,
) -> (Array[WasmInstr], BlockEnd) raise LiftError {
  let out : Array[WasmInstr] = []
  for ;; {
    let op = self.read_byte().to_int()
    if op == 0x0B {
      return (out, HitEnd)
    }
    if op == 0x05 {
      if allow_else {
        return (out, HitElse)
      }
      self.fail("unexpected `else` opcode outside `if` block")
    }
    out.push(self.read_instr(op))
  }
}

///|
fn BinCursor::read_instr(
  self : BinCursor,
  op : Int32,
) -> WasmInstr raise LiftError {
  match op {
    0x00 => Unreachable
    0x01 => Nop
    0x02 => {
      let bt = self.read_blocktype()
      let (body, _) = self.read_instr_seq(false)
      Block(bt, body)
    }
    0x03 => {
      let bt = self.read_blocktype()
      let (body, _) = self.read_instr_seq(false)
      Loop(bt, body)
    }
    0x04 => {
      let bt = self.read_blocktype()
      let (then_body, term) = self.read_instr_seq(true)
      let else_body = match term {
        HitEnd => []
        HitElse => {
          let (eb, _) = self.read_instr_seq(false)
          eb
        }
      }
      If(bt, then_body, else_body)
    }
    0x0C => Br(self.read_u32())
    0x0D => BrIf(self.read_u32())
    0x0E => {
      let n = self.read_u32().reinterpret_as_int()
      if n < 0 || n > 65536 {
        self.fail("unreasonable br_table length \{n}")
      }
      let targets = Array(capacity=n)
      for _ in 0..<n {
        targets.push(self.read_u32())
      }
      let def_t = self.read_u32()
      BrTable(targets, def_t)
    }
    0x0F => Return
    0x10 =>
      self.fail(
        "unsupported instruction `call` in inline `extern \"wasm\"` function",
      )
    0x11 =>
      self.fail(
        "unsupported instruction `call_indirect` in inline `extern \"wasm\"` function",
      )
    0x1A => Drop
    0x1B => Select
    0x1C => {
      let count = self.read_u32()
      if count != 1U {
        self.fail("typed `select` expects 1 value type, got \{count}")
      }
      SelectTyped(self.read_valtype())
    }
    0x20 => LocalGet(self.read_u32())
    0x21 => LocalSet(self.read_u32())
    0x22 => LocalTee(self.read_u32())
    0x23 | 0x24 =>
      self.fail(
        "unsupported global instruction in inline `extern \"wasm\"` function",
      )
    0x25 | 0x26 =>
      self.fail(
        "unsupported table instruction in inline `extern \"wasm\"` function",
      )
    0x28 => I32Load(self.read_memarg())
    0x29 => I64Load(self.read_memarg())
    0x2A => F32Load(self.read_memarg())
    0x2B => F64Load(self.read_memarg())
    0x2C => I32Load8S(self.read_memarg())
    0x2D => I32Load8U(self.read_memarg())
    0x2E => I32Load16S(self.read_memarg())
    0x2F => I32Load16U(self.read_memarg())
    0x30 => I64Load8S(self.read_memarg())
    0x31 => I64Load8U(self.read_memarg())
    0x32 => I64Load16S(self.read_memarg())
    0x33 => I64Load16U(self.read_memarg())
    0x34 => I64Load32S(self.read_memarg())
    0x35 => I64Load32U(self.read_memarg())
    0x36 => I32Store(self.read_memarg())
    0x37 => I64Store(self.read_memarg())
    0x38 => F32Store(self.read_memarg())
    0x39 => F64Store(self.read_memarg())
    0x3A => I32Store8(self.read_memarg())
    0x3B => I32Store16(self.read_memarg())
    0x3C => I64Store8(self.read_memarg())
    0x3D => I64Store16(self.read_memarg())
    0x3E => I64Store32(self.read_memarg())
    0x3F => {
      let memidx = self.read_u32()
      self.check_mem0(memidx)
      MemorySize(memidx)
    }
    0x40 => {
      let memidx = self.read_u32()
      self.check_mem0(memidx)
      MemoryGrow(memidx)
    }
    0x41 => I32Const(self.read_s32_bits())
    0x42 => I64Const(self.read_s64_bits())
    0x43 => F32Const(self.read_f32_bits())
    0x44 => F64Const(self.read_f64_bits())
    0x45 => I32Eqz
    0x46 => I32Eq
    0x47 => I32Ne
    0x48 => I32LtS
    0x49 => I32LtU
    0x4A => I32GtS
    0x4B => I32GtU
    0x4C => I32LeS
    0x4D => I32LeU
    0x4E => I32GeS
    0x4F => I32GeU
    0x50 => I64Eqz
    0x51 => I64Eq
    0x52 => I64Ne
    0x53 => I64LtS
    0x54 => I64LtU
    0x55 => I64GtS
    0x56 => I64GtU
    0x57 => I64LeS
    0x58 => I64LeU
    0x59 => I64GeS
    0x5A => I64GeU
    0x5B => F32Eq
    0x5C => F32Ne
    0x5D => F32Lt
    0x5E => F32Gt
    0x5F => F32Le
    0x60 => F32Ge
    0x61 => F64Eq
    0x62 => F64Ne
    0x63 => F64Lt
    0x64 => F64Gt
    0x65 => F64Le
    0x66 => F64Ge
    0x67 => I32Clz
    0x68 => I32Ctz
    0x69 => I32Popcnt
    0x6A => I32Add
    0x6B => I32Sub
    0x6C => I32Mul
    0x6D => I32DivS
    0x6E => I32DivU
    0x6F => I32RemS
    0x70 => I32RemU
    0x71 => I32And
    0x72 => I32Or
    0x73 => I32Xor
    0x74 => I32Shl
    0x75 => I32ShrS
    0x76 => I32ShrU
    0x77 => I32Rotl
    0x78 => I32Rotr
    0x79 => I64Clz
    0x7A => I64Ctz
    0x7B => I64Popcnt
    0x7C => I64Add
    0x7D => I64Sub
    0x7E => I64Mul
    0x7F => I64DivS
    0x80 => I64DivU
    0x81 => I64RemS
    0x82 => I64RemU
    0x83 => I64And
    0x84 => I64Or
    0x85 => I64Xor
    0x86 => I64Shl
    0x87 => I64ShrS
    0x88 => I64ShrU
    0x89 => I64Rotl
    0x8A => I64Rotr
    0x8B => F32Abs
    0x8C => F32Neg
    0x8D => F32Ceil
    0x8E => F32Floor
    0x8F => F32Trunc
    0x90 => F32Nearest
    0x91 => F32Sqrt
    0x92 => F32Add
    0x93 => F32Sub
    0x94 => F32Mul
    0x95 => F32Div
    0x96 => F32Min
    0x97 => F32Max
    0x98 => F32Copysign
    0x99 => F64Abs
    0x9A => F64Neg
    0x9B => F64Ceil
    0x9C => F64Floor
    0x9D => F64Trunc
    0x9E => F64Nearest
    0x9F => F64Sqrt
    0xA0 => F64Add
    0xA1 => F64Sub
    0xA2 => F64Mul
    0xA3 => F64Div
    0xA4 => F64Min
    0xA5 => F64Max
    0xA6 => F64Copysign
    0xA7 => I32WrapI64
    0xA8 => I32TruncF32S
    0xA9 => I32TruncF32U
    0xAA => I32TruncF64S
    0xAB => I32TruncF64U
    0xAC => I64ExtendI32S
    0xAD => I64ExtendI32U
    0xAE => I64TruncF32S
    0xAF => I64TruncF32U
    0xB0 => I64TruncF64S
    0xB1 => I64TruncF64U
    0xB2 => F32ConvertI32S
    0xB3 => F32ConvertI32U
    0xB4 => F32ConvertI64S
    0xB5 => F32ConvertI64U
    0xB6 => F32DemoteF64
    0xB7 => F64ConvertI32S
    0xB8 => F64ConvertI32U
    0xB9 => F64ConvertI64S
    0xBA => F64ConvertI64U
    0xBB => F64PromoteF32
    0xBC => I32ReinterpretF32
    0xBD => I64ReinterpretF64
    0xBE => F32ReinterpretI32
    0xBF => F64ReinterpretI64
    0xC0 => I32Extend8S
    0xC1 => I32Extend16S
    0xC2 => I64Extend8S
    0xC3 => I64Extend16S
    0xC4 => I64Extend32S
    0xD0 => {
      let ht = self.read_byte().to_int()
      match ht {
        0x70 => RefNullFunc
        0x6F => RefNullExtern
        _ =>
          self.fail(
            "unsupported heap type byte 0x\{ht.to_string(radix=16)} in `ref.null`",
          )
      }
    }
    0xD1 => RefIsNull
    0xD2 =>
      self.fail(
        "unsupported instruction `ref.func` in inline `extern \"wasm\"` function",
      )
    0xFC => self.read_fc_instr()
    0xFD => self.read_fd_instr()
    _ => self.fail("unsupported WebAssembly opcode 0x\{op.to_string(radix=16)}")
  }
}

///|
fn BinCursor::read_fc_instr(self : BinCursor) -> WasmInstr raise LiftError {
  let sub = self.read_u32()
  match sub {
    0U => I32TruncSatF32S
    1U => I32TruncSatF32U
    2U => I32TruncSatF64S
    3U => I32TruncSatF64U
    4U => I64TruncSatF32S
    5U => I64TruncSatF32U
    6U => I64TruncSatF64S
    7U => I64TruncSatF64U
    8U =>
      self.fail(
        "unsupported instruction `memory.init` in inline `extern \"wasm\"` function",
      )
    9U =>
      self.fail(
        "unsupported instruction `data.drop` in inline `extern \"wasm\"` function",
      )
    10U => {
      let dst_mem = self.read_u32()
      let src_mem = self.read_u32()
      self.check_mem0(dst_mem)
      self.check_mem0(src_mem)
      MemoryCopy(dst_mem~, src_mem~)
    }
    11U => {
      let memidx = self.read_u32()
      self.check_mem0(memidx)
      MemoryFill(memidx)
    }
    12U | 13U | 14U | 15U | 16U | 17U =>
      self.fail(
        "unsupported table/element instruction (0xfc \{sub}) in inline `extern \"wasm\"` function",
      )
    _ => self.fail("unsupported 0xfc subopcode \{sub}")
  }
}

///|
fn BinCursor::read_fd_instr(self : BinCursor) -> WasmInstr raise LiftError {
  let sub = self.read_u32()
  match sub {
    0U => V128Load(self.read_memarg())
    1U => V128Load8x8S(self.read_memarg())
    2U => V128Load8x8U(self.read_memarg())
    3U => V128Load16x4S(self.read_memarg())
    4U => V128Load16x4U(self.read_memarg())
    5U => V128Load32x2S(self.read_memarg())
    6U => V128Load32x2U(self.read_memarg())
    7U => V128Load8Splat(self.read_memarg())
    8U => V128Load16Splat(self.read_memarg())
    9U => V128Load32Splat(self.read_memarg())
    10U => V128Load64Splat(self.read_memarg())
    11U => V128Store(self.read_memarg())
    12U => V128Const({ bytes: self.read_exact(16), })
    15U => I8x16Splat
    16U => I16x8Splat
    17U => I32x4Splat
    18U => I64x2Splat
    19U => F32x4Splat
    20U => F64x2Splat
    21U => I8x16ExtractLaneS(self.read_byte().to_int().reinterpret_as_uint())
    22U => I8x16ExtractLaneU(self.read_byte().to_int().reinterpret_as_uint())
    23U => I8x16ReplaceLane(self.read_byte().to_int().reinterpret_as_uint())
    24U => I16x8ExtractLaneS(self.read_byte().to_int().reinterpret_as_uint())
    25U => I16x8ExtractLaneU(self.read_byte().to_int().reinterpret_as_uint())
    26U => I16x8ReplaceLane(self.read_byte().to_int().reinterpret_as_uint())
    27U => I32x4ExtractLane(self.read_byte().to_int().reinterpret_as_uint())
    28U => I32x4ReplaceLane(self.read_byte().to_int().reinterpret_as_uint())
    29U => I64x2ExtractLane(self.read_byte().to_int().reinterpret_as_uint())
    30U => I64x2ReplaceLane(self.read_byte().to_int().reinterpret_as_uint())
    31U => F32x4ExtractLane(self.read_byte().to_int().reinterpret_as_uint())
    32U => F32x4ReplaceLane(self.read_byte().to_int().reinterpret_as_uint())
    33U => F64x2ExtractLane(self.read_byte().to_int().reinterpret_as_uint())
    34U => F64x2ReplaceLane(self.read_byte().to_int().reinterpret_as_uint())
    84U => {
      let m = self.read_memarg()
      V128Load8Lane(m, self.read_byte().to_int().reinterpret_as_uint())
    }
    85U => {
      let m = self.read_memarg()
      V128Load16Lane(m, self.read_byte().to_int().reinterpret_as_uint())
    }
    86U => {
      let m = self.read_memarg()
      V128Load32Lane(m, self.read_byte().to_int().reinterpret_as_uint())
    }
    87U => {
      let m = self.read_memarg()
      V128Load64Lane(m, self.read_byte().to_int().reinterpret_as_uint())
    }
    88U => {
      let m = self.read_memarg()
      V128Store8Lane(m, self.read_byte().to_int().reinterpret_as_uint())
    }
    89U => {
      let m = self.read_memarg()
      V128Store16Lane(m, self.read_byte().to_int().reinterpret_as_uint())
    }
    90U => {
      let m = self.read_memarg()
      V128Store32Lane(m, self.read_byte().to_int().reinterpret_as_uint())
    }
    91U => {
      let m = self.read_memarg()
      V128Store64Lane(m, self.read_byte().to_int().reinterpret_as_uint())
    }
    92U => V128Load32Zero(self.read_memarg())
    93U => V128Load64Zero(self.read_memarg())
    125U => I16x8ExtaddPairwiseI8x16U
    127U => I32x4ExtaddPairwiseI16x8U
    137U => I16x8ExtendLowI8x16U
    138U => I16x8ExtendHighI8x16U
    142U => I16x8Add
    174U => I32x4Add
    190U => I32x4ExtmulLowI16x8U
    191U => I32x4ExtmulHighI16x8U
    _ =>
      self.fail(
        "unsupported SIMD opcode 0xfd \{sub} (not covered by WasmCert `wasm/func.mbt` subset)",
      )
  }
}

///|
/// Decode a single-function Wasm binary module produced from `(module (memory 1) <wat>)`
/// into a lossless `WasmFunc`.
fn decode_wasm_func_binary(
  bytes : Bytes,
  loc : String,
  fn_name : String,
) -> WasmFunc raise LiftError {
  let cur : BinCursor = { bytes, end: bytes.length(), pos: 0, loc, fn_name, }
  let header = cur.read_exact(8)
  if header != b"\x00asm\x01\x00\x00\x00" {
    cur.fail("invalid WebAssembly binary magic or version header")
  }
  let types : Array[(Array[ValType], Array[ValType])] = []
  let func_type_indices : Array[UInt32] = []
  let mut memory_count = 0U
  let mut decoded_body : (Array[ValType], Array[WasmInstr])? = None
  while cur.pos < cur.end {
    let sec_id = cur.read_byte().to_int()
    let sec_len = cur.read_u32().reinterpret_as_int()
    if sec_len < 0 || cur.pos + sec_len > cur.end {
      cur.fail("malformed section \{sec_id} length \{sec_len}")
    }
    let sec_end = cur.pos + sec_len
    match sec_id {
      0 =>
        // Custom section (e.g. `name` section emitted for `$param` / `$local`)
        cur.pos = sec_end
      1 => {
        let count = cur.read_u32().reinterpret_as_int()
        for _ in 0..<count {
          let tag = cur.read_byte().to_int()
          if tag != 0x60 {
            cur.fail(
              "expected functype tag 0x60, got 0x\{tag.to_string(radix=16)}",
            )
          }
          let np = cur.read_u32().reinterpret_as_int()
          let ps : Array[ValType] = []
          for _ in 0..<np {
            ps.push(cur.read_valtype())
          }
          let nr = cur.read_u32().reinterpret_as_int()
          let rs : Array[ValType] = []
          for _ in 0..<nr {
            rs.push(cur.read_valtype())
          }
          types.push((ps, rs))
        }
        if cur.pos != sec_end {
          cur.fail("trailing bytes in Type section")
        }
      }
      2 =>
        cur.fail(
          "imports are not permitted in inline `extern \"wasm\"` function",
        )
      3 => {
        let count = cur.read_u32().reinterpret_as_int()
        for _ in 0..<count {
          func_type_indices.push(cur.read_u32())
        }
        if cur.pos != sec_end {
          cur.fail("trailing bytes in Function section")
        }
      }
      4 =>
        cur.fail(
          "tables are not permitted in inline `extern \"wasm\"` function",
        )
      5 => {
        memory_count = cur.read_u32()
        cur.pos = sec_end
      }
      6 =>
        cur.fail(
          "globals are not permitted in inline `extern \"wasm\"` function",
        )
      7 =>
        cur.fail(
          "inline exports are not permitted in inline `extern \"wasm\"` function",
        )
      8 =>
        cur.fail(
          "start section is not permitted in inline `extern \"wasm\"` function",
        )
      9 =>
        cur.fail(
          "element segments are not permitted in inline `extern \"wasm\"` function",
        )
      10 => {
        let count = cur.read_u32()
        if count != 1U {
          cur.fail(
            "expected exactly 1 `(func ...)` body in `extern \"wasm\"` stub, got \{count}",
          )
        }
        let body_size = cur.read_u32().reinterpret_as_int()
        if body_size < 0 || cur.pos + body_size != sec_end {
          cur.fail("malformed Code section entry length")
        }
        let body_cur : BinCursor = {
          bytes,
          end: sec_end,
          pos: cur.pos,
          loc,
          fn_name,
        }
        let local_groups = body_cur.read_u32().reinterpret_as_int()
        let locals : Array[ValType] = []
        for _ in 0..<local_groups {
          let n = body_cur.read_u32().reinterpret_as_int()
          if n < 0 || locals.length() + n > 65536 {
            body_cur.fail("too many locals in function body")
          }
          let vt = body_cur.read_valtype()
          for _ in 0..<n {
            locals.push(vt)
          }
        }
        let (instrs, _) = body_cur.read_instr_seq(false)
        if body_cur.pos != sec_end {
          body_cur.fail("trailing bytes after function `end` opcode")
        }
        cur.pos = sec_end
        decoded_body = Some((locals, instrs))
      }
      11 | 12 =>
        cur.fail(
          "data segments are not permitted in inline `extern \"wasm\"` function",
        )
      _ => cur.fail("unexpected WebAssembly section id \{sec_id}")
    }
  }
  if memory_count != 1U {
    cur.fail(
      "inline `extern \"wasm\"` stub must not declare its own `(memory ...)` (got \{memory_count} memories)",
    )
  }
  if func_type_indices.length() != 1 {
    cur.fail(
      "expected exactly 1 `(func ...)` in `extern \"wasm\"` stub, got \{func_type_indices.length()}",
    )
  }
  let tidx = func_type_indices[0].reinterpret_as_int()
  if tidx < 0 || tidx >= types.length() {
    cur.fail("function type index \{tidx} out of range")
  }
  let (params, results) = types[tidx]
  guard decoded_body is Some((locals, body)) else {
    cur.fail("missing Code section for function")
  }
  { params, results, locals, body, }
}

///|
/// Thin frontend adapter isolating WAT text parsing + WebAssembly validation
/// from MoonBit FFI checking, binary decoding (`decode_wasm_func_binary`), and
/// MoonBit `@wasm.WasmFunc` emission.
priv struct WatFrontend {
  assemble : async (String, String, String) -> WasmFunc raise LiftError
}

///|
const WASM_TOOLS_FEATURES : String = "--features=wasm1,sign-extension,saturating-float-to-int,multi-value,reference-types,bulk-memory,simd"

///|
async fn resolve_wasm_tools_bin() -> String noraise {
  for candidate in ["wasm-tools"] {
    let ok = try {
      let res = @process.run(
        candidate,
        ["--version"],
        stdout=Discard,
        stderr=Discard,
        accepted_exit_code=_ => true,
      )
      res.exit_code == 0
    } catch {
      _ => false
    }
    if ok {
      return candidate
    }
  }
  if @env.get_env_var("HOME") is Some(home) {
    for rel in ["/.local/bin/wasm-tools", "/.cargo/bin/wasm-tools"] {
      let p = home + rel
      if (@fs.exists(p) catch { _ => false }) {
        return p
      }
    }
  }
  "wasm-tools"
}

///|
/// Wrap an embedded WAT `(func ...)` in a minimal `(module (memory 1) ...)` and
/// run `wasm-tools parse` + `wasm-tools validate`, then decode the validated
/// Wasm binary directly in MoonBit.
async fn assemble_validate_and_decode_wat(
  wasm_tools_bin : String,
  wat_src : String,
  loc : String,
  fn_name : String,
) -> WasmFunc raise LiftError {
  let trimmed = wat_src.trim()
  if trimmed.is_empty() {
    fail_lift(loc, "empty WAT body on `extern \"wasm\"` function `\{fn_name}`")
  }
  let wrapped = "(module\n  (memory 1)\n" + wat_src + "\n)\n"
  let tmp_dir = @fs.tmpdir(prefix="certimoon_lift_wat_") catch {
    err => fail_lift(loc, "cannot create temporary directory: \{err}")
  }
  defer (@fs.remove(tmp_dir, recursive=true, allow_missing=true) catch {
    _ => ()
  })
  let wat_path = "\{tmp_dir}/stub.wat"
  let wasm_path = "\{tmp_dir}/stub.wasm"
  @fs.write_text(wat_path, wrapped) catch {
    err => fail_lift(loc, "cannot write temporary WAT file: \{err}")
  }
  let parse_res = @process.run(
    wasm_tools_bin,
    ["parse", wat_path, "-o", wasm_path],
    stdout=Collect,
    stderr=Collect,
    accepted_exit_code=_ => true,
  ) catch {
    err =>
      fail_lift(
        loc,
        "failed to invoke `\{wasm_tools_bin} parse` (is `wasm-tools` installed?): \{err}",
      )
  }
  if parse_res.exit_code != 0 {
    let detail = (parse_res.stderr_text() catch { _ => "non-UTF8 stderr" }).trim()
    fail_lift(loc, "`wasm-tools parse` failed for `\{fn_name}`: \{detail}")
  }
  let val_res = @process.run(
    wasm_tools_bin,
    ["validate", WASM_TOOLS_FEATURES, wasm_path],
    stdout=Collect,
    stderr=Collect,
    accepted_exit_code=_ => true,
  ) catch {
    err =>
      fail_lift(loc, "failed to invoke `\{wasm_tools_bin} validate`: \{err}")
  }
  if val_res.exit_code != 0 {
    let detail = (val_res.stderr_text() catch { _ => "non-UTF8 stderr" }).trim()
    fail_lift(loc, "`wasm-tools validate` failed for `\{fn_name}`: \{detail}")
  }
  let bin = @fs.read_binary(wasm_path) catch {
    err => fail_lift(loc, "cannot read assembled Wasm binary: \{err}")
  }
  decode_wasm_func_binary(bin, loc, fn_name)
}

///|
async fn default_wat_frontend() -> WatFrontend noraise {
  let wasm_tools_bin = resolve_wasm_tools_bin()
  {
    assemble: (wat_src, loc, fn_name) => {
      assemble_validate_and_decode_wat(wasm_tools_bin, wat_src, loc, fn_name)
    },
  }
}

///|
fn unescape_code_string(raw : String, loc : String) -> String raise LiftError {
  let cs = raw.to_array()
  let buf = StringBuilder()
  let mut i = 0
  while i < cs.length() {
    let c = cs[i]
    if c == '\\' {
      if i + 1 >= cs.length() {
        fail_lift(loc, "trailing backslash in embedded WAT string")
      }
      let next = cs[i + 1]
      match next {
        'n' => buf.write_char('\n')
        'r' => buf.write_char('\r')
        't' => buf.write_char('\t')
        '\\' => buf.write_char('\\')
        '"' => buf.write_char('"')
        '\'' => buf.write_char('\'')
        _ =>
          fail_lift(
            loc,
            "unsupported escape `\\\{next}` in embedded WAT string (use `#|` multiline strings)",
          )
      }
      i += 2
    } else {
      buf.write_char(c)
      i += 1
    }
  }
  buf.to_string()
}

///|
fn extract_embedded_wat(
  code : @syntax.EmbeddedCode,
  loc : String,
) -> String raise LiftError {
  match code {
    CodeMultilineString(lines) => lines.to_array().join("\n")
    CodeString(raw) => unescape_code_string(raw, loc)
  }
}

///|
/// Scan parsed MoonBit files, validate `#hol.wat` and ownership annotations,
/// assemble + validate WAT via the configured `WatFrontend`, and decode into
/// `LiftedWatFunc`s.
async fn lift_wat_inputs(
  inputs : Array[(String, String)],
  prefix : String,
  select_all : Bool,
  frontend? : WatFrontend,
) -> Array[LiftedWatFunc] raise LiftError {
  let active_frontend = match frontend {
    Some(fe) => fe
    None => default_wat_frontend()
  }
  let lifted : Array[LiftedWatFunc] = []
  let binding_owners : Map[String, String] = Map([])
  for pair in inputs {
    let (file, src) = pair
    let (impls, reports) = @parser.parse_string(src, name=file)
    if !reports.is_empty() {
      let limit = 5
      let lines : Array[String] = []
      for report in reports[:reports.length().min(limit)] {
        let start = report.loc.start
        let loc = fmt_loc(file, start.lnum, start.column())
        lines.push("\{loc}: MoonBit parse error: \{report.msg}")
      }
      if reports.length() > limit {
        lines.push("... and \{reports.length() - limit} more")
      }
      raise LiftError(lines.join("\n"))
    }
    for item in impls {
      match item {
        TopFuncDef(fun_decl~, decl_body~, loc~, ..) => {
          let sloc = fmt_loc(
            file,
            loc.start.lnum,
            loc.start.cnum - loc.start.bol + 1,
          )
          let fn_name = fun_decl.name.name
          match (fun_decl.type_name, decl_body) {
            (None, DeclStubs(Embedded(language=Some("wasm"), code~))) => {
              let has_wat = parse_extern_wasm_hol_attrs(
                fun_decl.attrs,
                sloc,
                fn_name,
              )
              if has_wat || select_all {
                let (params, ret_mbt_ty, expected_results) = validate_ffi_signature(
                  fun_decl, sloc,
                )
                let binding_name = "\{prefix}\{fn_name}_func"
                validate_mbt_ident(
                  binding_name,
                  sloc,
                  "lifted WAT binding for `\{fn_name}`",
                )
                if binding_owners.get(binding_name) is Some(prev_loc) {
                  fail_lift(
                    sloc,
                    "duplicate lifted binding name `\{binding_name}` (previously defined at \{prev_loc})",
                  )
                }
                binding_owners[binding_name] = sloc
                let wat_src = extract_embedded_wat(code, sloc)
                let func = (active_frontend.assemble)(wat_src, sloc, fn_name)
                let expected_params = params.map(p => p.wasm_ty)
                if func.params != expected_params {
                  fail_lift(
                    sloc,
                    "WAT `(param ...)` types \{@debug.to_string(func.params)} do not match MoonBit FFI parameters \{@debug.to_string(expected_params)} on `\{fn_name}`",
                  )
                }
                if func.results != expected_results {
                  fail_lift(
                    sloc,
                    "WAT `(result ...)` types \{@debug.to_string(func.results)} do not match MoonBit FFI return type `\{ret_mbt_ty}` (\{@debug.to_string(expected_results)}) on `\{fn_name}`",
                  )
                }
                lifted.push({
                  source_label: file,
                  fn_name,
                  binding_name,
                  params,
                  return_mbt_ty: ret_mbt_ty,
                  func,
                })
              }
            }
            (Some(_), _) =>
              validate_non_wat_hol_attrs(
                fun_decl.attrs,
                sloc,
                "method `\{fn_name}`",
              )
            (None, DeclStubs(Embedded(language=Some(lang), ..))) =>
              validate_non_wat_hol_attrs(
                fun_decl.attrs,
                sloc,
                "`extern \"\{lang}\"` function `\{fn_name}`",
              )
            (None, DeclStubs(Embedded(language=None, ..))) =>
              validate_non_wat_hol_attrs(
                fun_decl.attrs,
                sloc,
                "intrinsic stub `\{fn_name}`",
              )
            (None, DeclStubs(Import(..))) =>
              validate_non_wat_hol_attrs(
                fun_decl.attrs,
                sloc,
                "imported stub `\{fn_name}`",
              )
            (None, _) =>
              validate_non_wat_hol_attrs(
                fun_decl.attrs,
                sloc,
                "MoonBit function `\{fn_name}`",
              )
          }
        }
        TopTypeDef(td) => {
          let sloc = fmt_loc(
            file,
            td.tycon_loc.start.lnum,
            td.tycon_loc.start.cnum - td.tycon_loc.start.bol + 1,
          )
          validate_non_wat_hol_attrs(td.attrs, sloc, "type `\{td.tycon}`")
          match td.components {
            Variant(constrs) | Error(EnumPayload(constrs)) =>
              for c in constrs {
                let cloc = fmt_loc(
                  file,
                  c.loc.start.lnum,
                  c.loc.start.cnum - c.loc.start.bol + 1,
                )
                validate_non_wat_hol_attrs(
                  c.attrs,
                  cloc,
                  "constructor `\{td.tycon}::\{c.name.name}`",
                )
              }
            Record(fields~, ..) =>
              for f in fields {
                let floc = fmt_loc(
                  file,
                  f.loc.start.lnum,
                  f.loc.start.cnum - f.loc.start.bol + 1,
                )
                validate_non_wat_hol_attrs(
                  f.attrs,
                  floc,
                  "field `\{td.tycon}.\{f.name.label}`",
                )
              }
            _ => ()
          }
        }
        TopLetDef(binder~, attrs~, loc~, ..) => {
          let sloc = fmt_loc(
            file,
            loc.start.lnum,
            loc.start.cnum - loc.start.bol + 1,
          )
          validate_non_wat_hol_attrs(
            attrs,
            sloc,
            "`let` binding `\{binder.name}`",
          )
        }
        TopImpl(attrs~, loc~, ..) => {
          let sloc = fmt_loc(
            file,
            loc.start.lnum,
            loc.start.cnum - loc.start.bol + 1,
          )
          validate_non_wat_hol_attrs(attrs, sloc, "trait `impl`")
        }
        TopTrait(tr) => {
          let sloc = fmt_loc(
            file,
            tr.loc.start.lnum,
            tr.loc.start.cnum - tr.loc.start.bol + 1,
          )
          validate_non_wat_hol_attrs(tr.attrs, sloc, "trait `\{tr.name.name}`")
          for m in tr.methods {
            let mloc = fmt_loc(
              file,
              m.loc.start.lnum,
              m.loc.start.cnum - m.loc.start.bol + 1,
            )
            validate_non_wat_hol_attrs(
              m.attrs,
              mloc,
              "trait method `\{tr.name.name}::\{m.name.name}`",
            )
          }
        }
        TopTest(attrs~, loc~, ..) => {
          let sloc = fmt_loc(
            file,
            loc.start.lnum,
            loc.start.cnum - loc.start.bol + 1,
          )
          validate_non_wat_hol_attrs(attrs, sloc, "test block")
        }
        TopUsing(attrs~, loc~, ..) => {
          let sloc = fmt_loc(
            file,
            loc.start.lnum,
            loc.start.cnum - loc.start.bol + 1,
          )
          validate_non_wat_hol_attrs(attrs, sloc, "`using` declaration")
        }
        TopView(attrs~, view_constrs~, view_type_name~, loc~, ..) => {
          let sloc = fmt_loc(
            file,
            loc.start.lnum,
            loc.start.cnum - loc.start.bol + 1,
          )
          validate_non_wat_hol_attrs(attrs, sloc, "view `\{view_type_name}`")
          for c in view_constrs {
            let cloc = fmt_loc(
              file,
              c.loc.start.lnum,
              c.loc.start.cnum - c.loc.start.bol + 1,
            )
            validate_non_wat_hol_attrs(
              c.attrs,
              cloc,
              "view constructor `\{view_type_name}::\{c.name.name}`",
            )
          }
        }
        TopImplRelation(attrs~, loc~, ..) => {
          let sloc = fmt_loc(
            file,
            loc.start.lnum,
            loc.start.cnum - loc.start.bol + 1,
          )
          validate_non_wat_hol_attrs(attrs, sloc, "impl relation")
        }
        TopExtend(attrs~, loc~, ..) => {
          let sloc = fmt_loc(
            file,
            loc.start.lnum,
            loc.start.cnum - loc.start.bol + 1,
          )
          validate_non_wat_hol_attrs(attrs, sloc, "`extend` declaration")
        }
        TopExpr(..) | TopImport(..) => ()
      }
    }
  }
  if lifted.is_empty() {
    if select_all {
      fail_lift(
        "<select>", "no embedded `extern \"wasm\"` declarations found in input files",
      )
    } else {
      fail_lift(
        "<select>", "no declarations marked with `#hol.wat` found in input files (annotate declarations with `#hol.wat`, or pass `--all`)",
      )
    }
  }
  lifted
}
