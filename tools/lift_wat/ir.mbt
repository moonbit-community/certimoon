// Lossless typed WebAssembly function IR mirroring `certimoon/wasm/func.mbt`.

///|
suberror LiftError {
  LiftError(String)
}

///|
fn fmt_loc(file : String, line : Int32, col : Int32) -> String {
  "\{file}:\{line}:\{col}"
}

///|
fn[T] fail_lift(loc : String, msg : String) -> T raise LiftError {
  raise LiftError("\{loc}: \{msg}")
}

///|
#derive(Eq, @debug.Debug)
enum ValType {
  I32
  I64
  F32
  F64
  V128
  FuncRef
  ExternRef
}

///|
#derive(Eq, @debug.Debug)
enum WasmBlockType {
  Empty
  Result(ValType)
  TypeIndex(UInt32)
}

///|
#derive(Eq, @debug.Debug)
struct MemArg {
  memidx : UInt32
  align_log2 : UInt32
  offset : UInt32
}

///|
#derive(Eq, @debug.Debug)
struct V128Bytes {
  bytes : Bytes
}

///|
fn V128Bytes::is_zero(self : V128Bytes) -> Bool {
  for i in 0..<16 {
    if self.bytes[i] != b'\x00' {
      return false
    }
  }
  true
}

///|
#derive(Eq, @debug.Debug)
enum WasmInstr {
  Unreachable
  Nop
  Drop
  Select
  SelectTyped(ValType)
  Block(WasmBlockType, Array[WasmInstr])
  Loop(WasmBlockType, Array[WasmInstr])
  If(WasmBlockType, Array[WasmInstr], Array[WasmInstr])
  Br(UInt32)
  BrIf(UInt32)
  BrTable(Array[UInt32], UInt32)
  Return
  LocalGet(UInt32)
  LocalSet(UInt32)
  LocalTee(UInt32)
  RefNullFunc
  RefNullExtern
  RefIsNull
  I32Load(MemArg)
  I64Load(MemArg)
  F32Load(MemArg)
  F64Load(MemArg)
  I32Load8S(MemArg)
  I32Load8U(MemArg)
  I32Load16S(MemArg)
  I32Load16U(MemArg)
  I64Load8S(MemArg)
  I64Load8U(MemArg)
  I64Load16S(MemArg)
  I64Load16U(MemArg)
  I64Load32S(MemArg)
  I64Load32U(MemArg)
  I32Store(MemArg)
  I64Store(MemArg)
  F32Store(MemArg)
  F64Store(MemArg)
  I32Store8(MemArg)
  I32Store16(MemArg)
  I64Store8(MemArg)
  I64Store16(MemArg)
  I64Store32(MemArg)
  MemorySize(UInt32)
  MemoryGrow(UInt32)
  MemoryFill(UInt32)
  MemoryCopy(dst_mem~ : UInt32, src_mem~ : UInt32)
  I32Const(UInt32)
  I64Const(UInt64)
  F32Const(UInt32)
  F64Const(UInt64)
  I32Eqz
  I32Eq
  I32Ne
  I32LtS
  I32LtU
  I32GtS
  I32GtU
  I32LeS
  I32LeU
  I32GeS
  I32GeU
  I64Eqz
  I64Eq
  I64Ne
  I64LtS
  I64LtU
  I64GtS
  I64GtU
  I64LeS
  I64LeU
  I64GeS
  I64GeU
  F32Eq
  F32Ne
  F32Lt
  F32Gt
  F32Le
  F32Ge
  F64Eq
  F64Ne
  F64Lt
  F64Gt
  F64Le
  F64Ge
  I32Clz
  I32Ctz
  I32Popcnt
  I32Add
  I32Sub
  I32Mul
  I32DivS
  I32DivU
  I32RemS
  I32RemU
  I32And
  I32Or
  I32Xor
  I32Shl
  I32ShrS
  I32ShrU
  I32Rotl
  I32Rotr
  I64Clz
  I64Ctz
  I64Popcnt
  I64Add
  I64Sub
  I64Mul
  I64DivS
  I64DivU
  I64RemS
  I64RemU
  I64And
  I64Or
  I64Xor
  I64Shl
  I64ShrS
  I64ShrU
  I64Rotl
  I64Rotr
  F32Abs
  F32Neg
  F32Ceil
  F32Floor
  F32Trunc
  F32Nearest
  F32Sqrt
  F32Add
  F32Sub
  F32Mul
  F32Div
  F32Min
  F32Max
  F32Copysign
  F64Abs
  F64Neg
  F64Ceil
  F64Floor
  F64Trunc
  F64Nearest
  F64Sqrt
  F64Add
  F64Sub
  F64Mul
  F64Div
  F64Min
  F64Max
  F64Copysign
  I32WrapI64
  I32TruncF32S
  I32TruncF32U
  I32TruncF64S
  I32TruncF64U
  I64ExtendI32S
  I64ExtendI32U
  I64TruncF32S
  I64TruncF32U
  I64TruncF64S
  I64TruncF64U
  F32ConvertI32S
  F32ConvertI32U
  F32ConvertI64S
  F32ConvertI64U
  F32DemoteF64
  F64ConvertI32S
  F64ConvertI32U
  F64ConvertI64S
  F64ConvertI64U
  F64PromoteF32
  I32ReinterpretF32
  I64ReinterpretF64
  F32ReinterpretI32
  F64ReinterpretI64
  I32Extend8S
  I32Extend16S
  I64Extend8S
  I64Extend16S
  I64Extend32S
  I32TruncSatF32S
  I32TruncSatF32U
  I32TruncSatF64S
  I32TruncSatF64U
  I64TruncSatF32S
  I64TruncSatF32U
  I64TruncSatF64S
  I64TruncSatF64U
  V128Const(V128Bytes)
  V128Load(MemArg)
  V128Load8x8S(MemArg)
  V128Load8x8U(MemArg)
  V128Load16x4S(MemArg)
  V128Load16x4U(MemArg)
  V128Load32x2S(MemArg)
  V128Load32x2U(MemArg)
  V128Load8Splat(MemArg)
  V128Load16Splat(MemArg)
  V128Load32Splat(MemArg)
  V128Load64Splat(MemArg)
  V128Load32Zero(MemArg)
  V128Load64Zero(MemArg)
  V128Store(MemArg)
  V128Load8Lane(MemArg, UInt32)
  V128Load16Lane(MemArg, UInt32)
  V128Load32Lane(MemArg, UInt32)
  V128Load64Lane(MemArg, UInt32)
  V128Store8Lane(MemArg, UInt32)
  V128Store16Lane(MemArg, UInt32)
  V128Store32Lane(MemArg, UInt32)
  V128Store64Lane(MemArg, UInt32)
  I8x16Splat
  I16x8Splat
  I32x4Splat
  I64x2Splat
  F32x4Splat
  F64x2Splat
  I8x16ExtractLaneS(UInt32)
  I8x16ExtractLaneU(UInt32)
  I8x16ReplaceLane(UInt32)
  I16x8ExtractLaneS(UInt32)
  I16x8ExtractLaneU(UInt32)
  I16x8ReplaceLane(UInt32)
  I32x4ExtractLane(UInt32)
  I32x4ReplaceLane(UInt32)
  I64x2ExtractLane(UInt32)
  I64x2ReplaceLane(UInt32)
  F32x4ExtractLane(UInt32)
  F32x4ReplaceLane(UInt32)
  F64x2ExtractLane(UInt32)
  F64x2ReplaceLane(UInt32)
  I16x8ExtendLowI8x16U
  I16x8ExtendHighI8x16U
  I16x8ExtaddPairwiseI8x16U
  I32x4ExtaddPairwiseI16x8U
  I16x8Add
  I32x4Add
  I32x4ExtmulLowI16x8U
  I32x4ExtmulHighI16x8U
}

///|
#derive(Eq, @debug.Debug)
struct WasmFunc {
  params : Array[ValType]
  results : Array[ValType]
  locals : Array[ValType]
  body : Array[WasmInstr]
}

///|
#derive(Eq, @debug.Debug)
enum ParamOwnership {
  Scalar
  Borrow
  Owned
}

///|
#derive(Eq, @debug.Debug)
struct ParamInfo {
  name : String
  mbt_ty : String
  wasm_ty : ValType
  ownership : ParamOwnership
}

///|
struct LiftedWatFunc {
  source_label : String
  fn_name : String
  binding_name : String
  params : Array[ParamInfo]
  return_mbt_ty : String
  func : WasmFunc
}
