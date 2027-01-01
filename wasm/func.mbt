// Lossless typed WebAssembly function AST (`WasmFunc`) and direct structural
// HOL kernel encoder (`code_term`, `signature_term`, `locals_term`), with zero
// calls to `code_of_wat` or `@term_syntax`.

///|
/// Value types in WebAssembly signatures, locals, and block results.
#derive(Eq, Debug)
pub(all) enum ValType {
  I32
  I64
  F32
  F64
  V128
  FuncRef
  ExternRef
}

///|
/// Block result signatures for `block`, `loop`, and `if`.
#derive(Eq, Debug)
pub(all) enum WasmBlockType {
  Empty
  Result(ValType)
  TypeIndex(UInt)
}

///|
/// Explicit WebAssembly memory immediate: memory index, base-2 alignment
/// exponent (`align = 2 ** align_log2`), and byte offset.
#derive(Eq, Debug)
pub(all) struct MemArg {
  memidx : UInt
  align_log2 : UInt
  offset : UInt
}

///|
pub fn MemArg::new(
  align_log2~ : UInt,
  offset? : UInt = 0,
  memidx? : UInt = 0,
) -> MemArg {
  { memidx, align_log2, offset }
}

///|
/// Lossless 16-byte WebAssembly `v128` immediate in canonical little-endian
/// byte order.
#derive(Eq, Debug)
pub struct V128Bytes {
  bytes : Bytes
}

///|
pub fn V128Bytes::bytes(self : V128Bytes) -> Bytes {
  self.bytes
}

///|
pub fn V128Bytes::from_bytes(bytes : Bytes) -> V128Bytes raise {
  guard bytes.length() == 16 else {
    raise Failure(
      "certimoon/wasm: V128Bytes immediate requires 16 bytes, got \{bytes.length()}",
    )
  }
  { bytes, }
}

///|
pub fn V128Bytes::from_array(bytes : Array[Byte]) -> V128Bytes raise {
  V128Bytes::from_bytes(Bytes::from_array(bytes))
}

///|
pub fn V128Bytes::zero() -> V128Bytes {
  { bytes: Bytes::make(16, b'\x00') }
}

///|
pub fn V128Bytes::i8x16(
  b0 : Byte,
  b1 : Byte,
  b2 : Byte,
  b3 : Byte,
  b4 : Byte,
  b5 : Byte,
  b6 : Byte,
  b7 : Byte,
  b8 : Byte,
  b9 : Byte,
  b10 : Byte,
  b11 : Byte,
  b12 : Byte,
  b13 : Byte,
  b14 : Byte,
  b15 : Byte,
) -> V128Bytes {
  {
    bytes: Bytes::from_array([
      b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    ]),
  }
}

///|
pub fn V128Bytes::i16x8(
  w0 : UInt16,
  w1 : UInt16,
  w2 : UInt16,
  w3 : UInt16,
  w4 : UInt16,
  w5 : UInt16,
  w6 : UInt16,
  w7 : UInt16,
) -> V128Bytes {
  let out : Array[Byte] = []
  for w in [w0, w1, w2, w3, w4, w5, w6, w7] {
    let u = w.to_int()
    out.push((u & 0xFF).to_byte())
    out.push(((u >> 8) & 0xFF).to_byte())
  }
  { bytes: Bytes::from_array(out) }
}

///|
pub fn V128Bytes::i32x4(l0 : UInt, l1 : UInt, l2 : UInt, l3 : UInt) -> V128Bytes {
  let out : Array[Byte] = []
  for l in [l0, l1, l2, l3] {
    out.push((l & 0xFFU).to_byte())
    out.push(((l >> 8) & 0xFFU).to_byte())
    out.push(((l >> 16) & 0xFFU).to_byte())
    out.push(((l >> 24) & 0xFFU).to_byte())
  }
  { bytes: Bytes::from_array(out) }
}

///|
pub fn V128Bytes::i64x2(l0 : UInt64, l1 : UInt64) -> V128Bytes {
  let out : Array[Byte] = []
  for l in [l0, l1] {
    for k in 0..<8 {
      out.push(((l >> (8 * k)) & 0xFFUL).to_byte())
    }
  }
  { bytes: Bytes::from_array(out) }
}

///|
/// Lossless typed WebAssembly instructions covering scalar control flow,
/// locals/globals/tables/references, scalar and bulk memory, integer and
/// floating-point arithmetic/conversions, and WasmCert's concrete SIMD subset.
#derive(Eq, Debug)
pub(all) enum WasmInstr {
  // Control and parametric
  Unreachable
  Nop
  Drop
  Select
  SelectTyped(ValType)
  Block(WasmBlockType, Array[WasmInstr])
  Loop(WasmBlockType, Array[WasmInstr])
  If(WasmBlockType, Array[WasmInstr], Array[WasmInstr])
  Br(UInt)
  BrIf(UInt)
  BrTable(Array[UInt], UInt)
  Return
  Call(UInt)
  CallIndirect(table_idx~ : UInt, type_idx~ : UInt)
  // Locals, globals, tables, and references
  LocalGet(UInt)
  LocalSet(UInt)
  LocalTee(UInt)
  GlobalGet(UInt)
  GlobalSet(UInt)
  TableGet(UInt)
  TableSet(UInt)
  TableSize(UInt)
  TableGrow(UInt)
  TableFill(UInt)
  TableCopy(dst_table~ : UInt, src_table~ : UInt)
  TableInit(table_idx~ : UInt, elem_idx~ : UInt)
  ElemDrop(UInt)
  RefNullFunc
  RefNullExtern
  RefIsNull
  RefFunc(UInt)
  // Scalar memory and bulk memory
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
  MemorySize(UInt)
  MemoryGrow(UInt)
  MemoryFill(UInt)
  MemoryCopy(dst_mem~ : UInt, src_mem~ : UInt)
  MemoryInit(memidx~ : UInt, data_idx~ : UInt)
  DataDrop(UInt)
  // Scalar constants (exact unsigned bit patterns)
  I32Const(UInt)
  I64Const(UInt64)
  F32Const(UInt)
  F64Const(UInt64)
  // Comparisons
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
  // Integer arithmetic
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
  // Floating-point arithmetic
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
  // Conversions, sign extensions, reinterprets, and saturating truncations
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
  // SIMD constants, loads, stores, lane operations, and arithmetic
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
  V128Load8Lane(MemArg, UInt)
  V128Load16Lane(MemArg, UInt)
  V128Load32Lane(MemArg, UInt)
  V128Load64Lane(MemArg, UInt)
  V128Store8Lane(MemArg, UInt)
  V128Store16Lane(MemArg, UInt)
  V128Store32Lane(MemArg, UInt)
  V128Store64Lane(MemArg, UInt)
  I8x16Splat
  I16x8Splat
  I32x4Splat
  I64x2Splat
  F32x4Splat
  F64x2Splat
  I8x16ExtractLaneS(UInt)
  I8x16ExtractLaneU(UInt)
  I8x16ReplaceLane(UInt)
  I16x8ExtractLaneS(UInt)
  I16x8ExtractLaneU(UInt)
  I16x8ReplaceLane(UInt)
  I32x4ExtractLane(UInt)
  I32x4ReplaceLane(UInt)
  I64x2ExtractLane(UInt)
  I64x2ReplaceLane(UInt)
  F32x4ExtractLane(UInt)
  F32x4ReplaceLane(UInt)
  F64x2ExtractLane(UInt)
  F64x2ReplaceLane(UInt)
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
/// Lossless typed WebAssembly function declaration.
#derive(Eq, Debug)
pub(all) struct WasmFunc {
  params : Array[ValType]
  results : Array[ValType]
  locals : Array[ValType]
  body : Array[WasmInstr]
}

// Direct structural HOL kernel term encoding (no `code_of_wat` or `parse_term`).

///|
fn uint_num(n : UInt) -> @kernel.Term raise {
  @nums.mk_small_numeral(n.to_int64())
}

///|
fn check_mem0(memidx : UInt) -> Unit raise {
  guard memidx == 0U else {
    raise Failure(
      "certimoon/wasm: WasmCert b_e supports only memory index 0, got \{memidx}",
    )
  }
}

///|
fn ValType::encode_term(self : ValType) -> @kernel.Term raise {
  match self {
    I32 => call("T_num", [con("T_i32")])
    I64 => call("T_num", [con("T_i64")])
    F32 => call("T_num", [con("T_f32")])
    F64 => call("T_num", [con("T_f64")])
    V128 => call("T_vec", [con("T_v128")])
    FuncRef => call("T_ref", [con("T_func_ref")])
    ExternRef => call("T_ref", [con("T_ext_ref")])
  }
}

///|
pub fn ValType::to_term(self : ValType) -> @kernel.Term raise {
  load()
  self.encode_term()
}

///|
fn valtype_list_term(ts : Array[ValType]) -> @kernel.Term raise {
  let items = []
  for t in ts {
    items.push(t.encode_term())
  }
  list_term(items, hol_type("valtype"))
}

///|
fn WasmBlockType::encode_term(self : WasmBlockType) -> @kernel.Term raise {
  match self {
    Empty => call("Tbv", [none_term(hol_type("valtype"))])
    Result(t) => call("Tbv", [some_term(t.encode_term())])
    TypeIndex(idx) => call("Tbf", [uint_num(idx)])
  }
}

///|
pub fn WasmBlockType::to_term(self : WasmBlockType) -> @kernel.Term raise {
  load()
  self.encode_term()
}

///|
fn V128Bytes::encode_v_vec_term(self : V128Bytes) -> @kernel.Term raise {
  guard self.bytes.length() == 16 else {
    raise Failure(
      "certimoon/wasm: V128Bytes immediate requires 16 bytes, got \{self.bytes.length()}",
    )
  }
  let mut bits = 0N
  for i in 0..<16 {
    let b = BigInt::from_int(self.bytes[i].to_int())
    bits = bits + (b << (8 * i))
  }
  call("ConstVec128", [call("mk_v128", [word_term(128, bits.to_string())])])
}

///|
/// The 16-byte `v128` value as a HOL `v_vec`: `ConstVec128(mk_v128(word(n)))`.
pub fn V128Bytes::to_term(self : V128Bytes) -> @kernel.Term raise {
  load()
  self.encode_v_vec_term()
}

///|
fn scalar_load_term(
  num_ty : String,
  packed : (String, String)?,
  m : MemArg,
) -> @kernel.Term raise {
  check_mem0(m.memidx)
  let pk = match packed {
    None => none_term(tp_sx_type())
    Some((tp, sx)) => some_term(@pair.mk_pair((con(tp), con(sx))))
  }
  call("Load", [con(num_ty), pk, uint_num(m.align_log2), uint_num(m.offset)])
}

///|
fn scalar_store_term(
  num_ty : String,
  packed : String?,
  m : MemArg,
) -> @kernel.Term raise {
  check_mem0(m.memidx)
  let pk = match packed {
    None => none_term(hol_type("tp_num"))
    Some(tp) => some_term(con(tp))
  }
  call("Store", [con(num_ty), pk, uint_num(m.align_log2), uint_num(m.offset)])
}

///|
fn vec_load_term(loadop : @kernel.Term, m : MemArg) -> @kernel.Term raise {
  check_mem0(m.memidx)
  call("Load_vec", [loadop, uint_num(m.align_log2), uint_num(m.offset)])
}

///|
fn vec_load_lane_term(
  shape : String,
  m : MemArg,
  lane : UInt,
) -> @kernel.Term raise {
  check_mem0(m.memidx)
  call("Load_lane_vec", [
    con(shape),
    uint_num(lane),
    uint_num(m.align_log2),
    uint_num(m.offset),
  ])
}

///|
fn vec_store_term(storeop : @kernel.Term, m : MemArg) -> @kernel.Term raise {
  check_mem0(m.memidx)
  call("Store_vec", [storeop, uint_num(m.align_log2), uint_num(m.offset)])
}

///|
fn int_unop_term(num_ty : String, op : String) -> @kernel.Term raise {
  call("Unop", [con(num_ty), call("Unop_i", [con(op)])])
}

///|
fn float_unop_term(num_ty : String, op : String) -> @kernel.Term raise {
  call("Unop", [con(num_ty), call("Unop_f", [con(op)])])
}

///|
fn extend_s_term(num_ty : String, tp : String) -> @kernel.Term raise {
  call("Unop", [con(num_ty), call("Extend_s", [con(tp)])])
}

///|
fn int_binop_term(num_ty : String, op : @kernel.Term) -> @kernel.Term raise {
  call("Binop", [con(num_ty), call("Binop_i", [op])])
}

///|
fn float_binop_term(num_ty : String, op : String) -> @kernel.Term raise {
  call("Binop", [con(num_ty), call("Binop_f", [con(op)])])
}

///|
fn int_relop_term(num_ty : String, op : @kernel.Term) -> @kernel.Term raise {
  call("Relop", [con(num_ty), call("Relop_i", [op])])
}

///|
fn float_relop_term(num_ty : String, op : String) -> @kernel.Term raise {
  call("Relop", [con(num_ty), call("Relop_f", [con(op)])])
}

///|
fn cvtop_term(
  dst_ty : String,
  kind : String,
  src_ty : String,
  sat_sx : (String, String)?,
) -> @kernel.Term raise {
  let opt = match sat_sx {
    None => none_term(sat_sx_type())
    Some((sat, sx)) => some_term(@pair.mk_pair((con(sat), con(sx))))
  }
  call("Cvtop", [con(dst_ty), con(kind), con(src_ty), opt])
}

///|
fn encode_instrs_term(body : Array[WasmInstr]) -> @kernel.Term raise {
  let items = []
  for ins in body {
    items.push(ins.encode_term())
  }
  list_term(items, hol_type("b_e"))
}

///|
fn WasmInstr::encode_term(self : WasmInstr) -> @kernel.Term raise {
  match self {
    Unreachable => con("Unreachable")
    Nop => con("Nop")
    Drop => con("Drop")
    Select => call("Select", [none_term(hol_type("valtype"))])
    SelectTyped(t) => call("Select", [some_term(t.encode_term())])
    Block(bt, body) =>
      call("Block", [bt.encode_term(), encode_instrs_term(body)])
    Loop(bt, body) => call("Loop", [bt.encode_term(), encode_instrs_term(body)])
    If(bt, then_, else_) =>
      call("If", [
        bt.encode_term(),
        encode_instrs_term(then_),
        encode_instrs_term(else_),
      ])
    Br(d) => call("Br", [uint_num(d)])
    BrIf(d) => call("Br_if", [uint_num(d)])
    BrTable(targets, default_target) => {
      let ts = []
      for t in targets {
        ts.push(uint_num(t))
      }
      call("Br_table", [list_term(ts, hol_type("num")), uint_num(default_target)])
    }
    Return => con("Return")
    Call(idx) => call("Call", [uint_num(idx)])
    CallIndirect(table_idx~, type_idx~) =>
      call("Call_indirect", [uint_num(table_idx), uint_num(type_idx)])
    LocalGet(idx) => call("Local_get", [uint_num(idx)])
    LocalSet(idx) => call("Local_set", [uint_num(idx)])
    LocalTee(idx) => call("Local_tee", [uint_num(idx)])
    GlobalGet(idx) => call("Global_get", [uint_num(idx)])
    GlobalSet(idx) => call("Global_set", [uint_num(idx)])
    TableGet(idx) => call("Table_get", [uint_num(idx)])
    TableSet(idx) => call("Table_set", [uint_num(idx)])
    TableSize(idx) => call("Table_size", [uint_num(idx)])
    TableGrow(idx) => call("Table_grow", [uint_num(idx)])
    TableFill(idx) => call("Table_fill", [uint_num(idx)])
    TableCopy(dst_table~, src_table~) =>
      call("Table_copy", [uint_num(dst_table), uint_num(src_table)])
    TableInit(table_idx~, elem_idx~) =>
      call("Table_init", [uint_num(table_idx), uint_num(elem_idx)])
    ElemDrop(idx) => call("Elem_drop", [uint_num(idx)])
    RefNullFunc => call("Ref_null", [con("T_func_ref")])
    RefNullExtern => call("Ref_null", [con("T_ext_ref")])
    RefIsNull => con("Ref_is_null")
    RefFunc(idx) => call("Ref_func", [uint_num(idx)])
    I32Load(m) => scalar_load_term("T_i32", None, m)
    I64Load(m) => scalar_load_term("T_i64", None, m)
    F32Load(m) => scalar_load_term("T_f32", None, m)
    F64Load(m) => scalar_load_term("T_f64", None, m)
    I32Load8S(m) => scalar_load_term("T_i32", Some(("Tp_i8", "S")), m)
    I32Load8U(m) => scalar_load_term("T_i32", Some(("Tp_i8", "U")), m)
    I32Load16S(m) => scalar_load_term("T_i32", Some(("Tp_i16", "S")), m)
    I32Load16U(m) => scalar_load_term("T_i32", Some(("Tp_i16", "U")), m)
    I64Load8S(m) => scalar_load_term("T_i64", Some(("Tp_i8", "S")), m)
    I64Load8U(m) => scalar_load_term("T_i64", Some(("Tp_i8", "U")), m)
    I64Load16S(m) => scalar_load_term("T_i64", Some(("Tp_i16", "S")), m)
    I64Load16U(m) => scalar_load_term("T_i64", Some(("Tp_i16", "U")), m)
    I64Load32S(m) => scalar_load_term("T_i64", Some(("Tp_i32", "S")), m)
    I64Load32U(m) => scalar_load_term("T_i64", Some(("Tp_i32", "U")), m)
    I32Store(m) => scalar_store_term("T_i32", None, m)
    I64Store(m) => scalar_store_term("T_i64", None, m)
    F32Store(m) => scalar_store_term("T_f32", None, m)
    F64Store(m) => scalar_store_term("T_f64", None, m)
    I32Store8(m) => scalar_store_term("T_i32", Some("Tp_i8"), m)
    I32Store16(m) => scalar_store_term("T_i32", Some("Tp_i16"), m)
    I64Store8(m) => scalar_store_term("T_i64", Some("Tp_i8"), m)
    I64Store16(m) => scalar_store_term("T_i64", Some("Tp_i16"), m)
    I64Store32(m) => scalar_store_term("T_i64", Some("Tp_i32"), m)
    MemorySize(memidx) => {
      check_mem0(memidx)
      con("Memory_size")
    }
    MemoryGrow(memidx) => {
      check_mem0(memidx)
      con("Memory_grow")
    }
    MemoryFill(memidx) => {
      check_mem0(memidx)
      con("Memory_fill")
    }
    MemoryCopy(dst_mem~, src_mem~) => {
      check_mem0(dst_mem)
      check_mem0(src_mem)
      con("Memory_copy")
    }
    MemoryInit(memidx~, data_idx~) => {
      check_mem0(memidx)
      call("Memory_init", [uint_num(data_idx)])
    }
    DataDrop(idx) => call("Data_drop", [uint_num(idx)])
    I32Const(n) =>
      call("EConstNum", [call("ConstInt32", [word_term(32, n.to_string())])])
    I64Const(n) =>
      call("EConstNum", [call("ConstInt64", [word_term(64, n.to_string())])])
    F32Const(bits) =>
      call("EConstNum", [
        call("ConstFloat32", [call("mk_f32", [word_term(32, bits.to_string())])]),
      ])
    F64Const(bits) =>
      call("EConstNum", [
        call("ConstFloat64", [call("mk_f64", [word_term(64, bits.to_string())])]),
      ])
    I32Eqz => call("Testop", [con("T_i32"), con("Eqz")])
    I32Eq => int_relop_term("T_i32", con("Eq"))
    I32Ne => int_relop_term("T_i32", con("Ne"))
    I32LtS => int_relop_term("T_i32", call("Lt", [con("S")]))
    I32LtU => int_relop_term("T_i32", call("Lt", [con("U")]))
    I32GtS => int_relop_term("T_i32", call("Gt", [con("S")]))
    I32GtU => int_relop_term("T_i32", call("Gt", [con("U")]))
    I32LeS => int_relop_term("T_i32", call("Le", [con("S")]))
    I32LeU => int_relop_term("T_i32", call("Le", [con("U")]))
    I32GeS => int_relop_term("T_i32", call("Ge", [con("S")]))
    I32GeU => int_relop_term("T_i32", call("Ge", [con("U")]))
    I64Eqz => call("Testop", [con("T_i64"), con("Eqz")])
    I64Eq => int_relop_term("T_i64", con("Eq"))
    I64Ne => int_relop_term("T_i64", con("Ne"))
    I64LtS => int_relop_term("T_i64", call("Lt", [con("S")]))
    I64LtU => int_relop_term("T_i64", call("Lt", [con("U")]))
    I64GtS => int_relop_term("T_i64", call("Gt", [con("S")]))
    I64GtU => int_relop_term("T_i64", call("Gt", [con("U")]))
    I64LeS => int_relop_term("T_i64", call("Le", [con("S")]))
    I64LeU => int_relop_term("T_i64", call("Le", [con("U")]))
    I64GeS => int_relop_term("T_i64", call("Ge", [con("S")]))
    I64GeU => int_relop_term("T_i64", call("Ge", [con("U")]))
    F32Eq => float_relop_term("T_f32", "Eqf")
    F32Ne => float_relop_term("T_f32", "Nef")
    F32Lt => float_relop_term("T_f32", "Ltf")
    F32Gt => float_relop_term("T_f32", "Gtf")
    F32Le => float_relop_term("T_f32", "Lef")
    F32Ge => float_relop_term("T_f32", "Gef")
    F64Eq => float_relop_term("T_f64", "Eqf")
    F64Ne => float_relop_term("T_f64", "Nef")
    F64Lt => float_relop_term("T_f64", "Ltf")
    F64Gt => float_relop_term("T_f64", "Gtf")
    F64Le => float_relop_term("T_f64", "Lef")
    F64Ge => float_relop_term("T_f64", "Gef")
    I32Clz => int_unop_term("T_i32", "Clz")
    I32Ctz => int_unop_term("T_i32", "Ctz")
    I32Popcnt => int_unop_term("T_i32", "Popcnt")
    I32Add => int_binop_term("T_i32", con("Add"))
    I32Sub => int_binop_term("T_i32", con("Sub"))
    I32Mul => int_binop_term("T_i32", con("Mul"))
    I32DivS => int_binop_term("T_i32", call("Div", [con("S")]))
    I32DivU => int_binop_term("T_i32", call("Div", [con("U")]))
    I32RemS => int_binop_term("T_i32", call("Rem", [con("S")]))
    I32RemU => int_binop_term("T_i32", call("Rem", [con("U")]))
    I32And => int_binop_term("T_i32", con("And"))
    I32Or => int_binop_term("T_i32", con("Or"))
    I32Xor => int_binop_term("T_i32", con("Xor"))
    I32Shl => int_binop_term("T_i32", con("Shl"))
    I32ShrS => int_binop_term("T_i32", call("Shr", [con("S")]))
    I32ShrU => int_binop_term("T_i32", call("Shr", [con("U")]))
    I32Rotl => int_binop_term("T_i32", con("Rotl"))
    I32Rotr => int_binop_term("T_i32", con("Rotr"))
    I64Clz => int_unop_term("T_i64", "Clz")
    I64Ctz => int_unop_term("T_i64", "Ctz")
    I64Popcnt => int_unop_term("T_i64", "Popcnt")
    I64Add => int_binop_term("T_i64", con("Add"))
    I64Sub => int_binop_term("T_i64", con("Sub"))
    I64Mul => int_binop_term("T_i64", con("Mul"))
    I64DivS => int_binop_term("T_i64", call("Div", [con("S")]))
    I64DivU => int_binop_term("T_i64", call("Div", [con("U")]))
    I64RemS => int_binop_term("T_i64", call("Rem", [con("S")]))
    I64RemU => int_binop_term("T_i64", call("Rem", [con("U")]))
    I64And => int_binop_term("T_i64", con("And"))
    I64Or => int_binop_term("T_i64", con("Or"))
    I64Xor => int_binop_term("T_i64", con("Xor"))
    I64Shl => int_binop_term("T_i64", con("Shl"))
    I64ShrS => int_binop_term("T_i64", call("Shr", [con("S")]))
    I64ShrU => int_binop_term("T_i64", call("Shr", [con("U")]))
    I64Rotl => int_binop_term("T_i64", con("Rotl"))
    I64Rotr => int_binop_term("T_i64", con("Rotr"))
    F32Abs => float_unop_term("T_f32", "Abs")
    F32Neg => float_unop_term("T_f32", "Neg")
    F32Ceil => float_unop_term("T_f32", "Ceil")
    F32Floor => float_unop_term("T_f32", "Floor")
    F32Trunc => float_unop_term("T_f32", "Trunc")
    F32Nearest => float_unop_term("T_f32", "Nearest")
    F32Sqrt => float_unop_term("T_f32", "Sqrt")
    F32Add => float_binop_term("T_f32", "Addf")
    F32Sub => float_binop_term("T_f32", "Subf")
    F32Mul => float_binop_term("T_f32", "Mulf")
    F32Div => float_binop_term("T_f32", "Divf")
    F32Min => float_binop_term("T_f32", "Min")
    F32Max => float_binop_term("T_f32", "Max")
    F32Copysign => float_binop_term("T_f32", "Copysign")
    F64Abs => float_unop_term("T_f64", "Abs")
    F64Neg => float_unop_term("T_f64", "Neg")
    F64Ceil => float_unop_term("T_f64", "Ceil")
    F64Floor => float_unop_term("T_f64", "Floor")
    F64Trunc => float_unop_term("T_f64", "Trunc")
    F64Nearest => float_unop_term("T_f64", "Nearest")
    F64Sqrt => float_unop_term("T_f64", "Sqrt")
    F64Add => float_binop_term("T_f64", "Addf")
    F64Sub => float_binop_term("T_f64", "Subf")
    F64Mul => float_binop_term("T_f64", "Mulf")
    F64Div => float_binop_term("T_f64", "Divf")
    F64Min => float_binop_term("T_f64", "Min")
    F64Max => float_binop_term("T_f64", "Max")
    F64Copysign => float_binop_term("T_f64", "Copysign")
    I32WrapI64 => cvtop_term("T_i32", "Convert", "T_i64", None)
    I32TruncF32S =>
      cvtop_term("T_i32", "Convert", "T_f32", Some(("Nonsat", "S")))
    I32TruncF32U =>
      cvtop_term("T_i32", "Convert", "T_f32", Some(("Nonsat", "U")))
    I32TruncF64S =>
      cvtop_term("T_i32", "Convert", "T_f64", Some(("Nonsat", "S")))
    I32TruncF64U =>
      cvtop_term("T_i32", "Convert", "T_f64", Some(("Nonsat", "U")))
    I64ExtendI32S =>
      cvtop_term("T_i64", "Convert", "T_i32", Some(("Nonsat", "S")))
    I64ExtendI32U =>
      cvtop_term("T_i64", "Convert", "T_i32", Some(("Nonsat", "U")))
    I64TruncF32S =>
      cvtop_term("T_i64", "Convert", "T_f32", Some(("Nonsat", "S")))
    I64TruncF32U =>
      cvtop_term("T_i64", "Convert", "T_f32", Some(("Nonsat", "U")))
    I64TruncF64S =>
      cvtop_term("T_i64", "Convert", "T_f64", Some(("Nonsat", "S")))
    I64TruncF64U =>
      cvtop_term("T_i64", "Convert", "T_f64", Some(("Nonsat", "U")))
    F32ConvertI32S =>
      cvtop_term("T_f32", "Convert", "T_i32", Some(("Nonsat", "S")))
    F32ConvertI32U =>
      cvtop_term("T_f32", "Convert", "T_i32", Some(("Nonsat", "U")))
    F32ConvertI64S =>
      cvtop_term("T_f32", "Convert", "T_i64", Some(("Nonsat", "S")))
    F32ConvertI64U =>
      cvtop_term("T_f32", "Convert", "T_i64", Some(("Nonsat", "U")))
    F32DemoteF64 => cvtop_term("T_f32", "Convert", "T_f64", None)
    F64ConvertI32S =>
      cvtop_term("T_f64", "Convert", "T_i32", Some(("Nonsat", "S")))
    F64ConvertI32U =>
      cvtop_term("T_f64", "Convert", "T_i32", Some(("Nonsat", "U")))
    F64ConvertI64S =>
      cvtop_term("T_f64", "Convert", "T_i64", Some(("Nonsat", "S")))
    F64ConvertI64U =>
      cvtop_term("T_f64", "Convert", "T_i64", Some(("Nonsat", "U")))
    F64PromoteF32 => cvtop_term("T_f64", "Convert", "T_f32", None)
    I32ReinterpretF32 => cvtop_term("T_i32", "Reinterpret", "T_f32", None)
    I64ReinterpretF64 => cvtop_term("T_i64", "Reinterpret", "T_f64", None)
    F32ReinterpretI32 => cvtop_term("T_f32", "Reinterpret", "T_i32", None)
    F64ReinterpretI64 => cvtop_term("T_f64", "Reinterpret", "T_i64", None)
    I32Extend8S => extend_s_term("T_i32", "Tp_i8")
    I32Extend16S => extend_s_term("T_i32", "Tp_i16")
    I64Extend8S => extend_s_term("T_i64", "Tp_i8")
    I64Extend16S => extend_s_term("T_i64", "Tp_i16")
    I64Extend32S => extend_s_term("T_i64", "Tp_i32")
    I32TruncSatF32S =>
      cvtop_term("T_i32", "Convert", "T_f32", Some(("Sat", "S")))
    I32TruncSatF32U =>
      cvtop_term("T_i32", "Convert", "T_f32", Some(("Sat", "U")))
    I32TruncSatF64S =>
      cvtop_term("T_i32", "Convert", "T_f64", Some(("Sat", "S")))
    I32TruncSatF64U =>
      cvtop_term("T_i32", "Convert", "T_f64", Some(("Sat", "U")))
    I64TruncSatF32S =>
      cvtop_term("T_i64", "Convert", "T_f32", Some(("Sat", "S")))
    I64TruncSatF32U =>
      cvtop_term("T_i64", "Convert", "T_f32", Some(("Sat", "U")))
    I64TruncSatF64S =>
      cvtop_term("T_i64", "Convert", "T_f64", Some(("Sat", "S")))
    I64TruncSatF64U =>
      cvtop_term("T_i64", "Convert", "T_f64", Some(("Sat", "U")))
    V128Const(v) => call("EConstVec", [v.encode_v_vec_term()])
    V128Load(m) => vec_load_term(con("Load_128"), m)
    V128Load8x8S(m) =>
      vec_load_term(call("Load_packed_vec", [con("Tp_v8_8"), con("S")]), m)
    V128Load8x8U(m) =>
      vec_load_term(call("Load_packed_vec", [con("Tp_v8_8"), con("U")]), m)
    V128Load16x4S(m) =>
      vec_load_term(call("Load_packed_vec", [con("Tp_v16_4"), con("S")]), m)
    V128Load16x4U(m) =>
      vec_load_term(call("Load_packed_vec", [con("Tp_v16_4"), con("U")]), m)
    V128Load32x2S(m) =>
      vec_load_term(call("Load_packed_vec", [con("Tp_v32_2"), con("S")]), m)
    V128Load32x2U(m) =>
      vec_load_term(call("Load_packed_vec", [con("Tp_v32_2"), con("U")]), m)
    V128Load8Splat(m) =>
      vec_load_term(call("Load_splat", [con("I8_16")]), m)
    V128Load16Splat(m) =>
      vec_load_term(call("Load_splat", [con("I16_8")]), m)
    V128Load32Splat(m) =>
      vec_load_term(call("Load_splat", [con("I32_4")]), m)
    V128Load64Splat(m) =>
      vec_load_term(call("Load_splat", [con("I64_2")]), m)
    V128Load32Zero(m) => vec_load_term(con("Load_32_zero"), m)
    V128Load64Zero(m) => vec_load_term(con("Load_64_zero"), m)
    V128Store(m) => vec_store_term(con("Store_128"), m)
    V128Load8Lane(m, lane) => vec_load_lane_term("I8_16", m, lane)
    V128Load16Lane(m, lane) => vec_load_lane_term("I16_8", m, lane)
    V128Load32Lane(m, lane) => vec_load_lane_term("I32_4", m, lane)
    V128Load64Lane(m, lane) => vec_load_lane_term("I64_2", m, lane)
    V128Store8Lane(m, lane) =>
      vec_store_term(call("Store_lane", [con("I8_16"), uint_num(lane)]), m)
    V128Store16Lane(m, lane) =>
      vec_store_term(call("Store_lane", [con("I16_8"), uint_num(lane)]), m)
    V128Store32Lane(m, lane) =>
      vec_store_term(call("Store_lane", [con("I32_4"), uint_num(lane)]), m)
    V128Store64Lane(m, lane) =>
      vec_store_term(call("Store_lane", [con("I64_2"), uint_num(lane)]), m)
    I8x16Splat => call("Splat_vec", [call("Svi", [con("I8_16")])])
    I16x8Splat => call("Splat_vec", [call("Svi", [con("I16_8")])])
    I32x4Splat => call("Splat_vec", [call("Svi", [con("I32_4")])])
    I64x2Splat => call("Splat_vec", [call("Svi", [con("I64_2")])])
    F32x4Splat => call("Splat_vec", [call("Svf", [con("F32_4")])])
    F64x2Splat => call("Splat_vec", [call("Svf", [con("F64_2")])])
    I8x16ExtractLaneS(lane) =>
      call("Extract_vec", [call("Svi", [con("I8_16")]), con("S"), uint_num(lane)])
    I8x16ExtractLaneU(lane) =>
      call("Extract_vec", [call("Svi", [con("I8_16")]), con("U"), uint_num(lane)])
    I8x16ReplaceLane(lane) =>
      call("Replace_vec", [call("Svi", [con("I8_16")]), uint_num(lane)])
    I16x8ExtractLaneS(lane) =>
      call("Extract_vec", [
        call("Svi", [con("I16_8")]),
        con("S"),
        uint_num(lane),
      ])
    I16x8ExtractLaneU(lane) =>
      call("Extract_vec", [
        call("Svi", [con("I16_8")]),
        con("U"),
        uint_num(lane),
      ])
    I16x8ReplaceLane(lane) =>
      call("Replace_vec", [call("Svi", [con("I16_8")]), uint_num(lane)])
    I32x4ExtractLane(lane) =>
      call("Extract_vec", [
        call("Svi", [con("I32_4")]),
        con("U"),
        uint_num(lane),
      ])
    I32x4ReplaceLane(lane) =>
      call("Replace_vec", [call("Svi", [con("I32_4")]), uint_num(lane)])
    I64x2ExtractLane(lane) =>
      call("Extract_vec", [
        call("Svi", [con("I64_2")]),
        con("U"),
        uint_num(lane),
      ])
    I64x2ReplaceLane(lane) =>
      call("Replace_vec", [call("Svi", [con("I64_2")]), uint_num(lane)])
    F32x4ExtractLane(lane) =>
      call("Extract_vec", [
        call("Svf", [con("F32_4")]),
        con("U"),
        uint_num(lane),
      ])
    F32x4ReplaceLane(lane) =>
      call("Replace_vec", [call("Svf", [con("F32_4")]), uint_num(lane)])
    F64x2ExtractLane(lane) =>
      call("Extract_vec", [
        call("Svf", [con("F64_2")]),
        con("U"),
        uint_num(lane),
      ])
    F64x2ReplaceLane(lane) =>
      call("Replace_vec", [call("Svf", [con("F64_2")]), uint_num(lane)])
    I16x8ExtendLowI8x16U => call("Unop_vec", [con("I16x8_extend_low_i8x16_u")])
    I16x8ExtendHighI8x16U =>
      call("Unop_vec", [con("I16x8_extend_high_i8x16_u")])
    I16x8ExtaddPairwiseI8x16U =>
      call("Unop_vec", [con("I16x8_extadd_pairwise_i8x16_u")])
    I32x4ExtaddPairwiseI16x8U =>
      call("Unop_vec", [con("I32x4_extadd_pairwise_i16x8_u")])
    I16x8Add => call("Binop_vec", [con("I16x8_add")])
    I32x4Add => call("Binop_vec", [con("I32x4_add")])
    I32x4ExtmulLowI16x8U =>
      call("Binop_vec", [con("I32x4_extmul_low_i16x8_u")])
    I32x4ExtmulHighI16x8U =>
      call("Binop_vec", [con("I32x4_extmul_high_i16x8_u")])
  }
}

///|
/// Encode a single basic instruction directly as a HOL `b_e` term.
pub fn WasmInstr::to_term(self : WasmInstr) -> @kernel.Term raise {
  load()
  self.encode_term()
}

///|
/// Encode a sequence of basic instructions directly as a HOL `List[B_e]` term.
pub fn wasm_instrs_term(body : Array[WasmInstr]) -> @kernel.Term raise {
  load()
  encode_instrs_term(body)
}

///|
/// Encode the function's instruction body directly as a HOL `List[B_e]` term.
pub fn WasmFunc::code_term(self : WasmFunc) -> @kernel.Term raise {
  load()
  encode_instrs_term(self.body)
}

///|
/// Encode the function's type signature directly as a HOL `Tf(params, results)` term.
pub fn WasmFunc::signature_term(self : WasmFunc) -> @kernel.Term raise {
  load()
  call("Tf", [valtype_list_term(self.params), valtype_list_term(self.results)])
}

///|
/// Encode the function's declared non-parameter locals directly as a HOL
/// `List[Valtype]` term.
pub fn WasmFunc::locals_term(self : WasmFunc) -> @kernel.Term raise {
  load()
  valtype_list_term(self.locals)
}
