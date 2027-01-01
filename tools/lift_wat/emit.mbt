// Deterministic, `moon fmt`-clean MoonBit emitter for `@wasm.WasmFunc` bindings.

///|
fn sanitize_comment(s : String) -> String {
  s.replace_all(old="\r", new=" ").replace_all(old="\n", new=" ")
}

///|
fn emit_uint(n : UInt32) -> String {
  if n <= 2147483647U {
    n.to_string()
  } else {
    "\{n}U"
  }
}

///|
fn emit_valtype(vt : ValType) -> String {
  match vt {
    I32 => "I32"
    I64 => "I64"
    F32 => "F32"
    F64 => "F64"
    V128 => "V128"
    FuncRef => "FuncRef"
    ExternRef => "ExternRef"
  }
}

///|
fn emit_blocktype(bt : WasmBlockType) -> String {
  match bt {
    Empty => "Empty"
    Result(vt) => "Result(\{emit_valtype(vt)})"
    TypeIndex(idx) => "TypeIndex(\{emit_uint(idx)})"
  }
}

///|
fn emit_memarg(m : MemArg) -> String {
  "{ memidx: \{emit_uint(m.memidx)}, align_log2: \{emit_uint(m.align_log2)}, offset: \{emit_uint(m.offset)}, }"
}

///|
fn emit_valtypes_field(
  field_name : String,
  ts : Array[ValType],
  indent : String,
  out : Array[String],
) -> Unit {
  if ts.is_empty() {
    out.push("\{indent}\{field_name}: [],")
  } else {
    let items = ts.map(emit_valtype).join(", ")
    let one_line = "\{indent}\{field_name}: [\{items}],"
    if one_line.length() <= 80 {
      out.push(one_line)
    } else {
      out.push("\{indent}\{field_name}: [")
      for t in ts {
        out.push("\{indent}  \{emit_valtype(t)},")
      }
      out.push("\{indent}],")
    }
  }
}

///|
fn emit_v128_const(v : V128Bytes, indent : String, out : Array[String]) -> Unit {
  if v.is_zero() {
    out.push("\{indent}V128Const(@wasm.V128Bytes::zero()),")
  } else {
    let parts : Array[String] = []
    for i in 0..<16 {
      parts.push(v.bytes[i].to_int().to_string())
    }
    out.push("\{indent}V128Const(")
    out.push("\{indent}  @wasm.V128Bytes::i8x16(")
    out.push("\{indent}    \{parts.join(", ")},")
    out.push("\{indent}  ),")
    out.push("\{indent}),")
  }
}

///|
fn emit_instr(ins : WasmInstr, indent : String, out : Array[String]) -> Unit {
  match ins {
    Block(bt, body) => {
      let bts = emit_blocktype(bt)
      if body.is_empty() {
        out.push("\{indent}Block(\{bts}, []),")
      } else {
        out.push("\{indent}Block(\{bts}, [")
        for sub in body {
          emit_instr(sub, indent + "  ", out)
        }
        out.push("\{indent}]),")
      }
    }
    Loop(bt, body) => {
      let bts = emit_blocktype(bt)
      if body.is_empty() {
        out.push("\{indent}Loop(\{bts}, []),")
      } else {
        out.push("\{indent}Loop(\{bts}, [")
        for sub in body {
          emit_instr(sub, indent + "  ", out)
        }
        out.push("\{indent}]),")
      }
    }
    If(bt, then_, else_) => {
      let bts = emit_blocktype(bt)
      if then_.is_empty() && else_.is_empty() {
        out.push("\{indent}If(\{bts}, [], []),")
      } else {
        out.push("\{indent}If(")
        out.push("\{indent}  \{bts},")
        if then_.is_empty() {
          out.push("\{indent}  [],")
        } else {
          out.push("\{indent}  [")
          for sub in then_ {
            emit_instr(sub, indent + "    ", out)
          }
          out.push("\{indent}  ],")
        }
        if else_.is_empty() {
          out.push("\{indent}  [],")
        } else {
          out.push("\{indent}  [")
          for sub in else_ {
            emit_instr(sub, indent + "    ", out)
          }
          out.push("\{indent}  ],")
        }
        out.push("\{indent}),")
      }
    }
    V128Const(v) => emit_v128_const(v, indent, out)
    _ => out.push("\{indent}\{emit_flat_instr(ins)},")
  }
}

///|
fn emit_flat_instr(ins : WasmInstr) -> String {
  match ins {
    Unreachable => "Unreachable"
    Nop => "Nop"
    Drop => "Drop"
    Select => "Select"
    SelectTyped(vt) => "SelectTyped(\{emit_valtype(vt)})"
    Br(d) => "Br(\{emit_uint(d)})"
    BrIf(d) => "BrIf(\{emit_uint(d)})"
    BrTable(ts, def_t) => {
      let items = ts.map(emit_uint).join(", ")
      "BrTable([\{items}], \{emit_uint(def_t)})"
    }
    Return => "Return"
    LocalGet(i) => "LocalGet(\{emit_uint(i)})"
    LocalSet(i) => "LocalSet(\{emit_uint(i)})"
    LocalTee(i) => "LocalTee(\{emit_uint(i)})"
    RefNullFunc => "RefNullFunc"
    RefNullExtern => "RefNullExtern"
    RefIsNull => "RefIsNull"
    I32Load(m) => "I32Load(\{emit_memarg(m)})"
    I64Load(m) => "I64Load(\{emit_memarg(m)})"
    F32Load(m) => "F32Load(\{emit_memarg(m)})"
    F64Load(m) => "F64Load(\{emit_memarg(m)})"
    I32Load8S(m) => "I32Load8S(\{emit_memarg(m)})"
    I32Load8U(m) => "I32Load8U(\{emit_memarg(m)})"
    I32Load16S(m) => "I32Load16S(\{emit_memarg(m)})"
    I32Load16U(m) => "I32Load16U(\{emit_memarg(m)})"
    I64Load8S(m) => "I64Load8S(\{emit_memarg(m)})"
    I64Load8U(m) => "I64Load8U(\{emit_memarg(m)})"
    I64Load16S(m) => "I64Load16S(\{emit_memarg(m)})"
    I64Load16U(m) => "I64Load16U(\{emit_memarg(m)})"
    I64Load32S(m) => "I64Load32S(\{emit_memarg(m)})"
    I64Load32U(m) => "I64Load32U(\{emit_memarg(m)})"
    I32Store(m) => "I32Store(\{emit_memarg(m)})"
    I64Store(m) => "I64Store(\{emit_memarg(m)})"
    F32Store(m) => "F32Store(\{emit_memarg(m)})"
    F64Store(m) => "F64Store(\{emit_memarg(m)})"
    I32Store8(m) => "I32Store8(\{emit_memarg(m)})"
    I32Store16(m) => "I32Store16(\{emit_memarg(m)})"
    I64Store8(m) => "I64Store8(\{emit_memarg(m)})"
    I64Store16(m) => "I64Store16(\{emit_memarg(m)})"
    I64Store32(m) => "I64Store32(\{emit_memarg(m)})"
    MemorySize(m) => "MemorySize(\{emit_uint(m)})"
    MemoryGrow(m) => "MemoryGrow(\{emit_uint(m)})"
    MemoryFill(m) => "MemoryFill(\{emit_uint(m)})"
    MemoryCopy(dst_mem~, src_mem~) =>
      "MemoryCopy(dst_mem=\{emit_uint(dst_mem)}, src_mem=\{emit_uint(src_mem)})"
    I32Const(n) => "I32Const(\{emit_uint(n)})"
    I64Const(n) => "I64Const(\{n}UL)"
    F32Const(n) => "F32Const(\{emit_uint(n)})"
    F64Const(n) => "F64Const(\{n}UL)"
    I32Eqz => "I32Eqz"
    I32Eq => "I32Eq"
    I32Ne => "I32Ne"
    I32LtS => "I32LtS"
    I32LtU => "I32LtU"
    I32GtS => "I32GtS"
    I32GtU => "I32GtU"
    I32LeS => "I32LeS"
    I32LeU => "I32LeU"
    I32GeS => "I32GeS"
    I32GeU => "I32GeU"
    I64Eqz => "I64Eqz"
    I64Eq => "I64Eq"
    I64Ne => "I64Ne"
    I64LtS => "I64LtS"
    I64LtU => "I64LtU"
    I64GtS => "I64GtS"
    I64GtU => "I64GtU"
    I64LeS => "I64LeS"
    I64LeU => "I64LeU"
    I64GeS => "I64GeS"
    I64GeU => "I64GeU"
    F32Eq => "F32Eq"
    F32Ne => "F32Ne"
    F32Lt => "F32Lt"
    F32Gt => "F32Gt"
    F32Le => "F32Le"
    F32Ge => "F32Ge"
    F64Eq => "F64Eq"
    F64Ne => "F64Ne"
    F64Lt => "F64Lt"
    F64Gt => "F64Gt"
    F64Le => "F64Le"
    F64Ge => "F64Ge"
    I32Clz => "I32Clz"
    I32Ctz => "I32Ctz"
    I32Popcnt => "I32Popcnt"
    I32Add => "I32Add"
    I32Sub => "I32Sub"
    I32Mul => "I32Mul"
    I32DivS => "I32DivS"
    I32DivU => "I32DivU"
    I32RemS => "I32RemS"
    I32RemU => "I32RemU"
    I32And => "I32And"
    I32Or => "I32Or"
    I32Xor => "I32Xor"
    I32Shl => "I32Shl"
    I32ShrS => "I32ShrS"
    I32ShrU => "I32ShrU"
    I32Rotl => "I32Rotl"
    I32Rotr => "I32Rotr"
    I64Clz => "I64Clz"
    I64Ctz => "I64Ctz"
    I64Popcnt => "I64Popcnt"
    I64Add => "I64Add"
    I64Sub => "I64Sub"
    I64Mul => "I64Mul"
    I64DivS => "I64DivS"
    I64DivU => "I64DivU"
    I64RemS => "I64RemS"
    I64RemU => "I64RemU"
    I64And => "I64And"
    I64Or => "I64Or"
    I64Xor => "I64Xor"
    I64Shl => "I64Shl"
    I64ShrS => "I64ShrS"
    I64ShrU => "I64ShrU"
    I64Rotl => "I64Rotl"
    I64Rotr => "I64Rotr"
    F32Abs => "F32Abs"
    F32Neg => "F32Neg"
    F32Ceil => "F32Ceil"
    F32Floor => "F32Floor"
    F32Trunc => "F32Trunc"
    F32Nearest => "F32Nearest"
    F32Sqrt => "F32Sqrt"
    F32Add => "F32Add"
    F32Sub => "F32Sub"
    F32Mul => "F32Mul"
    F32Div => "F32Div"
    F32Min => "F32Min"
    F32Max => "F32Max"
    F32Copysign => "F32Copysign"
    F64Abs => "F64Abs"
    F64Neg => "F64Neg"
    F64Ceil => "F64Ceil"
    F64Floor => "F64Floor"
    F64Trunc => "F64Trunc"
    F64Nearest => "F64Nearest"
    F64Sqrt => "F64Sqrt"
    F64Add => "F64Add"
    F64Sub => "F64Sub"
    F64Mul => "F64Mul"
    F64Div => "F64Div"
    F64Min => "F64Min"
    F64Max => "F64Max"
    F64Copysign => "F64Copysign"
    I32WrapI64 => "I32WrapI64"
    I32TruncF32S => "I32TruncF32S"
    I32TruncF32U => "I32TruncF32U"
    I32TruncF64S => "I32TruncF64S"
    I32TruncF64U => "I32TruncF64U"
    I64ExtendI32S => "I64ExtendI32S"
    I64ExtendI32U => "I64ExtendI32U"
    I64TruncF32S => "I64TruncF32S"
    I64TruncF32U => "I64TruncF32U"
    I64TruncF64S => "I64TruncF64S"
    I64TruncF64U => "I64TruncF64U"
    F32ConvertI32S => "F32ConvertI32S"
    F32ConvertI32U => "F32ConvertI32U"
    F32ConvertI64S => "F32ConvertI64S"
    F32ConvertI64U => "F32ConvertI64U"
    F32DemoteF64 => "F32DemoteF64"
    F64ConvertI32S => "F64ConvertI32S"
    F64ConvertI32U => "F64ConvertI32U"
    F64ConvertI64S => "F64ConvertI64S"
    F64ConvertI64U => "F64ConvertI64U"
    F64PromoteF32 => "F64PromoteF32"
    I32ReinterpretF32 => "I32ReinterpretF32"
    I64ReinterpretF64 => "I64ReinterpretF64"
    F32ReinterpretI32 => "F32ReinterpretI32"
    F64ReinterpretI64 => "F64ReinterpretI64"
    I32Extend8S => "I32Extend8S"
    I32Extend16S => "I32Extend16S"
    I64Extend8S => "I64Extend8S"
    I64Extend16S => "I64Extend16S"
    I64Extend32S => "I64Extend32S"
    I32TruncSatF32S => "I32TruncSatF32S"
    I32TruncSatF32U => "I32TruncSatF32U"
    I32TruncSatF64S => "I32TruncSatF64S"
    I32TruncSatF64U => "I32TruncSatF64U"
    I64TruncSatF32S => "I64TruncSatF32S"
    I64TruncSatF32U => "I64TruncSatF32U"
    I64TruncSatF64S => "I64TruncSatF64S"
    I64TruncSatF64U => "I64TruncSatF64U"
    V128Load(m) => "V128Load(\{emit_memarg(m)})"
    V128Load8x8S(m) => "V128Load8x8S(\{emit_memarg(m)})"
    V128Load8x8U(m) => "V128Load8x8U(\{emit_memarg(m)})"
    V128Load16x4S(m) => "V128Load16x4S(\{emit_memarg(m)})"
    V128Load16x4U(m) => "V128Load16x4U(\{emit_memarg(m)})"
    V128Load32x2S(m) => "V128Load32x2S(\{emit_memarg(m)})"
    V128Load32x2U(m) => "V128Load32x2U(\{emit_memarg(m)})"
    V128Load8Splat(m) => "V128Load8Splat(\{emit_memarg(m)})"
    V128Load16Splat(m) => "V128Load16Splat(\{emit_memarg(m)})"
    V128Load32Splat(m) => "V128Load32Splat(\{emit_memarg(m)})"
    V128Load64Splat(m) => "V128Load64Splat(\{emit_memarg(m)})"
    V128Load32Zero(m) => "V128Load32Zero(\{emit_memarg(m)})"
    V128Load64Zero(m) => "V128Load64Zero(\{emit_memarg(m)})"
    V128Store(m) => "V128Store(\{emit_memarg(m)})"
    V128Load8Lane(m, l) => "V128Load8Lane(\{emit_memarg(m)}, \{emit_uint(l)})"
    V128Load16Lane(m, l) => "V128Load16Lane(\{emit_memarg(m)}, \{emit_uint(l)})"
    V128Load32Lane(m, l) => "V128Load32Lane(\{emit_memarg(m)}, \{emit_uint(l)})"
    V128Load64Lane(m, l) => "V128Load64Lane(\{emit_memarg(m)}, \{emit_uint(l)})"
    V128Store8Lane(m, l) => "V128Store8Lane(\{emit_memarg(m)}, \{emit_uint(l)})"
    V128Store16Lane(m, l) =>
      "V128Store16Lane(\{emit_memarg(m)}, \{emit_uint(l)})"
    V128Store32Lane(m, l) =>
      "V128Store32Lane(\{emit_memarg(m)}, \{emit_uint(l)})"
    V128Store64Lane(m, l) =>
      "V128Store64Lane(\{emit_memarg(m)}, \{emit_uint(l)})"
    I8x16Splat => "I8x16Splat"
    I16x8Splat => "I16x8Splat"
    I32x4Splat => "I32x4Splat"
    I64x2Splat => "I64x2Splat"
    F32x4Splat => "F32x4Splat"
    F64x2Splat => "F64x2Splat"
    I8x16ExtractLaneS(l) => "I8x16ExtractLaneS(\{emit_uint(l)})"
    I8x16ExtractLaneU(l) => "I8x16ExtractLaneU(\{emit_uint(l)})"
    I8x16ReplaceLane(l) => "I8x16ReplaceLane(\{emit_uint(l)})"
    I16x8ExtractLaneS(l) => "I16x8ExtractLaneS(\{emit_uint(l)})"
    I16x8ExtractLaneU(l) => "I16x8ExtractLaneU(\{emit_uint(l)})"
    I16x8ReplaceLane(l) => "I16x8ReplaceLane(\{emit_uint(l)})"
    I32x4ExtractLane(l) => "I32x4ExtractLane(\{emit_uint(l)})"
    I32x4ReplaceLane(l) => "I32x4ReplaceLane(\{emit_uint(l)})"
    I64x2ExtractLane(l) => "I64x2ExtractLane(\{emit_uint(l)})"
    I64x2ReplaceLane(l) => "I64x2ReplaceLane(\{emit_uint(l)})"
    F32x4ExtractLane(l) => "F32x4ExtractLane(\{emit_uint(l)})"
    F32x4ReplaceLane(l) => "F32x4ReplaceLane(\{emit_uint(l)})"
    F64x2ExtractLane(l) => "F64x2ExtractLane(\{emit_uint(l)})"
    F64x2ReplaceLane(l) => "F64x2ReplaceLane(\{emit_uint(l)})"
    I16x8ExtendLowI8x16U => "I16x8ExtendLowI8x16U"
    I16x8ExtendHighI8x16U => "I16x8ExtendHighI8x16U"
    I16x8ExtaddPairwiseI8x16U => "I16x8ExtaddPairwiseI8x16U"
    I32x4ExtaddPairwiseI16x8U => "I32x4ExtaddPairwiseI16x8U"
    I16x8Add => "I16x8Add"
    I32x4Add => "I32x4Add"
    I32x4ExtmulLowI16x8U => "I32x4ExtmulLowI16x8U"
    I32x4ExtmulHighI16x8U => "I32x4ExtmulHighI16x8U"
    Block(_, _) | Loop(_, _) | If(_, _, _) | V128Const(_) => ""
  }
}

///|
fn format_abi_summary(f : LiftedWatFunc) -> String {
  let ps = f.params.map(p => {
    let tag = match p.ownership {
      Scalar => "scalar"
      Borrow => "#borrow"
      Owned => "#owned"
    }
    "\{p.name} : \{p.mbt_ty} [\{tag}]"
  })
  "(\{ps.join(", ")}) -> \{f.return_mbt_ty}"
}

///|
fn emit_moonbit(
  funcs : Array[LiftedWatFunc],
  is_private~ : Bool = false,
) -> String {
  let vis = if is_private { "" } else { "pub " }
  let lines : Array[String] = [
    "// Generated by `tools/lift_wat` — DO NOT EDIT.",
  ]
  for f in funcs {
    lines.push("")
    lines.push("///|")
    lines.push(
      "// Source: \{sanitize_comment(f.source_label)} :: \{sanitize_comment(f.fn_name)}",
    )
    lines.push("// ABI: \{sanitize_comment(format_abi_summary(f))}")
    lines.push("\{vis}let \{f.binding_name} : @wasm.WasmFunc = {")
    emit_valtypes_field("params", f.func.params, "  ", lines)
    emit_valtypes_field("results", f.func.results, "  ", lines)
    emit_valtypes_field("locals", f.func.locals, "  ", lines)
    if f.func.body.is_empty() {
      lines.push("  body: [],")
    } else {
      lines.push("  body: [")
      for ins in f.func.body {
        emit_instr(ins, "    ", lines)
      }
      lines.push("  ],")
    }
    lines.push("}")
  }
  lines.push("")
  lines.join("\n")
}
