// Independent structural round-trip decoder and equivalence tests for
// `@wasm.WasmFunc`. The HOL term decoder below inspects raw HOL combinations
// directly without sharing any tables or helpers with `wasm/func.mbt`.

///|
fn comb_head_args(t : @kernel.Term) -> (String, Array[@kernel.Term]) raise {
  let (h, args) = @basics.strip_comb(t)
  let (name, _) = @kernel.dest_const(h)
  (name, args.to_array())
}

///|
fn decode_uint(t : @kernel.Term) -> UInt raise {
  @string.parse_uint(@basics.dest_numeral(t).to_string())
}

///|
fn decode_word_bigint(t : @kernel.Term) -> BigInt raise {
  guard comb_head_args(t) is ("word", [n]) else {
    raise Failure("expected word(n)")
  }
  @string.parse_bigint(@basics.dest_numeral(n).to_string())
}

///|
fn decode_valtype(t : @kernel.Term) -> @wasm.ValType raise {
  match comb_head_args(t) {
    ("T_num", [inner]) =>
      match comb_head_args(inner) {
        ("T_i32", []) => I32
        ("T_i64", []) => I64
        ("T_f32", []) => F32
        ("T_f64", []) => F64
        (other, _) => raise Failure("unexpected t_num " + other)
      }
    ("T_vec", [inner]) =>
      match comb_head_args(inner) {
        ("T_v128", []) => V128
        (other, _) => raise Failure("unexpected t_vec " + other)
      }
    ("T_ref", [inner]) =>
      match comb_head_args(inner) {
        ("T_func_ref", []) => FuncRef
        ("T_ext_ref", []) => ExternRef
        (other, _) => raise Failure("unexpected t_ref " + other)
      }
    (other, _) => raise Failure("unexpected valtype " + other)
  }
}

///|
fn decode_valtypes(t : @kernel.Term) -> Array[@wasm.ValType] raise {
  let out : Array[@wasm.ValType] = []
  for item in @basics.dest_list(t) {
    out.push(decode_valtype(item))
  }
  out
}

///|
fn decode_signature(
  t : @kernel.Term,
) -> (Array[@wasm.ValType], Array[@wasm.ValType]) raise {
  guard comb_head_args(t) is ("Tf", [dom, ran]) else {
    raise Failure("expected Tf(dom, ran)")
  }
  (decode_valtypes(dom), decode_valtypes(ran))
}

///|
fn decode_blocktype(t : @kernel.Term) -> @wasm.WasmBlockType raise {
  match comb_head_args(t) {
    ("Tbv", [opt]) =>
      match comb_head_args(opt) {
        ("NONE", []) => Empty
        ("SOME", [vt]) => Result(decode_valtype(vt))
        (other, _) => raise Failure("unexpected option in Tbv: " + other)
      }
    ("Tbf", [idx]) => TypeIndex(decode_uint(idx))
    (other, _) => raise Failure("unexpected tb: " + other)
  }
}

///|
fn decode_memarg(a : @kernel.Term, off : @kernel.Term) -> @wasm.MemArg raise {
  { memidx: 0, align_log2: decode_uint(a), offset: decode_uint(off) }
}

///|
fn decode_v128(v_vec : @kernel.Term) -> @wasm.V128Bytes raise {
  guard comb_head_args(v_vec) is ("ConstVec128", [v]) &&
    comb_head_args(v) is ("mk_v128", [w]) else {
    raise Failure("expected ConstVec128(mk_v128(word(n)))")
  }
  let bits = decode_word_bigint(w)
  guard bits >= 0N && bits.bit_length() <= 128 else {
    raise Failure("v128 bits out of 128-bit range")
  }
  let bytes : Array[Byte] = []
  for i in 0..<16 {
    let byte_val = ((bits >> (8 * i)) & 255N).to_int().to_byte()
    bytes.push(byte_val)
  }
  @wasm.V128Bytes::from_array(bytes)
}

///|
fn decode_instrs(code : @kernel.Term) -> Array[@wasm.WasmInstr] raise {
  let out : Array[@wasm.WasmInstr] = []
  for item in @basics.dest_list(code) {
    out.push(decode_instr(item))
  }
  out
}

///|
fn decode_instr(t : @kernel.Term) -> @wasm.WasmInstr raise {
  match comb_head_args(t) {
    ("Unreachable", []) => Unreachable
    ("Nop", []) => Nop
    ("Drop", []) => Drop
    ("Select", [opt]) =>
      match comb_head_args(opt) {
        ("NONE", []) => Select
        ("SOME", [vt]) => SelectTyped(decode_valtype(vt))
        (other, _) => raise Failure("unexpected Select arg: " + other)
      }
    ("Block", [bt, body]) => Block(decode_blocktype(bt), decode_instrs(body))
    ("Loop", [bt, body]) => Loop(decode_blocktype(bt), decode_instrs(body))
    ("If", [bt, then_, else_]) =>
      If(decode_blocktype(bt), decode_instrs(then_), decode_instrs(else_))
    ("Br", [d]) => Br(decode_uint(d))
    ("Br_if", [d]) => BrIf(decode_uint(d))
    ("Br_table", [targets, def_target]) => {
      let ts : Array[UInt] = []
      for item in @basics.dest_list(targets) {
        ts.push(decode_uint(item))
      }
      BrTable(ts, decode_uint(def_target))
    }
    ("Return", []) => Return
    ("Call", [idx]) => Call(decode_uint(idx))
    ("Call_indirect", [tab, ty]) =>
      CallIndirect(table_idx=decode_uint(tab), type_idx=decode_uint(ty))
    ("Local_get", [idx]) => LocalGet(decode_uint(idx))
    ("Local_set", [idx]) => LocalSet(decode_uint(idx))
    ("Local_tee", [idx]) => LocalTee(decode_uint(idx))
    ("Global_get", [idx]) => GlobalGet(decode_uint(idx))
    ("Global_set", [idx]) => GlobalSet(decode_uint(idx))
    ("Table_get", [idx]) => TableGet(decode_uint(idx))
    ("Table_set", [idx]) => TableSet(decode_uint(idx))
    ("Table_size", [idx]) => TableSize(decode_uint(idx))
    ("Table_grow", [idx]) => TableGrow(decode_uint(idx))
    ("Table_fill", [idx]) => TableFill(decode_uint(idx))
    ("Table_copy", [dst, src]) =>
      TableCopy(dst_table=decode_uint(dst), src_table=decode_uint(src))
    ("Table_init", [tab, elem]) =>
      TableInit(table_idx=decode_uint(tab), elem_idx=decode_uint(elem))
    ("Elem_drop", [idx]) => ElemDrop(decode_uint(idx))
    ("Ref_null", [rt]) =>
      match comb_head_args(rt) {
        ("T_func_ref", []) => RefNullFunc
        ("T_ext_ref", []) => RefNullExtern
        (other, _) => raise Failure("unexpected t_ref: " + other)
      }
    ("Ref_is_null", []) => RefIsNull
    ("Ref_func", [idx]) => RefFunc(decode_uint(idx))
    ("Memory_size", []) => MemorySize(0)
    ("Memory_grow", []) => MemoryGrow(0)
    ("Memory_fill", []) => MemoryFill(0)
    ("Memory_copy", []) => MemoryCopy(dst_mem=0, src_mem=0)
    ("Memory_init", [idx]) => MemoryInit(memidx=0, data_idx=decode_uint(idx))
    ("Data_drop", [idx]) => DataDrop(decode_uint(idx))
    ("Load", [ty, pk_opt, a, off]) => {
      let m = decode_memarg(a, off)
      let tn = comb_head_args(ty).0
      match comb_head_args(pk_opt) {
        ("NONE", []) =>
          match tn {
            "T_i32" => I32Load(m)
            "T_i64" => I64Load(m)
            "T_f32" => F32Load(m)
            "T_f64" => F64Load(m)
            _ => raise Failure("unexpected Load type: " + tn)
          }
        ("SOME", [pair]) => {
          let (tp, sx) = @pair.dest_pair(pair)
          match (tn, comb_head_args(tp).0, comb_head_args(sx).0) {
            ("T_i32", "Tp_i8", "S") => I32Load8S(m)
            ("T_i32", "Tp_i8", "U") => I32Load8U(m)
            ("T_i32", "Tp_i16", "S") => I32Load16S(m)
            ("T_i32", "Tp_i16", "U") => I32Load16U(m)
            ("T_i64", "Tp_i8", "S") => I64Load8S(m)
            ("T_i64", "Tp_i8", "U") => I64Load8U(m)
            ("T_i64", "Tp_i16", "S") => I64Load16S(m)
            ("T_i64", "Tp_i16", "U") => I64Load16U(m)
            ("T_i64", "Tp_i32", "S") => I64Load32S(m)
            ("T_i64", "Tp_i32", "U") => I64Load32U(m)
            _ => raise Failure("unexpected packed Load")
          }
        }
        _ => raise Failure("malformed Load option")
      }
    }
    ("Store", [ty, pk_opt, a, off]) => {
      let m = decode_memarg(a, off)
      let tn = comb_head_args(ty).0
      match comb_head_args(pk_opt) {
        ("NONE", []) =>
          match tn {
            "T_i32" => I32Store(m)
            "T_i64" => I64Store(m)
            "T_f32" => F32Store(m)
            "T_f64" => F64Store(m)
            _ => raise Failure("unexpected Store type: " + tn)
          }
        ("SOME", [tp]) =>
          match (tn, comb_head_args(tp).0) {
            ("T_i32", "Tp_i8") => I32Store8(m)
            ("T_i32", "Tp_i16") => I32Store16(m)
            ("T_i64", "Tp_i8") => I64Store8(m)
            ("T_i64", "Tp_i16") => I64Store16(m)
            ("T_i64", "Tp_i32") => I64Store32(m)
            _ => raise Failure("unexpected packed Store")
          }
        _ => raise Failure("malformed Store option")
      }
    }
    ("EConstNum", [vn]) =>
      match comb_head_args(vn) {
        ("ConstInt32", [w]) =>
          I32Const(@string.parse_uint(decode_word_bigint(w).to_string()))
        ("ConstInt64", [w]) =>
          I64Const(@string.parse_uint64(decode_word_bigint(w).to_string()))
        ("ConstFloat32", [f]) => {
          guard comb_head_args(f) is ("mk_f32", [w]) else {
            raise Failure("expected mk_f32")
          }
          F32Const(@string.parse_uint(decode_word_bigint(w).to_string()))
        }
        ("ConstFloat64", [f]) => {
          guard comb_head_args(f) is ("mk_f64", [w]) else {
            raise Failure("expected mk_f64")
          }
          F64Const(@string.parse_uint64(decode_word_bigint(w).to_string()))
        }
        (other, _) => raise Failure("unexpected v_num: " + other)
      }
    ("EConstVec", [vv]) => V128Const(decode_v128(vv))
    ("Testop", [ty, op]) =>
      match (comb_head_args(ty).0, comb_head_args(op).0) {
        ("T_i32", "Eqz") => I32Eqz
        ("T_i64", "Eqz") => I64Eqz
        _ => raise Failure("unexpected Testop")
      }
    ("Relop", [ty, rop]) => {
      let tn = comb_head_args(ty).0
      match comb_head_args(rop) {
        ("Relop_i", [iop]) =>
          match (tn, comb_head_args(iop)) {
            ("T_i32", ("Eq", [])) => I32Eq
            ("T_i32", ("Ne", [])) => I32Ne
            ("T_i32", ("Lt", [sx])) =>
              if comb_head_args(sx).0 == "S" { I32LtS } else { I32LtU }
            ("T_i32", ("Gt", [sx])) =>
              if comb_head_args(sx).0 == "S" { I32GtS } else { I32GtU }
            ("T_i32", ("Le", [sx])) =>
              if comb_head_args(sx).0 == "S" { I32LeS } else { I32LeU }
            ("T_i32", ("Ge", [sx])) =>
              if comb_head_args(sx).0 == "S" { I32GeS } else { I32GeU }
            ("T_i64", ("Eq", [])) => I64Eq
            ("T_i64", ("Ne", [])) => I64Ne
            ("T_i64", ("Lt", [sx])) =>
              if comb_head_args(sx).0 == "S" { I64LtS } else { I64LtU }
            ("T_i64", ("Gt", [sx])) =>
              if comb_head_args(sx).0 == "S" { I64GtS } else { I64GtU }
            ("T_i64", ("Le", [sx])) =>
              if comb_head_args(sx).0 == "S" { I64LeS } else { I64LeU }
            ("T_i64", ("Ge", [sx])) =>
              if comb_head_args(sx).0 == "S" { I64GeS } else { I64GeU }
            _ => raise Failure("unexpected integer Relop")
          }
        ("Relop_f", [fop]) =>
          match (tn, comb_head_args(fop).0) {
            ("T_f32", "Eqf") => F32Eq
            ("T_f32", "Nef") => F32Ne
            ("T_f32", "Ltf") => F32Lt
            ("T_f32", "Gtf") => F32Gt
            ("T_f32", "Lef") => F32Le
            ("T_f32", "Gef") => F32Ge
            ("T_f64", "Eqf") => F64Eq
            ("T_f64", "Nef") => F64Ne
            ("T_f64", "Ltf") => F64Lt
            ("T_f64", "Gtf") => F64Gt
            ("T_f64", "Lef") => F64Le
            ("T_f64", "Gef") => F64Ge
            _ => raise Failure("unexpected float Relop")
          }
        _ => raise Failure("unexpected Relop")
      }
    }
    ("Unop", [ty, uop]) => {
      let tn = comb_head_args(ty).0
      match comb_head_args(uop) {
        ("Unop_i", [iop]) =>
          match (tn, comb_head_args(iop).0) {
            ("T_i32", "Clz") => I32Clz
            ("T_i32", "Ctz") => I32Ctz
            ("T_i32", "Popcnt") => I32Popcnt
            ("T_i64", "Clz") => I64Clz
            ("T_i64", "Ctz") => I64Ctz
            ("T_i64", "Popcnt") => I64Popcnt
            _ => raise Failure("unexpected Unop_i")
          }
        ("Unop_f", [fop]) =>
          match (tn, comb_head_args(fop).0) {
            ("T_f32", "Abs") => F32Abs
            ("T_f32", "Neg") => F32Neg
            ("T_f32", "Ceil") => F32Ceil
            ("T_f32", "Floor") => F32Floor
            ("T_f32", "Trunc") => F32Trunc
            ("T_f32", "Nearest") => F32Nearest
            ("T_f32", "Sqrt") => F32Sqrt
            ("T_f64", "Abs") => F64Abs
            ("T_f64", "Neg") => F64Neg
            ("T_f64", "Ceil") => F64Ceil
            ("T_f64", "Floor") => F64Floor
            ("T_f64", "Trunc") => F64Trunc
            ("T_f64", "Nearest") => F64Nearest
            ("T_f64", "Sqrt") => F64Sqrt
            _ => raise Failure("unexpected Unop_f")
          }
        ("Extend_s", [tp]) =>
          match (tn, comb_head_args(tp).0) {
            ("T_i32", "Tp_i8") => I32Extend8S
            ("T_i32", "Tp_i16") => I32Extend16S
            ("T_i64", "Tp_i8") => I64Extend8S
            ("T_i64", "Tp_i16") => I64Extend16S
            ("T_i64", "Tp_i32") => I64Extend32S
            _ => raise Failure("unexpected Extend_s")
          }
        _ => raise Failure("unexpected Unop")
      }
    }
    ("Binop", [ty, bop]) => {
      let tn = comb_head_args(ty).0
      match comb_head_args(bop) {
        ("Binop_i", [iop]) =>
          match (tn, comb_head_args(iop)) {
            ("T_i32", ("Add", [])) => I32Add
            ("T_i32", ("Sub", [])) => I32Sub
            ("T_i32", ("Mul", [])) => I32Mul
            ("T_i32", ("Div", [sx])) =>
              if comb_head_args(sx).0 == "S" { I32DivS } else { I32DivU }
            ("T_i32", ("Rem", [sx])) =>
              if comb_head_args(sx).0 == "S" { I32RemS } else { I32RemU }
            ("T_i32", ("And", [])) => I32And
            ("T_i32", ("Or", [])) => I32Or
            ("T_i32", ("Xor", [])) => I32Xor
            ("T_i32", ("Shl", [])) => I32Shl
            ("T_i32", ("Shr", [sx])) =>
              if comb_head_args(sx).0 == "S" { I32ShrS } else { I32ShrU }
            ("T_i32", ("Rotl", [])) => I32Rotl
            ("T_i32", ("Rotr", [])) => I32Rotr
            ("T_i64", ("Add", [])) => I64Add
            ("T_i64", ("Sub", [])) => I64Sub
            ("T_i64", ("Mul", [])) => I64Mul
            ("T_i64", ("Div", [sx])) =>
              if comb_head_args(sx).0 == "S" { I64DivS } else { I64DivU }
            ("T_i64", ("Rem", [sx])) =>
              if comb_head_args(sx).0 == "S" { I64RemS } else { I64RemU }
            ("T_i64", ("And", [])) => I64And
            ("T_i64", ("Or", [])) => I64Or
            ("T_i64", ("Xor", [])) => I64Xor
            ("T_i64", ("Shl", [])) => I64Shl
            ("T_i64", ("Shr", [sx])) =>
              if comb_head_args(sx).0 == "S" { I64ShrS } else { I64ShrU }
            ("T_i64", ("Rotl", [])) => I64Rotl
            ("T_i64", ("Rotr", [])) => I64Rotr
            _ => raise Failure("unexpected Binop_i")
          }
        ("Binop_f", [fop]) =>
          match (tn, comb_head_args(fop).0) {
            ("T_f32", "Addf") => F32Add
            ("T_f32", "Subf") => F32Sub
            ("T_f32", "Mulf") => F32Mul
            ("T_f32", "Divf") => F32Div
            ("T_f32", "Min") => F32Min
            ("T_f32", "Max") => F32Max
            ("T_f32", "Copysign") => F32Copysign
            ("T_f64", "Addf") => F64Add
            ("T_f64", "Subf") => F64Sub
            ("T_f64", "Mulf") => F64Mul
            ("T_f64", "Divf") => F64Div
            ("T_f64", "Min") => F64Min
            ("T_f64", "Max") => F64Max
            ("T_f64", "Copysign") => F64Copysign
            _ => raise Failure("unexpected Binop_f")
          }
        _ => raise Failure("unexpected Binop")
      }
    }
    ("Cvtop", [dst, kind, src, opt]) => {
      let d = comb_head_args(dst).0
      let k = comb_head_args(kind).0
      let s = comb_head_args(src).0
      match (k, comb_head_args(opt)) {
        ("Reinterpret", ("NONE", [])) =>
          match (d, s) {
            ("T_i32", "T_f32") => I32ReinterpretF32
            ("T_i64", "T_f64") => I64ReinterpretF64
            ("T_f32", "T_i32") => F32ReinterpretI32
            ("T_f64", "T_i64") => F64ReinterpretI64
            _ => raise Failure("unexpected Reinterpret")
          }
        ("Convert", ("NONE", [])) =>
          match (d, s) {
            ("T_i32", "T_i64") => I32WrapI64
            ("T_f32", "T_f64") => F32DemoteF64
            ("T_f64", "T_f32") => F64PromoteF32
            _ => raise Failure("unexpected NONE Convert")
          }
        ("Convert", ("SOME", [pair])) => {
          let (sat, sx) = @pair.dest_pair(pair)
          match (d, s, comb_head_args(sat).0, comb_head_args(sx).0) {
            ("T_i32", "T_f32", "Nonsat", "S") => I32TruncF32S
            ("T_i32", "T_f32", "Nonsat", "U") => I32TruncF32U
            ("T_i32", "T_f64", "Nonsat", "S") => I32TruncF64S
            ("T_i32", "T_f64", "Nonsat", "U") => I32TruncF64U
            ("T_i64", "T_i32", "Nonsat", "S") => I64ExtendI32S
            ("T_i64", "T_i32", "Nonsat", "U") => I64ExtendI32U
            ("T_i64", "T_f32", "Nonsat", "S") => I64TruncF32S
            ("T_i64", "T_f32", "Nonsat", "U") => I64TruncF32U
            ("T_i64", "T_f64", "Nonsat", "S") => I64TruncF64S
            ("T_i64", "T_f64", "Nonsat", "U") => I64TruncF64U
            ("T_f32", "T_i32", "Nonsat", "S") => F32ConvertI32S
            ("T_f32", "T_i32", "Nonsat", "U") => F32ConvertI32U
            ("T_f32", "T_i64", "Nonsat", "S") => F32ConvertI64S
            ("T_f32", "T_i64", "Nonsat", "U") => F32ConvertI64U
            ("T_f64", "T_i32", "Nonsat", "S") => F64ConvertI32S
            ("T_f64", "T_i32", "Nonsat", "U") => F64ConvertI32U
            ("T_f64", "T_i64", "Nonsat", "S") => F64ConvertI64S
            ("T_f64", "T_i64", "Nonsat", "U") => F64ConvertI64U
            ("T_i32", "T_f32", "Sat", "S") => I32TruncSatF32S
            ("T_i32", "T_f32", "Sat", "U") => I32TruncSatF32U
            ("T_i32", "T_f64", "Sat", "S") => I32TruncSatF64S
            ("T_i32", "T_f64", "Sat", "U") => I32TruncSatF64U
            ("T_i64", "T_f32", "Sat", "S") => I64TruncSatF32S
            ("T_i64", "T_f32", "Sat", "U") => I64TruncSatF32U
            ("T_i64", "T_f64", "Sat", "S") => I64TruncSatF64S
            ("T_i64", "T_f64", "Sat", "U") => I64TruncSatF64U
            _ => raise Failure("unexpected SOME Convert")
          }
        }
        _ => raise Failure("unexpected Cvtop")
      }
    }
    ("Load_vec", [op, a, off]) => {
      let m = decode_memarg(a, off)
      match comb_head_args(op) {
        ("Load_128", []) => V128Load(m)
        ("Load_32_zero", []) => V128Load32Zero(m)
        ("Load_64_zero", []) => V128Load64Zero(m)
        ("Load_splat", [svi]) =>
          match comb_head_args(svi).0 {
            "I8_16" => V128Load8Splat(m)
            "I16_8" => V128Load16Splat(m)
            "I32_4" => V128Load32Splat(m)
            "I64_2" => V128Load64Splat(m)
            other => raise Failure("unexpected Load_splat shape: " + other)
          }
        ("Load_packed_vec", [tp, sx]) =>
          match (comb_head_args(tp).0, comb_head_args(sx).0) {
            ("Tp_v8_8", "S") => V128Load8x8S(m)
            ("Tp_v8_8", "U") => V128Load8x8U(m)
            ("Tp_v16_4", "S") => V128Load16x4S(m)
            ("Tp_v16_4", "U") => V128Load16x4U(m)
            ("Tp_v32_2", "S") => V128Load32x2S(m)
            ("Tp_v32_2", "U") => V128Load32x2U(m)
            _ => raise Failure("unexpected Load_packed_vec")
          }
        (other, _) => raise Failure("unexpected loadop_vec: " + other)
      }
    }
    ("Load_lane_vec", [svi, lane, a, off]) => {
      let m = decode_memarg(a, off)
      let l = decode_uint(lane)
      match comb_head_args(svi).0 {
        "I8_16" => V128Load8Lane(m, l)
        "I16_8" => V128Load16Lane(m, l)
        "I32_4" => V128Load32Lane(m, l)
        "I64_2" => V128Load64Lane(m, l)
        other => raise Failure("unexpected Load_lane_vec shape: " + other)
      }
    }
    ("Store_vec", [op, a, off]) => {
      let m = decode_memarg(a, off)
      match comb_head_args(op) {
        ("Store_128", []) => V128Store(m)
        ("Store_lane", [svi, lane]) => {
          let l = decode_uint(lane)
          match comb_head_args(svi).0 {
            "I8_16" => V128Store8Lane(m, l)
            "I16_8" => V128Store16Lane(m, l)
            "I32_4" => V128Store32Lane(m, l)
            "I64_2" => V128Store64Lane(m, l)
            other => raise Failure("unexpected Store_lane shape: " + other)
          }
        }
        (other, _) => raise Failure("unexpected storeop_vec: " + other)
      }
    }
    ("Splat_vec", [sv]) =>
      match comb_head_args(sv) {
        ("Svi", [s]) =>
          match comb_head_args(s).0 {
            "I8_16" => I8x16Splat
            "I16_8" => I16x8Splat
            "I32_4" => I32x4Splat
            "I64_2" => I64x2Splat
            other => raise Failure("unexpected Svi: " + other)
          }
        ("Svf", [s]) =>
          match comb_head_args(s).0 {
            "F32_4" => F32x4Splat
            "F64_2" => F64x2Splat
            other => raise Failure("unexpected Svf: " + other)
          }
        (other, _) => raise Failure("unexpected shape_vec: " + other)
      }
    ("Extract_vec", [sv, sx, lane]) => {
      let l = decode_uint(lane)
      let s = comb_head_args(sx).0
      match comb_head_args(sv) {
        ("Svi", [sh]) =>
          match (comb_head_args(sh).0, s) {
            ("I8_16", "S") => I8x16ExtractLaneS(l)
            ("I8_16", "U") => I8x16ExtractLaneU(l)
            ("I16_8", "S") => I16x8ExtractLaneS(l)
            ("I16_8", "U") => I16x8ExtractLaneU(l)
            ("I32_4", "U") => I32x4ExtractLane(l)
            ("I64_2", "U") => I64x2ExtractLane(l)
            _ => raise Failure("unexpected Svi Extract_vec")
          }
        ("Svf", [sh]) =>
          match (comb_head_args(sh).0, s) {
            ("F32_4", "U") => F32x4ExtractLane(l)
            ("F64_2", "U") => F64x2ExtractLane(l)
            _ => raise Failure("unexpected Svf Extract_vec")
          }
        _ => raise Failure("unexpected Extract_vec")
      }
    }
    ("Replace_vec", [sv, lane]) => {
      let l = decode_uint(lane)
      match comb_head_args(sv) {
        ("Svi", [sh]) =>
          match comb_head_args(sh).0 {
            "I8_16" => I8x16ReplaceLane(l)
            "I16_8" => I16x8ReplaceLane(l)
            "I32_4" => I32x4ReplaceLane(l)
            "I64_2" => I64x2ReplaceLane(l)
            _ => raise Failure("unexpected Svi Replace_vec")
          }
        ("Svf", [sh]) =>
          match comb_head_args(sh).0 {
            "F32_4" => F32x4ReplaceLane(l)
            "F64_2" => F64x2ReplaceLane(l)
            _ => raise Failure("unexpected Svf Replace_vec")
          }
        _ => raise Failure("unexpected Replace_vec")
      }
    }
    ("Unop_vec", [op]) =>
      match comb_head_args(op).0 {
        "I16x8_extend_low_i8x16_u" => I16x8ExtendLowI8x16U
        "I16x8_extend_high_i8x16_u" => I16x8ExtendHighI8x16U
        "I16x8_extadd_pairwise_i8x16_u" => I16x8ExtaddPairwiseI8x16U
        "I32x4_extadd_pairwise_i16x8_u" => I32x4ExtaddPairwiseI16x8U
        other => raise Failure("unexpected unop_vec: " + other)
      }
    ("Binop_vec", [op]) =>
      match comb_head_args(op).0 {
        "I16x8_add" => I16x8Add
        "I32x4_add" => I32x4Add
        "I32x4_extmul_low_i16x8_u" => I32x4ExtmulLowI16x8U
        "I32x4_extmul_high_i16x8_u" => I32x4ExtmulHighI16x8U
        other => raise Failure("unexpected binop_vec: " + other)
      }
    (other, _) => raise Failure("unexpected b_e constructor: " + other)
  }
}

///|
fn decode_wasm_func(
  sig : @kernel.Term,
  locals : @kernel.Term,
  code : @kernel.Term,
) -> @wasm.WasmFunc raise {
  let (params, results) = decode_signature(sig)
  { params, results, locals: decode_valtypes(locals), body: decode_instrs(code) }
}

///|
test "WasmFunc structural HOL encoder round-trips independently across all instruction families" {
  let m0 = @wasm.MemArg::new(align_log2=0, offset=0)
  let m2 = @wasm.MemArg::new(align_log2=2, offset=1024)
  let m3 = @wasm.MemArg::new(align_log2=3, offset=0xFFFF_FFF0U)
  let m4 = @wasm.MemArg::new(align_log2=4, offset=16)
  let weights = @wasm.V128Bytes::i8x16(
    32, 0, 31, 0, 30, 0, 29, 0, 28, 0, 27, 0, 26, 0, 25, 0,
  )
  let high_bit_v128 = @wasm.V128Bytes::i64x2(
    0x0123_4567_89AB_CDEFUL,
    0xFEDC_BA98_7654_3210UL,
  )
  let fn_ : @wasm.WasmFunc = {
    params: [I32, I64, F32, F64, V128, FuncRef, ExternRef],
    results: [I32, V128],
    locals: [I32, I64, F32, F64, V128],
    body: [
      // Control, blocks, branches, calls
      Nop,
      Unreachable,
      Drop,
      Select,
      SelectTyped(V128),
      Block(Empty, [
        Loop(Result(I32), [
          LocalGet(0),
          If(TypeIndex(7), [Br(0), BrIf(1)], [BrTable([0, 1], 1), Return]),
          I32Const(0),
        ]),
        Drop,
      ]),
      Call(3),
      CallIndirect(table_idx=1, type_idx=5),
      // Variables, tables, references
      LocalGet(0),
      LocalSet(1),
      LocalTee(2),
      GlobalGet(3),
      GlobalSet(4),
      TableGet(0),
      TableSet(1),
      TableSize(2),
      TableGrow(3),
      TableFill(4),
      TableCopy(dst_table=1, src_table=2),
      TableInit(table_idx=0, elem_idx=3),
      ElemDrop(5),
      RefNullFunc,
      RefNullExtern,
      RefIsNull,
      RefFunc(9),
      // Scalar loads, stores, and bulk memory
      I32Load(m2),
      I64Load(m3),
      F32Load(m2),
      F64Load(m3),
      I32Load8S(m0),
      I32Load8U(m0),
      I32Load16S(m0),
      I32Load16U(m0),
      I64Load8S(m0),
      I64Load8U(m0),
      I64Load16S(m0),
      I64Load16U(m0),
      I64Load32S(m2),
      I64Load32U(m2),
      I32Store(m2),
      I64Store(m3),
      F32Store(m2),
      F64Store(m3),
      I32Store8(m0),
      I32Store16(m0),
      I64Store8(m0),
      I64Store16(m0),
      I64Store32(m2),
      MemorySize(0),
      MemoryGrow(0),
      MemoryFill(0),
      MemoryCopy(dst_mem=0, src_mem=0),
      MemoryInit(memidx=0, data_idx=4),
      DataDrop(6),
      // Constants with unsigned boundary bit patterns
      I32Const(0U),
      I32Const(0x8000_0000U),
      I32Const(0xFFFF_FFFFU),
      I64Const(0UL),
      I64Const(0x8000_0000_0000_0000UL),
      I64Const(0xFFFF_FFFF_FFFF_FFFFUL),
      F32Const(0x7FC0_1234U),
      F64Const(0xFFF8_0000_0000_0001UL),
      // Comparisons
      I32Eqz,
      I32Eq,
      I32Ne,
      I32LtS,
      I32LtU,
      I32GtS,
      I32GtU,
      I32LeS,
      I32LeU,
      I32GeS,
      I32GeU,
      I64Eqz,
      I64Eq,
      I64Ne,
      I64LtS,
      I64LtU,
      I64GtS,
      I64GtU,
      I64LeS,
      I64LeU,
      I64GeS,
      I64GeU,
      F32Eq,
      F32Ne,
      F32Lt,
      F32Gt,
      F32Le,
      F32Ge,
      F64Eq,
      F64Ne,
      F64Lt,
      F64Gt,
      F64Le,
      F64Ge,
      // Integer & float arithmetic
      I32Clz,
      I32Ctz,
      I32Popcnt,
      I32Add,
      I32Sub,
      I32Mul,
      I32DivS,
      I32DivU,
      I32RemS,
      I32RemU,
      I32And,
      I32Or,
      I32Xor,
      I32Shl,
      I32ShrS,
      I32ShrU,
      I32Rotl,
      I32Rotr,
      I64Clz,
      I64Ctz,
      I64Popcnt,
      I64Add,
      I64Sub,
      I64Mul,
      I64DivS,
      I64DivU,
      I64RemS,
      I64RemU,
      I64And,
      I64Or,
      I64Xor,
      I64Shl,
      I64ShrS,
      I64ShrU,
      I64Rotl,
      I64Rotr,
      F32Abs,
      F32Neg,
      F32Ceil,
      F32Floor,
      F32Trunc,
      F32Nearest,
      F32Sqrt,
      F32Add,
      F32Sub,
      F32Mul,
      F32Div,
      F32Min,
      F32Max,
      F32Copysign,
      F64Abs,
      F64Neg,
      F64Ceil,
      F64Floor,
      F64Trunc,
      F64Nearest,
      F64Sqrt,
      F64Add,
      F64Sub,
      F64Mul,
      F64Div,
      F64Min,
      F64Max,
      F64Copysign,
      // Conversions, sign extensions, reinterprets, saturating truncations
      I32WrapI64,
      I32TruncF32S,
      I32TruncF32U,
      I32TruncF64S,
      I32TruncF64U,
      I64ExtendI32S,
      I64ExtendI32U,
      I64TruncF32S,
      I64TruncF32U,
      I64TruncF64S,
      I64TruncF64U,
      F32ConvertI32S,
      F32ConvertI32U,
      F32ConvertI64S,
      F32ConvertI64U,
      F32DemoteF64,
      F64ConvertI32S,
      F64ConvertI32U,
      F64ConvertI64S,
      F64ConvertI64U,
      F64PromoteF32,
      I32ReinterpretF32,
      I64ReinterpretF64,
      F32ReinterpretI32,
      F64ReinterpretI64,
      I32Extend8S,
      I32Extend16S,
      I64Extend8S,
      I64Extend16S,
      I64Extend32S,
      I32TruncSatF32S,
      I32TruncSatF32U,
      I32TruncSatF64S,
      I32TruncSatF64U,
      I64TruncSatF32S,
      I64TruncSatF32U,
      I64TruncSatF64S,
      I64TruncSatF64U,
      // SIMD
      V128Const(@wasm.V128Bytes::zero()),
      V128Const(weights),
      V128Const(high_bit_v128),
      V128Load(m4),
      V128Load8x8S(m0),
      V128Load8x8U(m0),
      V128Load16x4S(m0),
      V128Load16x4U(m0),
      V128Load32x2S(m0),
      V128Load32x2U(m0),
      V128Load8Splat(m0),
      V128Load16Splat(m0),
      V128Load32Splat(m2),
      V128Load64Splat(m3),
      V128Load32Zero(m2),
      V128Load64Zero(m3),
      V128Store(m4),
      V128Load8Lane(m0, 15),
      V128Load16Lane(m0, 7),
      V128Load32Lane(m2, 3),
      V128Load64Lane(m3, 1),
      V128Store8Lane(m0, 15),
      V128Store16Lane(m0, 7),
      V128Store32Lane(m2, 3),
      V128Store64Lane(m3, 1),
      I8x16Splat,
      I16x8Splat,
      I32x4Splat,
      I64x2Splat,
      F32x4Splat,
      F64x2Splat,
      I8x16ExtractLaneS(15),
      I8x16ExtractLaneU(0),
      I8x16ReplaceLane(7),
      I16x8ExtractLaneS(7),
      I16x8ExtractLaneU(1),
      I16x8ReplaceLane(3),
      I32x4ExtractLane(3),
      I32x4ReplaceLane(2),
      I64x2ExtractLane(1),
      I64x2ReplaceLane(0),
      F32x4ExtractLane(2),
      F32x4ReplaceLane(1),
      F64x2ExtractLane(1),
      F64x2ReplaceLane(0),
      I16x8ExtendLowI8x16U,
      I16x8ExtendHighI8x16U,
      I16x8ExtaddPairwiseI8x16U,
      I32x4ExtaddPairwiseI16x8U,
      I16x8Add,
      I32x4Add,
      I32x4ExtmulLowI16x8U,
      I32x4ExtmulHighI16x8U,
    ],
  }
  let decoded = decode_wasm_func(
    fn_.signature_term(),
    fn_.locals_term(),
    fn_.code_term(),
  )
  assert_true(decoded == fn_)
}

///|
test "V128Bytes lane constructors agree on canonical little-endian 16-byte layout and reject bad lengths" {
  let by_i8 = @wasm.V128Bytes::i8x16(
    32, 0, 31, 0, 30, 0, 29, 0, 28, 0, 27, 0, 26, 0, 25, 0,
  )
  let by_i16 = @wasm.V128Bytes::i16x8(32, 31, 30, 29, 28, 27, 26, 25)
  let by_i32 = @wasm.V128Bytes::i32x4(
    0x001f0020U, 0x001d001eU, 0x001b001cU, 0x0019001aU,
  )
  let by_i64 = @wasm.V128Bytes::i64x2(
    0x001d001e_001f0020UL,
    0x0019001a_001b001cUL,
  )
  assert_true(by_i8 == by_i16)
  assert_true(by_i8 == by_i32)
  assert_true(by_i8 == by_i64)
  assert_eq(by_i8.bytes().length(), 16)
  assert_true(@basics.aconv(by_i8.to_term(), by_i32.to_term()))

  let short_ok = try {
    ignore(@wasm.V128Bytes::from_bytes(b"\x00\x01\x02"))
    true
  } catch {
    _ => false
  }
  assert_false(short_ok)
}

///|
test "MemArg preserves non-zero memidx in AST and rejects non-zero memidx when encoding to single-memory WasmCert" {
  let mem1 : @wasm.MemArg = { memidx: 1, align_log2: 2, offset: 8 }
  assert_eq(mem1.memidx, 1U)
  let bad_instrs : Array[@wasm.WasmInstr] = [
    I32Load(mem1),
    I32Store(mem1),
    V128Load({ memidx: 2, align_log2: 4, offset: 0 }),
    V128Store({ memidx: 1, align_log2: 4, offset: 0 }),
    MemorySize(1),
    MemoryGrow(1),
    MemoryFill(1),
    MemoryCopy(dst_mem=1, src_mem=0),
    MemoryCopy(dst_mem=0, src_mem=2),
    MemoryInit(memidx=1, data_idx=0),
  ]
  for ins in bad_instrs {
    let encoded = try {
      ignore(ins.to_term())
      true
    } catch {
      _ => false
    }
    assert_false(encoded)
  }
}

///|
test "WasmFunc encoder is aconv-equivalent to code_of_wat and body_of_wat on scalar, bulk-memory, and SIMD nested loops" {
  let wat =
    #|(local i32 i64 v128)
    #|local.get 2
    #|local.get 1
    #|i32.sub
    #|i32.const 2
    #|i32.lt_u
    #|if
    #|  return
    #|end
    #|block
    #|  loop
    #|    local.get 0
    #|    i32.load offset=0 align=2**2
    #|    local.set 3
    #|    local.get 0
    #|    v128.load offset=16 align=2**4
    #|    v128.const i8x16 32 0 31 0 30 0 29 0 28 0 27 0 26 0 25 0
    #|    i32x4.extmul_low_i16x8_u
    #|    local.get 5
    #|    i16x8.extadd_pairwise_i8x16_u
    #|    i32x4.extadd_pairwise_i16x8_u
    #|    i32x4.add
    #|    local.set 5
    #|    local.get 5
    #|    i32x4.extract_lane 3
    #|    i32.eqz
    #|    br_if 1
    #|    br 0
    #|  end
    #|end
    #|block (result v128)
    #|  v128.const i16x8 0 -1 2 3 4 5 6 7
    #|end
    #|local.set 5
    #|local.get 0
    #|local.get 3
    #|i32.store8 offset=4 align=2**0
    #|memory.copy
    #|memory.fill
    #|if (result i64)
    #|  i64.const 18446744073709551615
    #|else
    #|  i64.load32_s offset=8 align=2**2
    #|end
    #|drop
  let fn_ : @wasm.WasmFunc = {
    params: [I32, I32, I32],
    results: [],
    locals: [I32, I64, V128],
    body: [
      LocalGet(2),
      LocalGet(1),
      I32Sub,
      I32Const(2),
      I32LtU,
      If(Empty, [Return], []),
      Block(Empty, [
        Loop(Empty, [
          LocalGet(0),
          I32Load({ memidx: 0, align_log2: 2, offset: 0 }),
          LocalSet(3),
          LocalGet(0),
          V128Load({ memidx: 0, align_log2: 4, offset: 16 }),
          V128Const(
            @wasm.V128Bytes::i8x16(
              32, 0, 31, 0, 30, 0, 29, 0, 28, 0, 27, 0, 26, 0, 25, 0,
            ),
          ),
          I32x4ExtmulLowI16x8U,
          LocalGet(5),
          I16x8ExtaddPairwiseI8x16U,
          I32x4ExtaddPairwiseI16x8U,
          I32x4Add,
          LocalSet(5),
          LocalGet(5),
          I32x4ExtractLane(3),
          I32Eqz,
          BrIf(1),
          Br(0),
        ]),
      ]),
      Block(Result(V128), [
        V128Const(@wasm.V128Bytes::i16x8(0, 0xFFFF, 2, 3, 4, 5, 6, 7)),
      ]),
      LocalSet(5),
      LocalGet(0),
      LocalGet(3),
      I32Store8({ memidx: 0, align_log2: 0, offset: 4 }),
      MemoryCopy(dst_mem=0, src_mem=0),
      MemoryFill(0),
      If(
        Result(I64),
        [I64Const(0xFFFF_FFFF_FFFF_FFFFUL)],
        [I64Load32S({ memidx: 0, align_log2: 2, offset: 8 })],
      ),
      Drop,
    ],
  }
  let (expected_locals, expected_code) = @wasm.body_of_wat(wat)
  assert_true(@basics.aconv(fn_.locals_term(), expected_locals))
  assert_true(@basics.aconv(fn_.code_term(), expected_code))
}
