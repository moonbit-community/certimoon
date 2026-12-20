// CompCert v3.18, riscV/Asmgen.v. See asmgen.mbt for the license.

///|
fn asmgen_op_rules() -> Array[@kernel.Thm] {
  [
    "asmgen_transl_op", "asmgen_op_error", "asmgen_loadind", "asmgen_storeind",
    "asmgen_loadind_ptr", "asmgen_storeind_ptr", "asmgen_indexed_memory_access",
    "asmgen_transl_memory_access", "asmgen_transl_load", "asmgen_transl_store",
    "float_zero", "float32_zero", "integers_iwordsize", "int64_iwordsize'",
    "ptrofs_to_int64", "ptrofs_of_int64",
  ].map(@compcert_backend.thm)
}

///|
// Check the exact code and apply the label theorem to each successful
// translation. Keeping a label in k also checks continuation placement.
fn asmgen_check_ops(cases : Array[(String, String, String)]) -> Unit raise {
  let eval = asmgen_eval(asmgen_op_rules())
  for (name, args, expected) in cases {
    let expr = "\{name}(\{args}, [Asm_Plabel(XH)])"
    let goal = @common.tm("\{expr} == \{expected}")
    let proof = @tactics.prove(goal, @tactics.conv_tac(eval)) catch {
      e => raise Failure(expr + " failed with " + e.to_string())
    }
    let checked = if expected.has_prefix("OK(") {
      @drule.match_mp(@compcert_backend.thm(name + "_label"))(proof)
    } else { proof }
    assert_true(@kernel.hyp(checked).is_empty())
    assert_true(@kernel.frees(@kernel.concl(checked)).is_empty())
  }
}

///|
test "Asmgen preserves register classes, relocation, shifts and select continuations" {
  @compcert_backend.load()
  let op = "asmgen_transl_op"
  let plain = "(id : Positive) => F"
  let reloc = "(id : Positive) => T"
  let k = "Asm_Plabel(XH)"
  let selected = "Osel(Ccomp(Ceq), Tint)"
  asmgen_check_ops([
    (op, "\{plain}, Omove, [F9], F8", "OK([Asm_Pfmv(Asm_F8, Asm_F9), \{k}])"),
    (op, "\{plain}, Olongofsingle, [F9], R10", "OK([Asm_Pfcvtls(Asm_X10, Asm_F9), \{k}])"),
    (op, "\{plain}, Ofloatconst(word(0)), NIL, F8", "OK([Asm_Pfcvtdw(Asm_F8, Asm_X0), \{k}])"),
    (op, "\{plain}, Oaddrsymbol(XH, word(16)), NIL, R10",
      "OK([Asm_Ploadsymbol(Asm_X10, XH, word(16)), \{k}])"),
    (op, "\{reloc}, Oaddrsymbol(XH, word(16)), NIL, R10", (
      #|OK([Asm_Ploadsymbol(Asm_X10, XH, word(0)),
      $|    Asm_Paddil(Asm_X10, Asm_X(Asm_X10), word(16)), \{k}])
    )),
    (op, "\{plain}, Ocast32unsigned, [R10], R10", (
      #|OK([Asm_Pcvtw2l(Asm_X10), Asm_Psllil(Asm_X10, Asm_X(Asm_X10), word(32)),
      $|    Asm_Psrlil(Asm_X10, Asm_X(Asm_X10), word(32)), \{k}])
    )),
    (op, "\{plain}, Oshrxlimm(word(7)), [R11], R10", (
      #|OK([Asm_Psrail(Asm_X31, Asm_X(Asm_X11), word(63)),
      #|    Asm_Psrlil(Asm_X31, Asm_X(Asm_X31), word(57)),
      #|    Asm_Paddl(Asm_X31, Asm_X(Asm_X11), Asm_X(Asm_X31)),
      $|    Asm_Psrail(Asm_X10, Asm_X(Asm_X31), word(7)), \{k}])
    )),
    (op, "\{plain}, \{selected}, [R11, R11, R13, R14], R10", "OK([Asm_Pmv(Asm_X10, Asm_X11), \{k}])"),
    (op, "\{plain}, \{selected}, [R11, R12, R13, R14], R10", (
      #|OK([Asm_Pseqw(Asm_X31, Asm_X(Asm_X13), Asm_X(Asm_X14)),
      $|    Asm_Pcsel(Asm_X10, Asm_X31, Asm_X11, Asm_X12), \{k}])
    )),
  ])
}

///|
test "Asmgen handles indexed, global and large stack offsets" {
  @compcert_backend.load()
  let k = "Asm_Plabel(XH)"
  asmgen_check_ops([
    ("asmgen_transl_load", "Mint8signed, Aglobal(XH, word(16)), NIL, R10", (
      #|OK([Asm_Ploadsymbol_high(Asm_X31, XH, word(16)),
      $|    Asm_Plb(Asm_X10, Asm_X31, Asm_Ofslow(XH, word(16))), \{k}])
    )),
    ("asmgen_transl_load", "Mfloat64, Aindexed(word(8)), [R11], F8",
      "OK([Asm_Pfld(Asm_F8, Asm_X11, Asm_Ofsimm(word(8))), \{k}])"),
    ("asmgen_transl_store", "Mint16unsigned, Ainstack(word(16)), NIL, R10",
      "OK([Asm_Psh(Asm_X10, Asm_X2, Asm_Ofsimm(word(16))), \{k}])"),
    ("asmgen_storeind", "R10, Asm_X2, word(8), Tany32",
      "OK([Asm_Psw_a(Asm_X10, Asm_X2, Asm_Ofsimm(word(8))), \{k}])"),
    ("asmgen_loadind", "Asm_X2, word(2048), Tany64, F8", (
      #|OK([Asm_Pluil(Asm_X31, word(1)), Asm_Paddl(Asm_X31, Asm_X(Asm_X2), Asm_X(Asm_X31)),
      $|    Asm_Pfld_a(Asm_F8, Asm_X31, Asm_Ofsimm(integers_repr(-int_of_num(2048)))), \{k}])
    )),
    ("asmgen_loadind_ptr", "Asm_X2, word(4294967296), Asm_X1", (
      #|[Asm_Ploadli(Asm_X31, word(4294967296)), Asm_Paddl(Asm_X31, Asm_X(Asm_X2), Asm_X(Asm_X31)),
      $| Asm_Pld(Asm_X1, Asm_X31, Asm_Ofsimm(word(0))), \{k}]
    )),
  ])
}

///|
test "Asmgen rejects malformed operands, invalid casts and unsimplified stores" {
  @compcert_backend.load()
  let op = "asmgen_transl_op"
  let plain = "(id : Positive) => F"
  let error = (name : String) => "Error(msg(" + @lib.coq_string("Asmgen." + name) + "))"
  asmgen_check_ops([
    (op, "\{plain}, Omove, [F8], R10", error("Omove")),
    (op, "\{plain}, Oadd, [R10], R11", error("transl_op")),
    (op, "\{plain}, Omakelong, [R10, R11], R10", error("transl_op")),
    (op, "\{plain}, Ocast32signed, [R10], R11", "assertion_failed"),
    ("asmgen_loadind", "Asm_X2, word(8), Tany32, F8", error("loadind")),
    ("asmgen_transl_load", "Mint32, Aindexed(word(8)), NIL, R10", error("transl_memory_access")),
    ("asmgen_transl_load", "Mint32, Ainstack(word(8)), NIL, F8", error("ireg_of")),
    ("asmgen_transl_store", "Mint8signed, Ainstack(word(8)), NIL, R10", error("transl_store")),
  ])
}
