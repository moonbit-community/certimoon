// CompCert v3.18, riscV/Asmgen.v, arithmetic and comparison operations.
// See asmgen.mbt for the license. As in selectop_addressing, the symbol
// relocation test is an explicit parameter.

///|
fn asmgen_op_cases() -> Array[(String, Array[String], String)] {
  let i = "ireg"
  let f = "freg"
  let emit = (instr : String) => "OK(CONS(Asm_\{instr}, k))"
  let binary = (instr : String) => emit("\{instr}(rd, Asm_X(rs1), Asm_X(rs2))")
  let shift = (instr : String) => emit("\{instr}(rd, Asm_X(rs), n)")
  let cast = (amount : Int) => {
    let n = "integers_repr(int_of_num(\{amount}))"
    "OK(CONS(Asm_Pslliw(rd, Asm_X(rs), \{n}), CONS(Asm_Psraiw(rd, Asm_X(rd), \{n}), k)))"
  }
  let shrx = (suffix : String, bits : Int, width : String) => (
    #|OK(if integers_eq(n, integers_zero) { CONS(Asm_Pmv(rd, rs), k) }
    #|   else {
    $|     CONS(Asm_Psrai\{suffix}(Asm_X31, Asm_X(rs), integers_repr(int_of_num(\{bits - 1}))),
    $|     CONS(Asm_Psrli\{suffix}(Asm_X31, Asm_X(Asm_X31), integers_sub(\{width}, n)),
    $|     CONS(Asm_Padd\{suffix}(Asm_X31, Asm_X(rs), Asm_X(Asm_X31)),
    $|     CONS(Asm_Psrai\{suffix}(rd, Asm_X(Asm_X31), n), k))))
    #|   })
  )
  // The register class list is ordered as in the source monadic binds,
  // result first, then one or two operands. Move inspects both classes.
  [
    ("Omove", [], (
      #|(match (asm_preg_of(res), asm_preg_of(a1)) {
      #|  (Asm_IR(r), Asm_IR(a)) => OK(CONS(Asm_Pmv(r, a), k));
      #|  (Asm_FR(r), Asm_FR(a)) => OK(CONS(Asm_Pfmv(r, a), k));
      $|  other => Error(msg(\{@lib.coq_string("Asmgen.Omove")}))
      #|})
    )),
    ("Ointconst(n)", [i], "OK(asmgen_loadimm32(rd, n, k))"),
    ("Olongconst(n64)", [i], "OK(asmgen_loadimm64(rd, n64, k))"),
    ("Ofloatconst(d)", [f], (
      #|OK(if d == float_zero { CONS(Asm_Pfcvtdw(rd, Asm_X0), k) }
      #|   else { CONS(Asm_Ploadfi(rd, d), k) })
    )),
    ("Osingleconst(s)", [f], (
      #|OK(if s == float32_zero { CONS(Asm_Pfcvtsw(rd, Asm_X0), k) }
      #|   else { CONS(Asm_Ploadsi(rd, s), k) })
    )),
    ("Oaddrsymbol(id, ofs)", [i], (
      #|OK(if reloc(id) && !integers_eq(ofs, integers_zero) {
      #|     CONS(Asm_Ploadsymbol(rd, id, integers_zero), asmgen_addptrofs(rd, rd, ofs, k))
      #|   } else { CONS(Asm_Ploadsymbol(rd, id, ofs), k) })
    )),
    ("Oaddrstack(ofs)", [i], "OK(asmgen_addptrofs(rd, Asm_X2, ofs, k))"),
    ("Ocast8signed", [i, i], cast(24)),
    ("Ocast16signed", [i, i], cast(16)),
    ("Oadd", [i, i, i], binary("Paddw")),
    ("Oaddimm(n)", [i, i], "OK(asmgen_addimm32(rd, rs, n, k))"),
    ("Oneg", [i, i], emit("Psubw(rd, Asm_X0, Asm_X(rs))")),
    ("Osub", [i, i, i], binary("Psubw")),
    ("Omul", [i, i, i], binary("Pmulw")),
    ("Omulhs", [i, i, i], binary("Pmulhw")),
    ("Omulhu", [i, i, i], binary("Pmulhuw")),
    ("Odiv", [i, i, i], binary("Pdivw")),
    ("Odivu", [i, i, i], binary("Pdivuw")),
    ("Omod", [i, i, i], binary("Premw")),
    ("Omodu", [i, i, i], binary("Premuw")),
    ("Oand", [i, i, i], binary("Pandw")),
    ("Oandimm(n)", [i, i], "OK(asmgen_andimm32(rd, rs, n, k))"),
    ("Oor", [i, i, i], binary("Porw")),
    ("Oorimm(n)", [i, i], "OK(asmgen_orimm32(rd, rs, n, k))"),
    ("Oxor", [i, i, i], binary("Pxorw")),
    ("Oxorimm(n)", [i, i], "OK(asmgen_xorimm32(rd, rs, n, k))"),
    ("Oshl", [i, i, i], binary("Psllw")),
    ("Oshlimm(n)", [i, i], shift("Pslliw")),
    ("Oshr", [i, i, i], binary("Psraw")),
    ("Oshrimm(n)", [i, i], shift("Psraiw")),
    ("Oshru", [i, i, i], binary("Psrlw")),
    ("Oshruimm(n)", [i, i], shift("Psrliw")),
    ("Oshrximm(n)", [i, i], shrx("w", 32, "integers_iwordsize")),
    ("Omakelong", [], "asmgen_op_error"),
    ("Olowlong", [i, i], emit("Pcvtl2w(rd, Asm_X(rs))")),
    ("Ohighlong", [], "asmgen_op_error"),
    ("Ocast32signed", [i, i],
      "if rd == rs { OK(CONS(Asm_Pcvtw2l(rd), k)) } else { assertion_failed }"),
    ("Ocast32unsigned", [i, i], (
      #|if rd == rs {
      #|  OK(CONS(Asm_Pcvtw2l(rd),
      #|     CONS(Asm_Psllil(rd, Asm_X(rd), integers_repr(int_of_num(32))),
      #|     CONS(Asm_Psrlil(rd, Asm_X(rd), integers_repr(int_of_num(32))), k))))
      #|} else { assertion_failed }
    )),
    ("Oaddl", [i, i, i], binary("Paddl")),
    ("Oaddlimm(n64)", [i, i], "OK(asmgen_addimm64(rd, rs, n64, k))"),
    ("Onegl", [i, i], emit("Psubl(rd, Asm_X0, Asm_X(rs))")),
    ("Osubl", [i, i, i], binary("Psubl")),
    ("Omull", [i, i, i], binary("Pmull")),
    ("Omullhs", [i, i, i], binary("Pmulhl")),
    ("Omullhu", [i, i, i], binary("Pmulhul")),
    ("Odivl", [i, i, i], binary("Pdivl")),
    ("Odivlu", [i, i, i], binary("Pdivul")),
    ("Omodl", [i, i, i], binary("Preml")),
    ("Omodlu", [i, i, i], binary("Premul")),
    ("Oandl", [i, i, i], binary("Pandl")),
    ("Oandlimm(n64)", [i, i], "OK(asmgen_andimm64(rd, rs, n64, k))"),
    ("Oorl", [i, i, i], binary("Porl")),
    ("Oorlimm(n64)", [i, i], "OK(asmgen_orimm64(rd, rs, n64, k))"),
    ("Oxorl", [i, i, i], binary("Pxorl")),
    ("Oxorlimm(n64)", [i, i], "OK(asmgen_xorimm64(rd, rs, n64, k))"),
    ("Oshll", [i, i, i], binary("Pslll")),
    ("Oshllimm(n)", [i, i], shift("Psllil")),
    ("Oshrl", [i, i, i], binary("Psral")),
    ("Oshrlimm(n)", [i, i], shift("Psrail")),
    ("Oshrlu", [i, i, i], binary("Psrll")),
    ("Oshrluimm(n)", [i, i], shift("Psrlil")),
    ("Oshrxlimm(n)", [i, i], shrx("l", 64, "int64_iwordsize'")),
    ("Onegf", [f, f], emit("Pfnegd(rd, rs)")),
    ("Oabsf", [f, f], emit("Pfabsd(rd, rs)")),
    ("Oaddf", [f, f, f], emit("Pfaddd(rd, rs1, rs2)")),
    ("Osubf", [f, f, f], emit("Pfsubd(rd, rs1, rs2)")),
    ("Omulf", [f, f, f], emit("Pfmuld(rd, rs1, rs2)")),
    ("Odivf", [f, f, f], emit("Pfdivd(rd, rs1, rs2)")),
    ("Onegfs", [f, f], emit("Pfnegs(rd, rs)")),
    ("Oabsfs", [f, f], emit("Pfabss(rd, rs)")),
    ("Oaddfs", [f, f, f], emit("Pfadds(rd, rs1, rs2)")),
    ("Osubfs", [f, f, f], emit("Pfsubs(rd, rs1, rs2)")),
    ("Omulfs", [f, f, f], emit("Pfmuls(rd, rs1, rs2)")),
    ("Odivfs", [f, f, f], emit("Pfdivs(rd, rs1, rs2)")),
    ("Osingleoffloat", [f, f], emit("Pfcvtsd(rd, rs)")),
    ("Ofloatofsingle", [f, f], emit("Pfcvtds(rd, rs)")),
    ("Ointoffloat", [i, f], emit("Pfcvtwd(rd, rs)")),
    ("Ointuoffloat", [i, f], emit("Pfcvtwud(rd, rs)")),
    ("Ofloatofint", [f, i], emit("Pfcvtdw(rd, Asm_X(rs))")),
    ("Ofloatofintu", [f, i], emit("Pfcvtdwu(rd, Asm_X(rs))")),
    ("Ointofsingle", [i, f], emit("Pfcvtws(rd, rs)")),
    ("Ointuofsingle", [i, f], emit("Pfcvtwus(rd, rs)")),
    ("Osingleofint", [f, i], emit("Pfcvtsw(rd, Asm_X(rs))")),
    ("Osingleofintu", [f, i], emit("Pfcvtswu(rd, Asm_X(rs))")),
    ("Olongoffloat", [i, f], emit("Pfcvtld(rd, rs)")),
    ("Olonguoffloat", [i, f], emit("Pfcvtlud(rd, rs)")),
    ("Ofloatoflong", [f, i], emit("Pfcvtdl(rd, Asm_X(rs))")),
    ("Ofloatoflongu", [f, i], emit("Pfcvtdlu(rd, Asm_X(rs))")),
    ("Olongofsingle", [i, f], emit("Pfcvtls(rd, rs)")),
    ("Olonguofsingle", [i, f], emit("Pfcvtlus(rd, rs)")),
    ("Osingleoflong", [f, i], emit("Pfcvtsl(rd, Asm_X(rs))")),
    ("Osingleoflongu", [f, i], emit("Pfcvtslu(rd, Asm_X(rs))")),
    ("Ocmp(cmp)", [i], "asmgen_transl_cond_op(cmp, rd, args, k)"),
    ("Osel(cmp, ty)", [i, i, i], (
      #|if rs1 == rs2 { OK(CONS(Asm_Pmv(rd, rs1), k)) }
      #|else { asmgen_transl_cond_op(cmp, Asm_X31, rest, CONS(Asm_Pcsel(rd, Asm_X31, rs1, rs2), k)) }
    )),
  ]
}

///|
fn define_asmgen_op() -> Unit raise {
  let error = @lib.coq_string("Asmgen.transl_op")
  def("asmgen_op_error", "(asmgen_op_error : Res[Asm_code]) == Error(msg(\{error}))")
  let name = "asmgen_transl_op"
  let arms = asmgen_op_cases().map(row => {
    let (op, classes, result) = row
    let mut body = result
    for n = classes.length(); n > 0; n = n - 1 {
      let cls = classes[n - 1]
      let (src, dst) = match n {
        1 => ("res", "rd")
        2 => ("a1", if classes.length() == 2 { "rs" } else { "rs1" })
        _ => ("a2", "rs2")
      }
      body = "bind(asmgen_\{cls}_of(\{src}), (\{dst} : Asm_\{cls}) => \{body})"
    }
    let pattern = match op {
      "Ocmp(cmp)" | "Omakelong" | "Ohighlong" => ""
      "Osel(cmp, ty)" => "CONS(a1, CONS(a2, rest))"
      "Omove" => "CONS(a1, NIL)"
      _ => match classes.length() {
        1 => "NIL"
        2 => "CONS(a1, NIL)"
        _ => "CONS(a1, CONS(a2, NIL))"
      }
    }
    if pattern != "" {
      body = "(match args { \{pattern} => \{body}; other => asmgen_op_error })"
    }
    "\{op} => \{body}"
  })
  op_table(name, (
    #|∀ reloc : (Positive) -> Bool, ∀ op : Operation, ∀ args : List[Mreg], ∀ res : Mreg, ∀ k : Asm_code,
    $|asmgen_transl_op(reloc, op, args, res, k) == (match op { \{arms.join("; ")} })
  ))
}
