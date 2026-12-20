// CompCert v3.18, backend/RTLgen.v. See rtlgen.mbt for the license.
// Local 1 occupies register 1, and node 1 returns register 2. The
// remaining nodes are reserved and emitted by the statement translator.

///|
fn rtlgen_check_stmt(
  stmt : String,
  expected : String,
  likely? : Bool = true,
  reserve? : Bool = true,
  result? : String = "SOME(XO(XH))",
) -> Unit raise {
  let guess = if likely { "T" } else { "F" }
  let hint = "(c : Cminorsel_condexpr) => (yes : Cminorsel_stmt) => (no : Cminorsel_stmt) => " + guess
  let map = "Rtlgen_Mkmapping(ptree_set(XH, XH, ptree_empty), NIL)"
  let compile = (labels : String) =>
    "rtlgen_transl_stmt((\{hint}), \{map}, \{stmt}, XH, NIL, \{labels}, XH, \{result})"
  let op = if reserve {
    "rtlgen_bind(rtlgen_reserve_labels(\{stmt}, ptree_empty), (lm : Ptree_tree[Positive]) => \{compile("lm")})"
  } else {
    compile("ptree_empty")
  }
  let init = "Rtlgen_Mkstate(XI(XH), XO(XH), \{rtlgen_expr_return})"
  rtlgen_test_check("\{op}(\{init}) == \{expected}", [
    "rtlgen_reserve_labels", "rtlgen_alloc_label", "rtlgen_transl_stmt",
    "rtlgen_transl_label", "rtlgen_transl_goto", "rtlgen_transl_exit", "rtlgen_transl_exitexpr",
    "rtlgen_transl_expr", "rtlgen_transl_exprlist", "rtlgen_transl_condexpr", "rtlgen_find_var",
    "rtlgen_map_vars", "rtlgen_add_move", "rtlgen_alloc_reg", "rtlgen_alloc_regs",
    "rtlgen_alloc_optreg", "list_nth_z", "rtlgen_convert_builtin_args", "rtlgen_convert_builtin_res",
    "rtlgen_exprlist_of_expr_list", "params_of_builtin_args",
  ])
}

///|
fn rtlgen_stmt_ok(entry : String, next : String, nodes : Array[(String, String)]) -> String {
  let mut code = rtlgen_expr_return
  for (pc, instr) in nodes {
    code = "ptree_set(\{pc}, \{instr}, \{code})"
  }
  "OK((\{entry}, Rtlgen_Mkstate(XI(XH), \{next}, \{code})))"
}

///|
test "RTLgen loops have separate entry and back edges targeting the same body" {
  @compcert_backend.load()
  let assign = "CminorSel_Sassign(XH, CminorSel_Eop(Ointconst(word(7)), CminorSel_Enil))"
  // Reserve 2, emit the body at 3, then fill 2 and emit the entry at 4.
  let graph = rtlgen_stmt_ok("XO(XO(XH))", "XI(XO(XH))", [
    ("XI(XH)", "Iop(Ointconst(word(7)), NIL, XH, XO(XH))"),
    ("XO(XH)", "Inop(XI(XH))"),
    ("XO(XO(XH))", "Inop(XI(XH))"),
  ])
  rtlgen_check_stmt("CminorSel_Sloop(\{assign})", graph)
}

///|
test "RTLgen resolves a forward goto and rejects missing or duplicate labels" {
  @compcert_backend.load()
  let jump = "CminorSel_Sgoto(XI(XH))"
  let label = "CminorSel_Slabel(XI(XH), CminorSel_Sskip)"
  let assign = "CminorSel_Sassign(XH, CminorSel_Eop(Ointconst(word(9)), CminorSel_Enil))"
  // The jump enters at 2 and bypasses the intervening assignment at 3.
  let graph = rtlgen_stmt_ok("XO(XH)", "XO(XO(XH))", [
    ("XO(XH)", "Inop(XH)"),
    ("XI(XH)", "Iop(Ointconst(word(9)), NIL, XH, XH)"),
  ])
  rtlgen_check_stmt("CminorSel_Sseq(\{jump}, CminorSel_Sseq(\{assign}, \{label}))", graph)
  let bad = (text : String) => "Error([MSG(\{@lib.coq_string(text)}), CTX(XI(XH))])"
  // Preserve the exact spelling and trailing space from RTLgen.v.
  rtlgen_check_stmt(jump, bad("Undefined defined label "))
  rtlgen_check_stmt("CminorSel_Sseq(\{label}, \{label})", bad("Multiply-defined label "))
  let unbound = @lib.coq_string("RTLgen: unbound label")
  rtlgen_check_stmt(label, "Error(msg(\{unbound}))", reserve=false)
}

///|
test "RTLgen resolves enclosing exits and rejects invalid exit and return statements" {
  @compcert_backend.load()
  let exit = "CminorSel_Sexit(0)"
  let switch = "CminorSel_Sswitch(CminorSel_XEexit(0))"
  let same = rtlgen_stmt_ok("XH", "XO(XH)", [])
  for body in [exit, switch] {
    rtlgen_check_stmt("CminorSel_Sblock(\{body})", same)
    rtlgen_check_stmt(body, "Error(msg(\{@lib.coq_string("RTLgen: wrong exit")}))")
  }
  rtlgen_check_stmt("CminorSel_Sreturn(NONE)", same)
  let mismatch = @lib.coq_string("RTLgen: type mismatch on return")
  rtlgen_check_stmt("CminorSel_Sreturn(SOME(CminorSel_Evar(XH)))", "Error(msg(\{mismatch}))", result="NONE")
}

///|
test "RTLgen changes branch placement and preserves the selected return value" {
  @compcert_backend.load()
  let cmp = "Ccompimm(Ceq, word(0))"
  let cond = "CminorSel_CEcond(\{cmp}, CminorSel_Econs(CminorSel_Evar(XH), CminorSel_Enil))"
  let ret = (n : Int) => "CminorSel_Sreturn(SOME(CminorSel_Eop(Ointconst(word(\{n})), CminorSel_Enil)))"
  let stmt = "CminorSel_Sifthenelse(\{cond}, \{ret(11)}, \{ret(22)})"
  let arm = (n : Int) => "Iop(Ointconst(word(\{n})), NIL, XO(XH), XH)"
  for likely in [true, false] {
    let (first, second, yes, no) = if likely {
      (arm(22), arm(11), "XI(XH)", "XO(XH)")
    } else {
      (arm(11), arm(22), "XO(XH)", "XI(XH)")
    }
    let graph = rtlgen_stmt_ok("XO(XO(XH))", "XI(XO(XH))", [
      ("XO(XH)", first), ("XI(XH)", second),
      ("XO(XO(XH))", "Icond(\{cmp}, [XH], \{yes}, \{no})"),
    ])
    rtlgen_check_stmt(stmt, graph, likely~)
  }
  @testkit.check_axioms()
}

///|
test "RTLgen reuses a local register for stores, calls, tail calls and builtins" {
  @compcert_backend.load()
  let emitted = (instr : String) => rtlgen_stmt_ok("XO(XH)", "XI(XH)", [("XO(XH)", instr)])
  let addr = "Ainstack(word(0))"
  rtlgen_check_stmt("CminorSel_Sstore(Mint32, \{addr}, CminorSel_Enil, CminorSel_Evar(XH))",
    emitted("Istore(Mint32, \{addr}, NIL, XH, XH)"))
  let sg = "Mksignature(NIL, Xint, cc_default)"
  for (fnarg, target) in [
    ("INL(CminorSel_Evar(XH))", "INL(XH)"), ("INR(XI(XH))", "INR(XI(XH))"),
  ] {
    rtlgen_check_stmt("CminorSel_Scall(SOME(XH), \{sg}, \{fnarg}, CminorSel_Enil)",
      emitted("Icall(\{sg}, \{target}, NIL, XH, XH)"))
    rtlgen_check_stmt("CminorSel_Stailcall(\{sg}, \{fnarg}, CminorSel_Enil)",
      emitted("Itailcall(\{sg}, \{target}, NIL)"))
  }
  let ef = "EF_builtin(\{@lib.coq_string("example")}, \{sg})"
  rtlgen_check_stmt("CminorSel_Sbuiltin(BR(XH), \{ef}, NIL)", emitted("Ibuiltin(\{ef}, NIL, BR(XH), XH)"))
  @testkit.check_axioms()
}
