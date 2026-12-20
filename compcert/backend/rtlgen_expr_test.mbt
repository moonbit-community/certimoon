// CompCert v3.18, backend/RTLgen.v. See rtlgen.mbt for the license.
// In these graphs, node 1 returns register 2 and locals 1 and 2 already
// occupy their own registers. Translation emits node 2 before node 3.

///|
let rtlgen_expr_mapping : String =
  "Rtlgen_Mkmapping(ptree_set(XH, XH, ptree_set(XO(XH), XO(XH), ptree_empty)), NIL)"

///|
let rtlgen_expr_return : String = "ptree_set(XH, Ireturn(SOME(XO(XH))), ptree_empty)"

///|
fn rtlgen_check_expr(call : String, expected : String) -> Unit raise {
  let init = "Rtlgen_Mkstate(XI(XH), XO(XH), \{rtlgen_expr_return})"
  rtlgen_test_check("\{call}(\{init}) == \{expected}", [
    "rtlgen_transl_expr", "rtlgen_transl_exprlist", "rtlgen_transl_condexpr",
    "rtlgen_alloc_reg", "rtlgen_alloc_regs", "rtlgen_add_move", "rtlgen_add_letvar",
    "rtlgen_find_var", "rtlgen_find_letvar", "rtlgen_map_vars", "rtlgen_map_letvars", "list_nth_z",
  ])
}

///|
fn rtlgen_expr_graph(call : String, nextreg : String, node2 : String, node3 : String) -> Unit raise {
  let graph = "ptree_set(XI(XH), \{node3}, ptree_set(XO(XH), \{node2}, \{rtlgen_expr_return}))"
  rtlgen_check_expr(call, "OK((XI(XH), Rtlgen_Mkstate(\{nextreg}, XO(XO(XH)), \{graph})))")
}

///|
fn rtlgen_expr_to_return(a : String) -> String {
  "rtlgen_transl_expr(\{rtlgen_expr_mapping}, \{a}, XO(XH), XH)"
}

///|
test "RTLgen evaluates argument expressions left to right and rejects both list length mismatches" {
  @compcert_backend.load()
  let first = "CminorSel_Eop(Ointconst(word(11)), CminorSel_Enil)"
  let last = "CminorSel_Eload(Mint32, Ainstack(word(8)), CminorSel_Enil)"
  let args = "CminorSel_Econs(\{first}, CminorSel_Econs(\{last}, CminorSel_Enil))"
  let call = (regs : String) => "rtlgen_transl_exprlist(\{rtlgen_expr_mapping}, \{args}, \{regs}, XH)"
  rtlgen_expr_graph(call("[XH, XO(XH)]"), "XI(XH)",
    "Iload(Mint32, Ainstack(word(8)), NIL, XO(XH), XH)",
    "Iop(Ointconst(word(11)), NIL, XH, XO(XH))")
  let bad = @lib.coq_string("RTLgen.transl_exprlist")
  for regs in ["[XH]", "[XH, XO(XH), XH]"] {
    rtlgen_check_expr(call(regs), "Error(msg(\{bad}))")
  }
}

///|
test "RTLgen binds a let register and skips a branch move when the destination already holds its result" {
  @compcert_backend.load()
  let x = "CminorSel_Evar(XH)"
  let bound = "CminorSel_Elet(\{x}, CminorSel_Eletvar(0))"
  rtlgen_expr_graph(rtlgen_expr_to_return(bound), "XO(XO(XH))",
    "Iop(Omove, [XI(XH)], XO(XH), XH)", "Iop(Omove, [XH], XI(XH), XO(XH))")
  let pred = "Ccompimm(Ceq, word(0))"
  let check_cond = "CminorSel_CEcond(\{pred}, CminorSel_Econs(\{x}, CminorSel_Enil))"
  let fallback = "CminorSel_Eop(Ointconst(word(3)), CminorSel_Enil)"
  let branch = "CminorSel_Econdition(\{check_cond}, CminorSel_Evar(XO(XH)), \{fallback})"
  rtlgen_expr_graph(rtlgen_expr_to_return(branch), "XI(XH)",
    "Iop(Ointconst(word(3)), NIL, XO(XH), XH)", "Icond(\{pred}, [XH], XH, XO(XH))")
}

///|
test "RTLgen emits builtin and direct external calls with the same ordered argument registers" {
  @compcert_backend.load()
  let constant = "CminorSel_Eop(Ointconst(word(6)), CminorSel_Enil)"
  let args = "CminorSel_Econs(CminorSel_Evar(XH), CminorSel_Econs(\{constant}, CminorSel_Enil))"
  let sig = "Mksignature([Xint, Xint], Xint, cc_default)"
  let ef = "EF_builtin(\{@lib.coq_string("example")}, \{sig})"
  let prepare = "Iop(Ointconst(word(6)), NIL, XI(XH), XO(XH))"
  let builtin = "CminorSel_Ebuiltin(\{ef}, \{args})"
  rtlgen_expr_graph(rtlgen_expr_to_return(builtin), "XO(XO(XH))",
    "Ibuiltin(\{ef}, [BA(XH), BA(XI(XH))], BR(XO(XH)), XH)", prepare)
  let call = "CminorSel_Eexternal(XI(XH), \{sig}, \{args})"
  rtlgen_expr_graph(rtlgen_expr_to_return(call), "XO(XO(XH))",
    "Icall(\{sig}, INR(XI(XH)), [XH, XI(XH)], XO(XH), XH)", prepare)
  @testkit.check_axioms()
}

///|
test "RTLgen routes both arms of a nested condition through a let-bound guard" {
  @compcert_backend.load()
  let x = "CminorSel_Evar(XH)"
  let y = "CminorSel_Evar(XO(XH))"
  let test_arg = (op : String, a : String) =>
    "CminorSel_CEcond(Ccompimm(\{op}, word(0)), CminorSel_Econs(\{a}, CminorSel_Enil))"
  let guard_arg = test_arg("Ceq", "CminorSel_Eletvar(0)")
  let branch = "CminorSel_CEcondition(\{guard_arg}, \{test_arg("Clt", y)}, \{test_arg("Cgt", x)})"
  let condition = "CminorSel_CElet(\{x}, \{branch})"
  let call = rtlgen_expr_to_return("CminorSel_Econdition(\{condition}, \{y}, \{x})")
  // Both inner tests return directly on true and copy x into y on false.
  let mut code = rtlgen_expr_return
  for (pc, instr) in [
    ("XO(XH)", "Iop(Omove, [XH], XO(XH), XH)"),
    ("XI(XH)", "Icond(Ccompimm(Cgt, word(0)), [XH], XH, XO(XH))"),
    ("XO(XO(XH))", "Icond(Ccompimm(Clt, word(0)), [XO(XH)], XH, XO(XH))"),
    ("XI(XO(XH))", "Icond(Ccompimm(Ceq, word(0)), [XI(XH)], XO(XO(XH)), XI(XH))"),
    ("XO(XI(XH))", "Iop(Omove, [XH], XI(XH), XI(XO(XH)))"),
  ] {
    code = "ptree_set(\{pc}, \{instr}, \{code})"
  }
  rtlgen_check_expr(call, "OK((XO(XI(XH)), Rtlgen_Mkstate(XO(XO(XH)), XI(XI(XH)), \{code})))")
  @testkit.check_axioms()
}
