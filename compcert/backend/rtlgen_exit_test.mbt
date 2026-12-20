// Closed computations for CompCert v3.18, RTLgen.v.
// See rtlgen.mbt for the license.

///|
test "RTLgen skips a self move and emits one instruction for a distinct destination" {
  @compcert_backend.load()
  let init = "rtlgen_init_state"
  let ops = ["rtlgen_add_move"]
  rtlgen_test_check("rtlgen_add_move(XH, XH, XI(XH), \{init}) == OK((XI(XH), \{init}))", ops)
  let code = "ptree_set(XH, Iop(Omove, [XH], XO(XH), XI(XH)), ptree_empty)"
  rtlgen_test_check((
    $|rtlgen_add_move(XH, XO(XH), XI(XH), \{init}) ==
    $|  OK((XH, Rtlgen_Mkstate(XH, XO(XH), \{code})))
  ), ops)
}

///|
test "RTLgen translates exit indices, repeats destinations and rejects an invalid index" {
  @compcert_backend.load()
  let ops = ["rtlgen_transl_exit", "rtlgen_transl_jumptable", "list_nth_z"]
  let exits = "[XI(XH), XO(XO(XH))]"
  let init = "rtlgen_init_state"
  rtlgen_test_check((
    $|rtlgen_transl_jumptable(\{exits}, [1, 0, 1], \{init}) ==
    $|  OK(([XO(XO(XH)), XI(XH), XO(XO(XH))], \{init}))
  ), ops)
  let wrong = @lib.coq_string("RTLgen: wrong exit")
  rtlgen_test_check((
    $|rtlgen_transl_jumptable(\{exits}, [1, 2], \{init}) == Error(msg(\{wrong}))
  ), ops)
}

///|
test "RTLgen reuses the let register in conditional and jump table exits" {
  @compcert_backend.load()
  let ops = [
    "rtlgen_transl_exit", "rtlgen_transl_jumptable", "rtlgen_transl_exitexpr", "list_nth_z",
    "rtlgen_alloc_reg", "rtlgen_alloc_regs", "rtlgen_add_letvar", "rtlgen_map_letvars",
    "rtlgen_find_letvar", "rtlgen_add_move", "rtlgen_transl_expr", "rtlgen_transl_exprlist",
    "rtlgen_transl_condexpr",
  ]
  let exits = "[XI(XH), XO(XO(XH))]"
  let bound = "CminorSel_Eop(Ointconst(word(1)), CminorSel_Enil)"
  let arg = "CminorSel_Eletvar(0)"
  let cmp = "Ccompimm(Ceq, word(0))"
  let cond = "CminorSel_CEcond(\{cmp}, CminorSel_Econs(\{arg}, CminorSel_Enil))"
  for (body, tail) in [
    ("CminorSel_XEjumptable(\{arg}, [1, 0])", "Ijumptable(XH, [XO(XO(XH)), XI(XH)])"),
    ("CminorSel_XEcondition(\{cond}, CminorSel_XEexit(1), CminorSel_XEexit(0))",
      "Icond(\{cmp}, [XH], XO(XO(XH)), XI(XH))"),
  ] {
    let first = "Iop(Ointconst(word(1)), NIL, XH, XH)"
    let code = "ptree_set(XO(XH), \{first}, ptree_set(XH, \{tail}, ptree_empty))"
    let expr = "CminorSel_XElet(\{bound}, \{body})"
    rtlgen_test_check((
      $|rtlgen_transl_exitexpr(rtlgen_init_mapping, \{expr}, \{exits}, rtlgen_init_state) ==
      $|  OK((XO(XH), Rtlgen_Mkstate(XO(XH), XI(XH), \{code})))
    ), ops)
  }
}
