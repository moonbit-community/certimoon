// CompCert v3.18, RTLgen.v. See rtlgen.mbt for the license.

///|
test "RTLgen consumes builtin leaves in order and rejects split results" {
  @compcert_backend.load()
  let rules = [
    "rtlgen_exprlist_of_expr_list", "params_of_builtin_arg", "params_of_builtin_args",
    "rtlgen_convert_builtin_arg", "rtlgen_convert_builtin_args", "rtlgen_convert_builtin_res",
    "rtlgen_bind", "bind", "rtlgen_new_reg", "rtlgen_ret", "rtlgen_error",
    "rtlgen_init_state", "rtlgen_st_nextreg", "rtlgen_st_nextnode", "rtlgen_st_code",
  ].map(@compcert_backend.thm) + [
    @lists.thm("APPEND"), @pair.thm("FST"), @pair.thm("SND"), @ind_types.distinctness("xtype"),
  ]
  let check = (goal : String) => {
    let proof = @tactics.prove(@common.tm(goal), @simp.rewrite_tac(@list.List(rules)))
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
  let a = "CminorSel_Evar(XH)"
  let b = "CminorSel_Evar(XO(XH))"
  let compound = (hi : String, lo : String) =>
    "BA_addptr(BA_addrstack(word(8)), BA_splitlong(BA(\{hi}), BA(\{lo})))"
  let source = compound(a, b)
  let regs = "[XO(XH), XI(XH), XH]"
  let dst = compound("XO(XH)", "XI(XH)")
  let args = "[\{source}, BA_long(word(3)), BA(\{a})]"
  let cons = (x : String, xs : String) => "CminorSel_Econs(\{x}, \{xs})"
  let exprs = cons(a, cons(b, cons(a, "CminorSel_Enil")))
  check("rtlgen_exprlist_of_expr_list(params_of_builtin_args(\{args})) == \{exprs}")
  check("rtlgen_convert_builtin_arg(\{source}, \{regs}) == (\{dst}, [XH])")
  check("rtlgen_convert_builtin_args(\{args}, \{regs}) == [\{dst}, BA_long(word(3)), BA(XH)]")
  check("rtlgen_convert_builtin_arg(BA(\{a}), (NIL : List[Positive])) == (BA_int(integers_zero), NIL)")
  let result = (ty : String, res : String) =>
    "rtlgen_convert_builtin_res(rtlgen_init_mapping, \{ty}, \{res}, rtlgen_init_state)"
  check("\{result("Xvoid", "BR_none")} == OK((BR_none, rtlgen_init_state))")
  let next = "Rtlgen_Mkstate(pos_succ(XH), XH, ptree_empty)"
  check("\{result("Xint", "BR_none")} == OK((BR(XH), \{next}))")
  let split = "BR_splitlong(BR(XH), BR(XO(XH)))"
  let bad = @lib.coq_string("RTLgen: bad builtin_res")
  check("\{result("Xlong", split)} == Error(msg(\{bad}))")
  @testkit.check_axioms()
}
