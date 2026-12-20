// CompCert v3.18, backend/RTLgen.v. See rtlgen.mbt for the license.

///|
let rtlgen_function_order : String =
  "(c : Cminorsel_condexpr) => (yes : Cminorsel_stmt) => (no : Cminorsel_stmt) => F"

///|
fn rtlgen_function_check(goal : String) -> @kernel.Thm raise {
  let rules = [
    "rtlgen_transl_program", "rtlgen_transl_fundef", "rtlgen_transl_function", "rtlgen_transl_fun",
    "transform_partial_program", "transform_partial_program2", "transf_globdefs", "transf_partial_fundef",
    "prog_defs", "prog_public", "prog_main", "cminorsel_fn_sig", "cminorsel_fn_params",
    "cminorsel_fn_vars", "cminorsel_fn_body", "cminorsel_fn_stackspace", "signature_main", "sig_res",
    "rtlgen_reserve_labels", "rtlgen_init_mapping", "rtlgen_map_vars", "rtlgen_map_letvars",
    "rtlgen_add_vars", "rtlgen_add_var", "rtlgen_new_reg", "rtlgen_ret_reg", "rtlgen_add_instr",
    "rtlgen_init_state", "rtlgen_st_nextreg", "rtlgen_st_nextnode", "rtlgen_st_code",
    "rtlgen_transl_stmt", "rtlgen_transl_expr", "rtlgen_transl_exprlist", "rtlgen_alloc_regs",
    "rtlgen_find_var", "rtlgen_add_move", "rtlgen_ret", "rtlgen_error", "rtlgen_bind", "rtlgen_bind2",
    "bind", "ptree_gempty", "ptree_gsspec", "pos_succ",
  ].map(@compcert_backend.thm) + [
    @pair.thm("FST"), @pair.thm("SND"), @ind_types.distinctness("xtype"),
    @ind_types.distinctness("positive"), @ind_types.injectivity("positive"),
  ]
  let result = @tactics.prove(@common.tm(goal), @simp.rewrite_tac(@list.List(rules)))
  assert_true(@kernel.hyp(result).is_empty())
  assert_true(@kernel.frees(@kernel.concl(result)).is_empty())
  result
}

///|
test "RTLgen allocates parameters and locals before the return register and retains stack size" {
  @compcert_backend.load()
  let sg = "Mksignature([Xint, Xint], Xint, cc_default)"
  let save = "CminorSel_Sassign(XI(XH), CminorSel_Evar(XH))"
  let ret = "CminorSel_Sreturn(SOME(CminorSel_Evar(XI(XH))))"
  let src = "CminorSel_Mkfunction(\{sg}, [XH, XO(XH)], [XI(XH)], int_of_num(8), CminorSel_Sseq(\{save}, \{ret}))"
  let exit = "ptree_set(XH, Ireturn(SOME(XO(XO(XH)))), ptree_empty)"
  let copy = "ptree_set(XO(XH), Iop(Omove, [XI(XH)], XO(XO(XH)), XH), \{exit})"
  let code = "ptree_set(XI(XH), Iop(Omove, [XO(XH)], XI(XH), XO(XH)), \{copy})"
  let dst = "Mkfunction(\{sg}, [XO(XH), XH], int_of_num(8), \{code}, XI(XH))"
  let result = rtlgen_function_check("rtlgen_transl_function(\{rtlgen_function_order}, \{src}) == OK(\{dst})")
  let spec = @drule.match_mp(@compcert_backend.thm("rtlgen_transl_function_charact"))(result)
  assert_true(@basics.aconv(@kernel.concl(spec), @common.tm("rtlgen_tr_function(\{src}, \{dst})")))
  assert_true(@kernel.hyp(spec).is_empty())
}

///|
test "RTLgen translates a main returning 42 and keeps the external declaration and public symbols" {
  @compcert_backend.load()
  let body = "CminorSel_Sreturn(SOME(CminorSel_Eop(Ointconst(word(42)), CminorSel_Enil)))"
  let src = "CminorSel_Mkfunction(signature_main, NIL, NIL, int_of_num(0), \{body})"
  let exit = "ptree_set(XH, Ireturn(SOME(XH)), ptree_empty)"
  let code = "ptree_set(XO(XH), Iop(Ointconst(word(42)), NIL, XH, XH), \{exit})"
  let dst = "Mkfunction(signature_main, NIL, int_of_num(0), \{code}, XO(XH))"
  let ext = "Gfun(External(EF_external(\{@lib.coq_string("read_int")}, signature_main)))"
  let program = (main : String, ty : String) =>
    "(Mkprogram([(XH, \{ext}), (XO(XH), Gfun(Internal(\{main})))], [XO(XH)], XO(XH)) : Program[Fundef[\{ty}], Unit])"
  let input = program(src, "Cminorsel_function")
  let output = program(dst, "Rtl_function")
  ignore(rtlgen_function_check("rtlgen_transl_program(\{rtlgen_function_order}, \{input}) == OK(\{output})"))
}

///|
test "RTLgen omits the void result and reports missing variables" {
  @compcert_backend.load()
  let sg = "Mksignature(NIL, Xvoid, cc_default)"
  let src = "CminorSel_Mkfunction(\{sg}, NIL, NIL, int_of_num(0), CminorSel_Sreturn(NONE))"
  let dst = "Mkfunction(\{sg}, NIL, int_of_num(0), ptree_set(XH, Ireturn(NONE), ptree_empty), XH)"
  ignore(rtlgen_function_check("rtlgen_transl_function(\{rtlgen_function_order}, \{src}) == OK(\{dst})"))
  let ret = "CminorSel_Sreturn(SOME(CminorSel_Evar(XI(XH))))"
  let bad = "CminorSel_Mkfunction(signature_main, NIL, NIL, int_of_num(0), \{ret})"
  let error = @lib.coq_string("RTLgen: unbound variable ")
  ignore(rtlgen_function_check((
    $|rtlgen_transl_function(\{rtlgen_function_order}, \{bad}) == Error([MSG(\{error}), CTX(XI(XH))])
  )))
}
