// Closed computations for CompCert v3.18, RTLgen.v. See rtlgen.mbt
// for the license.

///|
fn rtlgen_test_check(goal : String, extra : Array[String]) -> Unit raise {
  let th = @compcert_backend.thm
  let defs = [
    "rtlgen_init_state", "rtlgen_st_nextnode", "rtlgen_st_nextreg", "rtlgen_st_code",
    "rtlgen_add_instr", "rtlgen_reserve_instr", "rtlgen_update_instr", "rtlgen_check_empty_node",
    "rtlgen_new_reg", "rtlgen_handle_error", "rtlgen_bind", "rtlgen_bind2", "rtlgen_ret", "rtlgen_error",
    "bind", "ptree_gsspec", "ptree_gempty", "pos_succ", "plt", "pos_to_num",
  ]
  let rules = (defs + extra).map(th) + [
    @lists.thm("MAP"), @pair.thm("FST"), @pair.thm("SND"), @ind_types.distinctness("positive"),
    @ind_types.injectivity("positive"), @ind_types.distinctness("option"), @ind_types.injectivity("option"),
    @ind_types.injectivity("res"), @ind_types.distinctness("res"),
    @theorems.thm("EXISTS_UNIQUE_REFL"), @class.thm("SELECT_REFL"),
  ]
  let eval = @equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(@simp.rewrite_conv(@list.List(rules))),
    @ind_types.match_conv, @equal.changed_conv(@ind_types.unwind_conv), @equal.beta_conv, @int.int_red_conv, @calc_num.num_red_conv,
  ])))
  let proof = @tactics.prove(@common.tm(goal), @tactics.conv_tac(eval))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}

///|
test "RTLgen reserves a loop header, emits its back edge and fills the header once" {
  @compcert_backend.load()
  let build = (
    #|rtlgen_bind(rtlgen_reserve_instr, (header : Positive) =>
    #|  rtlgen_bind(rtlgen_add_instr(Inop(header)), (body : Positive) => rtlgen_ret((header, body))))
  )
  let graph = "ptree_set(XH, Inop(XO(XH)), ptree_set(XO(XH), Inop(XH), ptree_empty))"
  let done = "Rtlgen_Mkstate(XH, XI(XH), \{graph})"
  rtlgen_test_check((
    $|rtlgen_bind2(\{build}, (header : Positive) => (body : Positive) =>
    $|  rtlgen_update_instr(header, Inop(body)), rtlgen_init_state) == OK((one, \{done}))
  ), [])
  let err = @lib.coq_string("RTLgen.update_instr")
  // Overwriting either node, or filling the unreserved next node, fails.
  for node in ["XH", "XO(XH)", "XI(XH)", "XO(XO(XH))"] {
    rtlgen_test_check("rtlgen_update_instr(\{node}, Ireturn(NONE), \{done}) == Error(msg(\{err}))", [])
  }
}

///|
test "RTLgen rolls back failed state changes and keeps successful ones" {
  @compcert_backend.load()
  let failed = (
    #|rtlgen_bind(rtlgen_new_reg, (r : Positive) =>
    #|  rtlgen_bind(rtlgen_add_instr(Ireturn(SOME(r))), (n : Positive) =>
    #|    rtlgen_update_instr(n, Inop(n))))
  )
  let retry = "rtlgen_ret(one)"
  let init = "rtlgen_init_state"
  rtlgen_test_check("rtlgen_handle_error(\{failed}, \{retry}, \{init}) == OK((one, \{init}))", [])
  let expected = "Rtlgen_Mkstate(XO(XH), XH, ptree_empty)"
  rtlgen_test_check("rtlgen_handle_error(rtlgen_new_reg, rtlgen_ret(XI(XH)), \{init}) == OK((XH, \{expected}))", [])
}
