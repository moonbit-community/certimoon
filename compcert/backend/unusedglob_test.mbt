// Kernel computation for a closed RTL program with two dead definitions.

///|
fn unusedglob_test_programs() -> (String, String) {
  let call = "Icall(signature_main, INR(XO(XH)), NIL, XH, XO(XH))"
  let load = "Iload(Mint32, Aglobal(XI(XH), word(0)), NIL, XH, XI(XH))"
  let ret = "Ireturn(SOME(XH))"
  let main_code = "ptree_set(XI(XH), \{ret}, ptree_set(XO(XH), \{load}, ptree_set(XH, \{call}, ptree_empty)))"
  let callee_code = "ptree_set(XH, Iop(Ointconst(integers_zero), NIL, XH, XO(XH)), ptree_set(XO(XH), \{ret}, ptree_empty))"
  let fn_def = (code : String) =>
    "Gfun(Internal(Mkfunction(signature_main, NIL, int_of_num(0), \{code}, XH)))"
  let variable = "Gvar(Mkglobvar(one, [Init_int32(integers_zero)], F, F))"
  let main = "(XH, \{fn_def(main_code)})"
  let callee = "(XO(XH), \{fn_def(callee_code)})"
  let used = "(XI(XH), \{variable})"
  let dead_fn = "(XO(XO(XH)), \{fn_def(callee_code)})"
  let dead_var = "(XI(XO(XH)), \{variable})"
  (
    "(Mkprogram([\{main}, \{dead_fn}, \{callee}, \{dead_var}, \{used}], [XH], XH) : Program[Fundef[Rtl_function], Unit])",
    "(Mkprogram([\{main}, \{callee}, \{used}], [XH], XH) : Program[Fundef[Rtl_function], Unit])",
  )
}

///|
fn unusedglob_compute_program(source : String, expected : String) -> @kernel.Thm raise {
  let th = @compcert_backend.thm
  let tm = @common.tm
  let budget = 1000000000000UL
  let limit = debugvar_test_positive(budget)
  let binary = @tactics.prove(
    tm("primiter_num_iterations == \{limit}"),
    @tactics.every(@list.List([
      @tactics.match_mp_tac(th("pos_to_num_inj")),
      @simp.rewrite_tac(@list.List([
        th("primiter_num_iterations"), th("pos_to_num_of_succ_nat"), th("pos_to_num"),
      ])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
    ])),
  )
  // Three identifiers are processed before the empty-worklist step.
  let unfold = []
  for n = 0UL; n < 4UL; n = n + 1UL {
    unfold.push(@simp.rewrite_rule(@list.List([
      th("positive_distinct"), @equal.gsym(th("positive_distinct")),
      th("pos_pred"), th("pos_pred_double"),
    ]))(@bool.ispecl(@list.List([
      tm("(step : (A) -> Sum[B, A])"), tm(debugvar_test_positive(budget - n)),
    ]), th("primiter_iter_unfold"))))
  }
  let equations = [
    "unusedglob_used_globals", "unusedglob_initial_workset", "unusedglob_w_seen",
    "unusedglob_w_todo", "unusedglob_add_workset", "unusedglob_addlist_workset",
    "unusedglob_add_ref_instruction", "unusedglob_add_ref_function",
    "unusedglob_add_ref_init_data", "unusedglob_add_ref_globvar",
    "unusedglob_filter_globdefs", "prog_defs", "prog_main", "prog_public", "prog_defmap",
    "fold_left", "ptree_of_list", "pset_empty", "pset_mem", "pset_add",
    "pset_remove", "pset_for_all", "ptree_remove", "ptree_rem'", "ptree_node",
    "ptree_empty", "ptree_get", "ptree_get'", "ptree_set", "ptree_set'", "ptree_set0",
    "ptree_fold", "ptree_fold'", "ptree_elements", "ptree_xelements'", "prev",
    "prev_append", "rtl_fn_code", "gvar_init", "positive_inj", "positive_distinct",
  ].map(th)
  let cs = @compute.bool_compset(())
  @compute.add_thms(@list.List(equations + unfold + [
    @simp.rewrite_rule(@list.List([binary]))(th("primiter_iterate")),
    @pair.thm("FST"), @pair.thm("SND"), @lists.thm("REVERSE"),
    @lists.thm("APPEND"), @lists.thm("MAP"), @lists.thm("ALL"),
    @ind_types.distinctness("option"), @equal.gsym(@ind_types.distinctness("option")),
    @equal.gsym(th("positive_distinct")),
  ]), cs)
  let matches = [
    "unusedglob_transform_program", "unusedglob_iter_step",
    "unusedglob_add_ref_definition", "unusedglob_ref_instruction",
    "unusedglob_global_defined", "globals_operation", "globals_addressing",
  ].map(th)
  let distinct = @ind_types.distinctness("option")
  let simplifications = matches + [
    distinct, @equal.gsym(distinct),
    th("positive_inj"), th("positive_distinct"), @equal.gsym(th("positive_distinct")),
  ]
  let eval = @equal.top_depth_conv(@equal.orelsec(
    compute_redex(cs),
    @equal.changed_conv(@simp.once_rewrite_conv(@list.List(simplifications))),
  ))
  let result = eval(tm("unusedglob_transform_program(\{source})"))
  let target = eval(tm("OK(\{expected})"))
  if !@basics.aconv(@kernel.rand(@kernel.concl(result)), @kernel.rand(@kernel.concl(target))) {
    raise Failure("unexpected Unusedglob result " + @common.show(@kernel.rand(@kernel.concl(result))))
  }
  @kernel.trans(result, @equal.sym(target))
}

///|
test "Unusedglob keeps main, its callee and the global it loads" {
  @compcert_backend.load()
  let (source, expected) = unusedglob_test_programs()
  let result = unusedglob_compute_program(source, expected)
  assert_true(@kernel.hyp(result).is_empty())
  assert_true(@kernel.frees(@kernel.concl(result)).is_empty())
}

///|
test "Unusedglob has a forward simulation on the closed RTL fixture" {
  @compcert_backend.load()
  let (source, target) = unusedglob_test_programs()
  let transform = unusedglob_compute_program(source, target)
  let matching = @drule.match_mp(@compcert_backend.thm("unusedglob_transf_program_match"))(transform)
  let correct = @drule.match_mp(@compcert_backend.thm("unusedglob_transf_program_correct"))(matching)
  let expected = @common.tm("smallstep_forward_simulation(rtl_semantics(\{source}), rtl_semantics(\{target}))")
  assert_true(@kernel.hyp(correct).is_empty())
  assert_true(@kernel.frees(@kernel.concl(correct)).is_empty())
  assert_true(@basics.aconv(@kernel.concl(correct), expected))
}
