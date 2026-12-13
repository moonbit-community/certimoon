// Kernel computation and a closed instance of Debugvar correctness.

///|
fn debugvar_test_functions() -> (String, String) {
  let set = "Linear_Lbuiltin(EF_debug(XO(XH), XH, NIL), [BA(R(R10))], BR_none)"
  let start = "Linear_Lbuiltin(EF_debug(XI(XH), XH, NIL), [BA(R(R10))], BR_none)"
  let stop = "Linear_Lbuiltin(EF_debug(XO(XO(XH)), XH, NIL), NIL, BR_none)"
  let overwrite = "Linear_Lop(Ointconst(integers_zero), NIL, R10)"
  let label = "Linear_Llabel(XO(XH))"
  let make = (code : Array[String]) =>
    "Linear_Mkfunction(signature_main, int_of_num(0), [\{code.join(", ")}])"
  (
    make([set, overwrite, label, "Linear_Lreturn"]),
    make([set, start, overwrite, stop, label, "Linear_Lreturn"]),
  )
}

///|
fn debugvar_test_positive(n : UInt64) -> String {
  if n == 1 {
    "XH"
  } else {
    let ctor = if n % 2 == 0 { "XO" } else { "XI" }
    "\{ctor}(\{debugvar_test_positive(n / 2)})"
  }
}

///|
fn debugvar_compute_function(source : String, expected : String) -> @kernel.Thm raise {
  let th = @compcert_backend.thm
  let tm = @common.tm
  let limit = debugvar_test_positive(1000000000000)
  let previous = debugvar_test_positive(999999999999)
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
  // The analysis makes one change and is then stable. Unfold at those
  // two binary counts so compute never expands the trillion-step fuel.
  let unfold_at = (count : String) => @simp.rewrite_rule(@list.List([
    th("positive_distinct"), @equal.gsym(th("positive_distinct")),
    th("pos_pred"), th("pos_pred_double"),
  ]))(@bool.ispecl(@list.List([tm("(step : (A) -> Sum[B, A])"), tm(count)]), th("primiter_iter_unfold")))
  let equations = [
    "debugvar_ana_function", "debugvar_ana_iter", "debugvar_ana_code",
    "debugvar_get_label", "debugvar_update_label", "debugvar_top",
    "debugvar_kill", "debugvar_kill_res", "debugvar_kill_at_call", "debugvar_arg_no_overlap", "loc_diff",
    "debugvar_set_debug_info", "debugvar_set_state", "debugvar_join", "debugvar_join2",
    "debugvar_transf_code", "debugvar_skip_debug_setvar",
    "debugvar_delta_state", "debugvar_diff",
    "debugvar_diff2", "debugvar_add_delta_ranges", "debugvar_add_start_range",
    "debugvar_add_end_range", "linear_fn_sig", "linear_fn_stacksize", "linear_fn_code",
    "ptree_empty", "ptree_get", "ptree_get'", "ptree_set", "ptree_set'", "ptree_set0",
  ].map(th)
  let represented = @simp.rewrite_rule(@list.List([th("debugvar_safe_builtin_arg")]))(
    @bool.ispec(tm("BA(R(R10))"), @bool.conjunct1(th("debugvar_debuginfo_fields"))),
  )
  let rules = equations + [
    @simp.rewrite_rule(@list.List([binary]))(th("primiter_iterate")),
    unfold_at(limit), unfold_at(previous), represented,
    @pair.thm("FST"), @pair.thm("SND"), @lists.thm("ITLIST"), @lists.thm("FILTER"),
  ]
  // The compiled match expressions are large. Rewrite their case
  // equations lazily alongside the compute rules for the small redexes.
  let matches = [
    "debugvar_transf_function", "debugvar_transfer", "debugvar_transf_code_rec",
    "debugvar_is_debug_setvar", "debugvar_is_builtin_debug_setvar",
    "debugvar_normalize_debug", "debugvar_normalize_debug_1",
  ].map(th)
  let cs = @compute.bool_compset(())
  @compute.add_thms(@list.List(rules), cs)
  let redex = @equal.orelsec(
    compute_redex(cs),
    @equal.changed_conv(@simp.once_rewrite_conv(@list.List(matches))),
  )
  // In ana_code, each transfer produces both the next label map and the
  // next availability set. Evaluate this pair once before substituting
  // it at the two projections in the recursive call.
  fn step(t : @kernel.Term) -> @kernel.Thm raise {
    if t is Comb(Comb(Const("LET", _), _), _) {
      let bound = @equal.rand_conv(@equal.top_depth_conv(step))(t)
      @kernel.trans(bound, redex(@kernel.rand(@kernel.concl(bound))))
    } else {
      redex(t)
    }
  }
  let eval = @equal.top_depth_conv(step)
  let analysis = eval(tm("debugvar_ana_function(\{source})"))
  let unfold = @simp.rewrite_conv(@list.List([th("debugvar_transf_function"), analysis]))
  let apply = @equal.thenc(unfold, eval)
  let result = apply(tm("debugvar_transf_function(\{source})"))
  if !@basics.aconv(@kernel.rand(@kernel.concl(result)), tm("OK(\{expected})")) {
    raise Failure("unexpected Debugvar result " + @common.show(@kernel.concl(result)))
  }
  result
}

///|
test "Debugvar ends the range when an operation overwrites its register" {
  @compcert_backend.load()
  let (source, expected) = debugvar_test_functions()
  let result = debugvar_compute_function(source, expected)
  assert_true(@kernel.hyp(result).is_empty())
}

///|
test "a closed Linear program has a Debugvar forward simulation" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let (source, expected) = debugvar_test_functions()
  let program = (main : String) => "(Mkprogram([(XH, Gfun(Internal(\{main})))], [XH], XH) : Linear_program)"
  let p = program(source)
  let tp = program(expected)
  let function = debugvar_compute_function(source, expected)
  let success = @tactics.prove(
    @common.tm("debugvar_transf_program(\{p}) == OK(\{tp})"),
    @simp.rewrite_tac(@list.List([
      th("debugvar_transf_program"), th("transform_partial_program"),
      th("transform_partial_program2"), th("prog_defs"), th("prog_public"),
      th("prog_main"), th("transf_globdefs"), th("debugvar_transf_fundef"),
      th("transf_partial_fundef"), function, th("bind"),
    ])),
  )
  let matched = @drule.match_mp(th("debugvar_transf_program_match"))(success)
  let correct = @drule.match_mp(th("debugvar_transf_program_correct"))(matched)
  let expected = @common.tm("smallstep_forward_simulation(linear_semantics(\{p}), linear_semantics(\{tp}))")
  assert_true(@kernel.frees(@kernel.concl(correct)).is_empty())
  assert_true(@kernel.hyp(correct).is_empty())
  assert_true(@basics.aconv(@kernel.concl(correct), expected))
}
