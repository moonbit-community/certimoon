// Kernel computation and a closed instance of Linearize correctness.

///|
fn linearize_test_fixture() -> (String, String, String) {
  let n2 = "XO(XH)"
  let n3 = "XI(XH)"
  let n4 = "XO(XO(XH))"
  let n5 = "XI(XO(XH))"
  let blocks = [
    "(XH, [Lop(Ointconst(integers_zero), NIL, R10), Lcond(Ccompimm(Ceq, integers_zero), [R10], \{n2}, \{n3})])",
    "(\{n2}, [Lbranch(\{n4})])",
    "(\{n3}, [Lbranch(\{n4})])",
    "(\{n4}, [Lreturn])",
    "(\{n5}, [Lreturn])",
  ]
  let source = "Ltl_Mkfunction(signature_main, int_of_num(0), ptree_of_list([\{blocks.join(", ")}]), XH)"
  // Node 2 follows the conditional, so the condition is inverted. Node 4
  // follows node 2, so only node 3 needs an explicit goto to node 4.
  let code = [
    "Linear_Llabel(XH)", "Linear_Lop(Ointconst(integers_zero), NIL, R10)",
    "Linear_Lcond(Ccompimm(Cne, integers_zero), [R10], \{n3})",
    "Linear_Llabel(\{n2})", "Linear_Llabel(\{n4})", "Linear_Lreturn",
    "Linear_Llabel(\{n3})", "Linear_Lgoto(\{n4})",
  ]
  let target = "Linear_Mkfunction(signature_main, int_of_num(0), [\{code.join(", ")}])"
  (source, target, "[XH, \{n2}, \{n4}, \{n3}]")
}

///|
fn linearize_test_program(fn_def : String, ty : String) -> String {
  "(Mkprogram([(XH, Gfun(Internal(\{fn_def})))], [XH], XH) : \{ty})"
}

///|
fn linearize_test_oracle(nodes : String) -> String {
  "((f : Ltl_function) => (reach : (Bool, Ptree_tree[Bool])) => \{nodes})"
}

///|
fn linearize_test_eval(steps? : Int = 5) -> @equal.Conv raise {
  let th = @compcert_backend.thm
  let tm = @common.tm
  let budget = 1000000000000UL
  let binary = @tactics.prove(
    tm("primiter_num_iterations == \{debugvar_test_positive(budget)}"),
    @tactics.every(@list.List([
      @tactics.match_mp_tac(th("pos_to_num_inj")),
      @simp.rewrite_tac(@list.List([
        th("primiter_num_iterations"), th("pos_to_num_of_succ_nat"), th("pos_to_num"),
      ])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
    ])),
  )
  let fuel_rules = [@simp.rewrite_rule(@list.List([binary]))(th("primiter_iterate"))]
  for i in 0..<steps {
    let count = debugvar_test_positive(budget - i.to_uint64())
    let unfold = @bool.ispecl(@list.List([tm("(step : (A) -> Sum[B, A])"), tm(count)]),
      th("primiter_iter_unfold"))
    fuel_rules.push(@simp.rewrite_rule(@list.List([
      th("positive_distinct"), @equal.gsym(th("positive_distinct")), th("pos_pred"), th("pos_pred_double"),
    ]))(unfold))
  }
  let rules = [
    "linearize_transf_program", "linearize_transf_fundef", "linearize_transf_function",
    "linearize_enumerate", "linearize_reachable", "linearize_reachable_aux",
    "linearize_nodeset_of_list", "linearize_check_reachable_aux", "linearize_check_reachable",
    "linearize_linearize_node", "linearize_linearize_body", "linearize_linearize_block",
    "linearize_add_branch", "linearize_starts_with", "ltl_successors_block",
    "ltl_fn_code", "ltl_fn_entrypoint", "ltl_fn_sig", "ltl_fn_stacksize",
    "transform_partial_program", "transform_partial_program2", "transf_globdefs",
    "transf_partial_fundef", "prog_defs", "prog_public", "prog_main", "bind",
    "list_fold_right_eq", "msg", "negate_condition", "negate_comparison",
    "kildall_fixpoint", "kildall_fixpoint_from", "kildall_start_state",
    "kildall_aval", "kildall_worklist", "kildall_visited", "kildall_update",
    "kildall_abstr_value", "kildall_propagate_succ", "kildall_propagate_succ_list",
    "kildall_step", "kildall_nodeset_forward_pick", "pmap_get",
    "pheap_empty_rep", "pheap_insert_rep", "pheap_deletemax_rep",
    "pheap_findmax", "pheap_r_findmax", "pheap_r_deletemax", "pheap_r_partition", "pheap_r_insert",
    "pset_empty", "pset_add", "pset_mem", "lboolean_beq", "lboolean_lub", "lboolean_bot",
    "ptree_empty", "ptree_of_list", "fold_left", "ptree_fold", "ptree_fold'", "prev", "prev_append",
    "ptree_get", "ptree_get'", "ptree_set", "ptree_set'", "ptree_set0",
    "plt", "pos_to_num", "positive_inj", "positive_distinct",
  ].map(th) + fuel_rules + [
    @pair.thm("FST"), @pair.thm("SND"), @pair.thm("LET_DEF"),
    @ind_types.distinctness("option"), @equal.gsym(@ind_types.distinctness("option")),
    @equal.gsym(th("positive_distinct")),
  ]
  let cs = @compute.bool_compset(())
  @compute.add_thms(@list.List(rules), cs)
  @equal.top_depth_conv(@equal.orelsec(
    compute_redex(cs),
    @equal.orelsec(
      @equal.changed_conv(@simp.once_rewrite_conv(@list.List(rules))),
      @equal.changed_conv(@calc_num.num_reduce_conv),
    ),
  ))
}

///|
fn linearize_test_computation(eval : @equal.Conv, term : String, expected : String) -> @kernel.Thm raise {
  let result = eval(@common.tm(term))
  let answer = eval(@common.tm(expected))
  let actual = @kernel.rand(@kernel.concl(result))
  guard @basics.aconv(actual, @kernel.rand(@kernel.concl(answer))) else {
    raise Failure("unexpected Linearize result: " + @common.show(actual))
  }
  let computation = @kernel.trans(result, @equal.sym(answer))
  assert_true(@kernel.hyp(computation).is_empty())
  assert_true(@kernel.frees(@kernel.concl(computation)).is_empty())
  computation
}

///|
test "Linearize inverts a branch, elides a goto and drops an unreachable node" {
  @compcert_backend.load()
  let (f, tf, nodes) = linearize_test_fixture()
  let source = linearize_test_program(f, "Ltl_program")
  let target = linearize_test_program(tf, "Linear_program")
  let oracle = linearize_test_oracle(nodes)
  ignore(linearize_test_computation(linearize_test_eval(),
    "linearize_transf_program(\{oracle}, \{source})", "OK(\{target})"))
}

///|
test "Linearize rejects an enumeration missing a reachable node" {
  @compcert_backend.load()
  let (f, _, _) = linearize_test_fixture()
  let oracle = linearize_test_oracle("[XH, XO(XH), XO(XO(XH))]")
  let error = @lib.coq_string("Linearize: wrong enumeration")
  let eval = linearize_test_eval()
  ignore(linearize_test_computation(eval, "linearize_transf_function(\{oracle}, \{f})",
    "(Error(msg(\{error})) : Res[Linear_function])"))
  let source = linearize_test_program(f, "Ltl_program")
  let prefix = @lib.coq_string("In function ")
  let separator = @lib.coq_string(": ")
  ignore(linearize_test_computation(eval, "linearize_transf_program(\{oracle}, \{source})",
    "(Error(CONS(MSG(\{prefix}), CONS(CTX(XH), CONS(MSG(\{separator}), msg(\{error}))))) : Res[Linear_program])"))
}

///|
test "Linearize has a forward simulation on the closed branching program" {
  @compcert_backend.load()
  let (f, tf, nodes) = linearize_test_fixture()
  let source = linearize_test_program(f, "Ltl_program")
  let target = linearize_test_program(tf, "Linear_program")
  let oracle = linearize_test_oracle(nodes)
  let transform = linearize_test_computation(linearize_test_eval(),
    "linearize_transf_program(\{oracle}, \{source})", "OK(\{target})")
  let matching = @drule.match_mp(@compcert_backend.thm("linearize_transf_program_match"))(transform)
  let correct = @drule.match_mp(@compcert_backend.thm("linearize_transf_program_correct"))(matching)
  let expected = @common.tm("smallstep_forward_simulation(ltl_semantics(\{source}), linear_semantics(\{target}))")
  assert_true(@kernel.hyp(correct).is_empty())
  assert_true(@kernel.frees(@kernel.concl(correct)).is_empty())
  assert_true(@basics.aconv(@kernel.concl(correct), expected))
}
