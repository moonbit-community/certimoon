// Kernel evaluation of the v3.18 total Tunneling pass.

///|
fn tunneling_test_eval() -> @equal.Conv raise {
  let th = @compcert_backend.thm
  let rules = [
    "tunneling_tunnel_program", "transform_program", "tunneling_tunnel_fundef",
    "transf_fundef", "tunneling_tunnel_function", "tunneling_tunnel_block",
    "tunneling_tunnel_instr", "tunneling_record_gotos", "tunneling_record_branches",
    "tunneling_record_branch", "tunneling_record_conds_1", "tunneling_record_cond",
    "unionfind_ptree_repr_empty", "unionfind_ptree_repr_union_cases",
    "ltl_fn_sig", "ltl_fn_code", "ltl_fn_entrypoint", "ltl_fn_stacksize",
    "prog_defs", "prog_public", "prog_main", "transform_program_globdef",
    "ptree_of_list", "fold_left", "ptree_empty", "ptree_fold", "ptree_fold'",
    "ptree_set", "ptree_set'", "ptree_set0", "ptree_remove", "ptree_rem'", "ptree_node",
    "ptree_map1", "ptree_map1'", "prev", "prev_append", "positive_inj", "positive_distinct",
  ].map(th) + [
    @equal.gsym(th("positive_distinct")), @pair.thm("FST"), @pair.thm("SND"),
    @lists.thm("MAP"), @class.thm("COND_CLAUSES"),
  ]
  let cs = @compute.bool_compset(())
  @compute.add_thms(@list.List(rules), cs)
  let rewrite = @equal.orelsec(
    compute_redex(cs), @equal.changed_conv(@simp.once_rewrite_conv(@list.List(rules))),
  )
  let reduce = @equal.top_depth_conv(rewrite)
  let unroll = @simp.rewr_conv(th("tunneling_record_conds_unroll"))
  let eval_conds = (t : @kernel.Term) => {
    let eq = unroll(t)
    // Evaluate the flag before reducing the recursive branch.
    let test_flag = @equal.rator_conv(@equal.rator_conv(@equal.rand_conv(reduce)))
    let first = test_flag(@kernel.rand(@kernel.concl(eq)))
    let branch = @equal.changed_conv(@simp.rewrite_conv(@list.List([@class.thm("COND_CLAUSES")])))(
      @kernel.rand(@kernel.concl(first)))
    @kernel.trans(eq, @kernel.trans(first, branch))
  }
  @equal.top_depth_conv(@equal.orelsec(rewrite, eval_conds))
}

///|
test "Tunneling collapses two conditional targets through a branch chain" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let n2 = "XO(XH)"
  let n3 = "XI(XH)"
  let n4 = "XO(XO(XH))"
  let entry = "XI(XO(XH))"
  let clear = "Lop(Ointconst(integers_zero), NIL, R10)"
  let ret = "[\{clear}, Lreturn]"
  let cond = "[Lcond(Ccompimm(Ceq, integers_zero), [R10], \{n2}, \{n3})]"
  let program = (dst : String, b1 : String, b2 : String, b3 : String) => (
    $|(Mkprogram([(XH, Gfun(Internal(Ltl_Mkfunction(signature_main, int_of_num(0),
    $| ptree_of_list([(XH, \{b1}), (\{n2}, \{b2}), (\{n3}, \{b3}), (\{n4}, \{ret}),
    $|   (\{entry}, [\{clear}, Lbranch(\{dst})])]), \{entry}))))],
    $| [XH], XH) : Ltl_program)
  )
  let source = program("XH", cond, "[Lbranch(\{n3})]", "[Lbranch(\{n4})]")
  let branch = "[Lbranch(\{n4})]"
  let target = program(n4, branch, branch, branch)
  let eval = tunneling_test_eval()
  let actual = eval(tm("tunneling_tunnel_program(\{source})"))
  let expected = eval(tm(target))
  guard @basics.aconv(@kernel.rand(@kernel.concl(actual)), @kernel.rand(@kernel.concl(expected))) else {
    raise Failure("unexpected Tunneling result: " + @common.show(@kernel.rand(@kernel.concl(actual))))
  }
  let result = @kernel.trans(actual, @equal.sym(expected))
  let matched = @simp.rewrite_rule(@list.List([result]))(
    @bool.ispec(tm(source), th("tunneling_transf_program_match")))
  assert_true(@basics.aconv(@kernel.concl(matched), tm("tunneling_match_prog(\{source}, \{target})")))
  assert_true(@kernel.hyp(matched).is_empty())
  let simulated = @bool.mp(
    @bool.ispecl(@list.List([tm(source), tm(target)]), th("tunneling_transf_program_correct")), matched)
  assert_true(@basics.aconv(@kernel.concl(simulated),
    tm("smallstep_forward_simulation(ltl_semantics(\{source}), ltl_semantics(\{target}))")))
  assert_true(@kernel.hyp(simulated).is_empty())
}
