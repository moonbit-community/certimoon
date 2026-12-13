// Kernel computations of forward and backward Kildall on Boolean lattices.

///|
fn kildall_test_eval(steps : Int, extra? : Array[@kernel.Thm] = []) -> @equal.Conv raise {
  let th = @compcert_backend.thm
  let tm = @common.tm
  let limit = debugvar_test_positive(1000000000000)
  let binary = @tactics.prove(tm("primiter_num_iterations == \{limit}"), @tactics.every(@list.List([
    @tactics.match_mp_tac(th("pos_to_num_inj")),
    @simp.rewrite_tac(@list.List([th("primiter_num_iterations"), th("pos_to_num_of_succ_nat"), th("pos_to_num")])),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
  ])))
  let fuel_rules = [@simp.rewrite_rule(@list.List([binary]))(th("primiter_iterate"))]
  for i in 0..<steps {
    let count = debugvar_test_positive(1000000000000 - i.to_uint64())
    let unfold = @bool.ispecl(@list.List([tm("(step : (A) -> Sum[B, A])"), tm(count)]), th("primiter_iter_unfold"))
    fuel_rules.push(@simp.rewrite_rule(@list.List([
      th("positive_distinct"), @equal.gsym(th("positive_distinct")), th("pos_pred"), th("pos_pred_double"),
    ]))(unfold))
  }
  let rules = [
    "kildall_fixpoint", "kildall_fixpoint_from", "kildall_start_state",
    "kildall_backward_fixpoint", "kildall_fixpoint_nodeset", "kildall_start_state_nodeset",
    "kildall_backward_fixpoint_allnodes", "kildall_fixpoint_allnodes", "kildall_start_state_allnodes",
    "kildall_nodeset_all_nodes", "kildall_nodeset_backward_pick",
    "kildall_make_predecessors", "kildall_add_successors", "kildall_successors_list",
    "kildall_exit_points", "kildall_sequential_node",
    "kildall_aval", "kildall_worklist", "kildall_visited", "kildall_update",
    "kildall_abstr_value", "kildall_propagate_succ", "kildall_propagate_succ_list",
    "kildall_step", "kildall_nodeset_forward_pick", "pmap_get",
    "pheap_empty_rep", "pheap_insert_rep", "pheap_deletemax_rep",
    "pheap_findmax", "pheap_r_findmax", "pheap_r_deletemax", "pheap_r_partition", "pheap_r_insert",
    "pheap_deletemin_rep", "pheap_findmin", "pheap_r_findmin", "pheap_r_deletemin", "pheap_in", "pheap_r_in",
    "ptree_fold", "ptree_fold'", "prev", "prev_append",
    "lboolean_beq", "lboolean_lub", "lboolean_bot", "ptree_empty", "ptree_of_list", "fold_left",
    "ptree_get", "ptree_get'", "ptree_set", "ptree_set'", "ptree_set0",
    "plt", "pos_to_num", "positive_inj", "positive_distinct",
  ].map(th) + fuel_rules + extra + [@lists.thm("EX"), @pair.thm("FST"), @pair.thm("SND"), @pair.thm("LET_DEF")]
  let cs = @compute.bool_compset(())
  @compute.add_thms(@list.List(rules), cs)
  // top_depth_conv already visits each subterm. A recursive fallback
  // here would rescan the entire analysis after each failed reduction.
  @equal.top_depth_conv(@equal.orelsec(
    compute_redex(cs),
    @equal.orelsec(
      @equal.changed_conv(@simp.general_rewrite_conv(false, c => c, @simp.basic_net(), @list.List(rules))),
      @calc_num.num_red_conv,
    ),
  ))
}

///|
fn kildall_test_result(eval : @equal.Conv, fixpoint : String, lookups : Array[(String, String)]) -> Unit raise {
  let tm = @common.tm
  let computed = eval(tm(fixpoint))
  let answer = @kernel.rand(@kernel.concl(computed))
  let (head, args) = @basics.strip_comb(answer)
  assert_true(@kernel.hyp(computed).is_empty())
  assert_true(@basics.aconv(head, tm("(SOME : ((Bool, Ptree_tree[Bool])) -> Option[(Bool, Ptree_tree[Bool])])")))
  let map = args.to_array()[0]
  for (node, expected) in lookups {
    let get = @basics.list_mk_comb(tm("(pmap_get : (Positive, (Bool, Ptree_tree[Bool])) -> Bool)"), @list.List([tm(node), map]))
    let lookup = eval(get)
    assert_true(@kernel.hyp(lookup).is_empty())
    assert_true(@basics.aconv(@kernel.rand(@kernel.concl(lookup)), tm(expected)))
  }
}

///|
test "Kildall finds four reachable nodes in a five-node graph" {
  @compcert_backend.load()
  // 1 branches to 2 and 3. Both lead to 4. Node 5 has code but no
  // predecessor. Successor lists are the code payloads.
  let code = "ptree_of_list([(XH, [XO(XH), XI(XH)]), (XO(XH), [XO(XO(XH))]), (XI(XH), [XO(XO(XH))]), (XO(XO(XH)), NIL), (XI(XO(XH)), NIL)])"
  let fixpoint = (
    $|kildall_fixpoint(lboolean_beq, lboolean_bot, lboolean_lub,
    $| pheap_empty, pheap_insert, kildall_nodeset_forward_pick,
    $| \{code}, (ns : List[Positive]) => ns,
    $| (pc : Positive) => (v : Bool) => v, XH, T)
  )
  kildall_test_result(kildall_test_eval(5), fixpoint,
    [("XH", "T"), ("XO(XH)", "T"), ("XI(XH)", "T"), ("XO(XO(XH))", "T"), ("XI(XO(XH))", "F")])
}

///|
test "Kildall backward reaches an exitless loop and handles a missing successor" {
  @compcert_backend.load()
  let eval = kildall_test_eval(6)
  let tm = @common.tm
  // 1 → 2 → 1 never reaches a return. 4 → 3 targets a smaller PC
  // without code. Only 1 and 4 seed the efficient solver's worklist.
  let code = "ptree_of_list([(XH, [XO(XH)]), (XO(XH), [XH]), (XO(XO(XH)), [XI(XH)])])"
  let graph = "\{code}, (ns : List[Positive]) => ns"
  let exits = "kildall_exit_points(pheap_empty, pheap_insert, \{graph})"
  for (node, expected) in [("XH", "T"), ("XO(XH)", "F"), ("XI(XH)", "F"), ("XO(XO(XH))", "T")] {
    let check = eval(tm("pheap_in(\{node}, \{exits})"))
    assert_true(@kernel.hyp(check).is_empty())
    assert_true(@basics.aconv(@kernel.rand(@kernel.concl(check)), tm(expected)))
  }
  let fixpoint = (
    $|kildall_backward_fixpoint(lboolean_beq, lboolean_bot, lboolean_lub,
    $| pheap_empty, pheap_insert, kildall_nodeset_backward_pick, pheap_in, \{graph},
    $| (pc : Positive) => (v : Bool) => pc == XH || v)
  )
  kildall_test_result(eval, fixpoint, [("XH", "T"), ("XO(XH)", "T"), ("XI(XH)", "F"), ("XO(XO(XH))", "F")])
  // Starting at all reversed nodes also runs transfer at the absent
  // successor 3. This variant permits it to generate a non-bottom value.
  let allnodes = (
    $|kildall_backward_fixpoint_allnodes(lboolean_beq, lboolean_bot, lboolean_lub,
    $| pheap_insert, kildall_nodeset_backward_pick, kildall_nodeset_all_nodes, \{graph},
    $| (pc : Positive) => (v : Bool) => pc == XH || pc == XI(XH) || v)
  )
  kildall_test_result(eval, allnodes, [("XH", "T"), ("XO(XH)", "T"), ("XI(XH)", "F"), ("XO(XO(XH))", "T")])
}
