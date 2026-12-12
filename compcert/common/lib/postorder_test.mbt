// Kernel computation of Postorder's renaming on a closed graph.

///|
test "Postorder numbers a branch and join in increasing successor order" {
  @lib.load()
  let thm = @lib.thm
  // Node 1 lists its successors as 5, 3. Both lead to 7. Node 2 is dead.
  let graph = (
    #|ptree_of_list([(XH, [XI(XO(XH)), XI(XH)]),
    #|  (XO(XH), NIL), (XI(XH), [XI(XI(XH))]),
    #|  (XI(XO(XH)), [XI(XI(XH))]), (XI(XI(XH)), NIL)])
  )
  // The traversal finishes nodes 7, 3, 5, 1 in that order.
  let numbering = "ptree_of_list([(XI(XI(XH)), XH), (XI(XH), XO(XH)), (XI(XO(XH)), XI(XH)), (XH, XO(XO(XH)))])"
  let rules = [
    "postorder_postorder", "postorder_init_state", "postorder_transition",
    "postorder_gr", "postorder_wrk", "postorder_map", "postorder_next",
    "sort_sort", "sort_iter_merge", "sort_merge_stack", "sort_merge_list_to_stack",
    "sort_merge", "positiveord_leb", "plt", "pos_to_num", "pos_succ",
    "ptree_of_list", "fold_left", "ptree_empty", "ptree_set", "ptree_set'", "ptree_set0",
    "ptree_get", "ptree_get'", "ptree_remove", "ptree_rem'", "ptree_node",
  ].map(thm) + [@pair.thm("FST"), @pair.thm("SND")]
  let reduce = @equal.repeatc(@equal.changed_conv(@equal.thenc(
    @simp.rewrite_conv(@list.List(rules)),
    @calc_num.num_reduce_conv,
  )))
  let unroll = @drule.match_mp(thm("wfiter_unroll_iterate"))(
    @bool.conj(thm("postorder_lt_state_wf"), thm("postorder_transition_decreases")),
  )
  // Reduce each transition before unfolding the next call.
  let step = @equal.thenc(@simp.rewr_conv(unroll), reduce)
  let eval = @equal.thenc(reduce, @equal.repeatc(step))
  let result = eval(@lib.tm("postorder_postorder(\{graph}, XH)"))
  let expected = reduce(@lib.tm(numbering))
  let actual = @kernel.rand(@kernel.concl(result))
  guard @basics.aconv(actual, @kernel.rand(@kernel.concl(expected))) else {
    raise Failure("unexpected Postorder result: " + @lib.show(actual))
  }
  let computation = @kernel.trans(result, @equal.sym(expected))
  assert_true(@kernel.hyp(computation).is_empty())
  assert_true(@kernel.frees(@kernel.concl(computation)).is_empty())
}
