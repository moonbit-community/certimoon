// SelectOpproof.v, common infrastructure for InvEval and the case
// analysis of the smart constructors. See selectop.mbt for the license.

///|
/// Split the ordered patterns of one match, ending with its default.
/// On success the pattern equation exposes the operand syntax. A later
/// arm is proved for all of its inputs, even if an earlier arm overlaps.
fn selectop_match(branches : Array[@tactics.Tactic]) -> @tactics.Tactic raise {
  let split = @simp.pure_once_rewrite_tac(@list.List([@define.thm("MATCH_SEQPATTERN")]))
  let unpack = @simp.rewrite_rule(@list.List([
    @pair.thm("_UNGUARDED_PATTERN"), @pair.thm("GEQ_DEF"), @pair.thm("PAIR_EQ"),
  ]))
  let success = @tactics.pop_assum(h => @tactics.strip_assume_tac(unpack(h)))
  let mut rest = seq([rw([]), branches[branches.length() - 1]])
  for i = branches.length() - 2; i >= 0; i = i - 1 {
    rest = seq([split, @tactics.thenl(@class.cond_cases_tac, @list.List([
      seq([success, subst_vars(), rw([]), branches[i]]),
      seq([@tactics.pop_assum(_ => @tactics.all_tac), rest]),
    ]))])
  }
  rest
}

///|
fn prove_selectop_inversion() -> Unit raise {
  let cases = @bool.conjuncts_rule(thm("cminorsel_eval_expr_cases")).to_array()
  let inv = (idx : Int, ty : String) => seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.conv_tac(@equal.land_conv(@simp.once_rewrite_conv(@list.List([cases[idx]])))),
    rw([@ind_types.distinctness(ty), @ind_types.injectivity(ty)]),
    @tactics.conv_tac(@equal.depth_conv(@equal.changed_conv(@ind_types.unwind_conv))),
    rw([]),
  ])
  let list = "cminorsel_eval_exprlist(ge, sp, e, m, le, "
  let eval = selectop_eval
  let ctx = cminorsel_eval_context
  lemma("selectop_eval_nil", ctx +
    "∀ vl : List[Val], \{list}CminorSel_Enil, vl) == (vl == NIL)",
    inv(1, "cminorsel_exprlist"))
  lemma("selectop_eval_cons", ctx + (
    #|∀ a : Cminorsel_expr, ∀ al : Cminorsel_exprlist, ∀ vl : List[Val],
    $|\{list}CminorSel_Econs(a, al), vl) ==
    $|  (∃ x : Val, ∃ xs : List[Val], vl == CONS(x, xs) && \{eval}a, x) && \{list}al, xs))
  ), inv(1, "cminorsel_exprlist"))
  lemma("selectop_eval_op", ctx + (
    #|∀ op : Operation, ∀ al : Cminorsel_exprlist, ∀ v : Val,
    $|\{eval}CminorSel_Eop(op, al), v) ==
    $|  (∃ vl : List[Val], \{list}al, vl) && eval_operation(ge, sp, op, vl, m) == SOME(v))
  ), inv(0, "cminorsel_expr"))
  lemma("selectop_eval_load", ctx + (
    #|∀ chunk : Memory_chunk, ∀ addr : Addressing, ∀ al : Cminorsel_exprlist, ∀ v : Val,
    $|\{eval}CminorSel_Eload(chunk, addr, al), v) ==
    $|  (∃ vl : List[Val], ∃ p : Val, \{list}al, vl) && eval_addressing(ge, sp, addr, vl) == SOME(p) &&
    #|    mem_loadv(chunk, m, p) == SOME(v))
  ), inv(0, "cminorsel_expr"))
}

///|
fn prove_selectop_arities() -> Unit raise {
  let eval = selectop_eval
  let ctx = cminorsel_eval_context + "∀ op : Operation, ∀ v : Val, "
  let op = "eval_operation(ge, sp, op, "
  let rules = [thm("selectop_eval_op"), thm("selectop_eval_cons"), thm("selectop_eval_nil")]
  let invert = seq([
    rw(rules), @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.conv_tac(@equal.depth_conv(@equal.changed_conv(@ind_types.unwind_conv))),
    rw([]), op_meson([]),
  ])
  lemma("selectop_eval_nullary", ctx + (
    $|\{eval}CminorSel_Eop(op, CminorSel_Enil), v) == (\{op}NIL, m) == SOME(v))
  ), invert)
  lemma("selectop_eval_unary", ctx + (
    #|∀ a : Cminorsel_expr,
    $|\{eval}CminorSel_Eop(op, CminorSel_Econs(a, CminorSel_Enil)), v) ==
    $|  (∃ x : Val, \{eval}a, x) && \{op}[x], m) == SOME(v))
  ), invert)
  lemma("selectop_eval_binary", ctx + (
    #|∀ a : Cminorsel_expr, ∀ b : Cminorsel_expr,
    $|\{eval}CminorSel_Eop(op, CminorSel_Econs(a, CminorSel_Econs(b, CminorSel_Enil))), v) ==
    $|  (∃ x : Val, ∃ y : Val, \{eval}a, x) && \{eval}b, y) && \{op}[x, y], m) == SOME(v))
  ), invert)
}

///|
fn selectop_eval_rules() -> Array[@kernel.Thm] raise {
  [thm("selectop_eval_nullary"), thm("selectop_eval_unary"), thm("selectop_eval_binary"),
    thm("eval_operation"), thm("eval_operation_with_symbols"), @ind_types.injectivity("option")]
}
