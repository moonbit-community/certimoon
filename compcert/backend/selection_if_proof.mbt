// CompCert v3.18, backend/Selectionproof.v. See selection.mbt for the license.

///|
fn prove_selection_if_nolabel() -> Unit raise {
  let ctx = selection_if_params + "∀ ki : Ptree_tree[Unit], ∀ env : \{cmty_te}, ∀ cond : Cminor_expr, "
  let base = "selection_if_conversion_base(reloc, size, heuristic, ki, env, cond, "
  let stmts = ctx + (
    #|∀ ifso : Cminor_stmt, ∀ ifnot : Cminor_stmt, ∀ kont : Cminorsel_stmt, ∀ s : Cminorsel_stmt,
    #|selection_if_conversion(reloc, size, heuristic, ki, env, cond, ifso, ifnot, kont) == SOME(s) →
  )
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let none = @ind_types.distinctness("option")
  let some = @ind_types.injectivity("option")
  let diff = @ind_types.distinctness("selection_stmt_class")
  lemma("selection_if_conversion_base_nolabel", ctx + (
    #|∀ id : Positive, ∀ ifso : Cminor_expr, ∀ ifnot : Cminor_expr, ∀ kont : Cminorsel_stmt, ∀ s : Cminorsel_stmt,
    $|\{base}id, ifso, ifnot, kont) == SOME(s) → selection_target_nolabel(s)
  ), seq([
    gens, rw([thm("selection_if_conversion_base")]), @class.cond_cases_tac, rw([some, none]),
    @tactics.disch_tac, subst_vars(), rw([thm("selection_target_nolabel"), thm("cminorsel_find_label")]),
  ]))

  // The expression selected for a skipped branch reads the old value of
  // the common destination. Keep that fact with the classifier result.
  def("selection_if_branch", (
    #|∀ s : Cminor_stmt, ∀ id : Positive, ∀ a : Cminor_expr,
    #|selection_if_branch(s, id, a) ==
    #|  (selection_classify_stmt(s) == Selection_SCassign(id, a) ||
    #|   (selection_classify_stmt(s) == Selection_SCskip && a == Cminor_Evar(id)))
  ))
  let branch = thm("selection_if_branch")
  let classify = (s : String) => @tactics.struct_cases_tac(@bool.ispec(
    @common.tm("selection_classify_stmt((\{s} : Cminor_stmt))"), @ind_types.cases("selection_stmt_class")))
  lemma("selection_if_conversion_inv", stmts + (
    #|  (∃ id : Positive, ∃ a1 : Cminor_expr, ∃ a2 : Cminor_expr,
    #|    selection_if_branch(ifso, id, a1) && selection_if_branch(ifnot, id, a2) &&
    $|    \{base}id, a1, a2, kont) == SOME(s))
  ), seq([
    gens, rw([thm("selection_if_conversion"), branch]), classify("ifso"), classify("ifnot"),
    rw([diff, @ind_types.injectivity("selection_stmt_class"), none]),
    @tactics.try_tac(@class.cond_cases_tac), rw([none]), op_meson([]),
  ]))
  lemma("selection_if_branch_nolabel", (
    #|∀ s : Cminor_stmt, ∀ id : Positive, ∀ a : Cminor_expr,
    #|selection_if_branch(s, id, a) → selection_nolabel(s)
  ), seq([
    gens, rw([branch]), @tactics.strip_tac, @tactics.match_mp_tac(thm("selection_classify_stmt_nolabel")),
    @simp.asm_rewrite_tac(@list.List([diff])),
  ]))
  lemma("selection_if_conversion_nolabel", stmts +
    "  (selection_nolabel(ifso) && selection_nolabel(ifnot) && selection_target_nolabel(s))", seq([
    gens, @tactics.disch_then(h =>
      @tactics.strip_assume_tac(cminorgen_apply("selection_if_conversion_inv", [h]))),
    op_meson([thm("selection_if_branch_nolabel"), thm("selection_if_conversion_base_nolabel")]),
  ]))
}
