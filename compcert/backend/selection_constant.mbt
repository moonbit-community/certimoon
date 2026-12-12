// Selection.v, sel_constant, and the constant case of sel_expr_correct.
// See selection.mbt for the license. Only symbol preservation is needed,
// and the target produces exactly the same value for every constructor.

///|
fn define_selection_constant() -> Unit raise {
  def("selection_sel_constant", (
    #|selection_sel_constant(Cminor_Ointconst(i)) == CminorSel_Eop(Ointconst(i), CminorSel_Enil) &&
    #|selection_sel_constant(Cminor_Ofloatconst(f)) == CminorSel_Eop(Ofloatconst(f), CminorSel_Enil) &&
    #|selection_sel_constant(Cminor_Osingleconst(s)) == CminorSel_Eop(Osingleconst(s), CminorSel_Enil) &&
    #|selection_sel_constant(Cminor_Olongconst(l)) == selectlong_longconst(l) &&
    #|selection_sel_constant(Cminor_Oaddrsymbol(id, ofs)) == selectop_addrsymbol(id, ofs) &&
    #|selection_sel_constant(Cminor_Oaddrstack(ofs)) == selectop_addrstack(ofs)
  ))
}

///|
fn prove_selection_constant() -> Unit raise {
  let op = @bool.conjuncts_rule(thm("cminorsel_eval_expr_rules")).to_array()[1]
  let nil = @bool.conjunct1(thm("cminorsel_eval_exprlist_rules"))
  lemma("selection_sel_constant_correct", (
    #|∀ ge : Cminor_genv, ∀ tge : Cminorsel_genv,
    #|(∀ id : Positive, genv_find_symbol(tge, id) == genv_find_symbol(ge, id)) →
    #|  (∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, ∀ le : Cminorsel_letenv, ∀ c : Cminor_constant, ∀ v : Val,
    #|    cminor_eval_constant(ge, sp, c) == SOME(v) → cminorsel_eval_expr(tge, sp, e, m, le, selection_sel_constant(c), v))
  ), seq([
    @tactics.gen_tac, @tactics.gen_tac, @tactics.disch_tac, @tactics.repeat_tac(@tactics.gen_tac),
    cases_on("c", "Cminor_constant", "cminor_constant"), rw([thm("selection_sel_constant"),
      thm("cminor_eval_constant"), @ind_types.injectivity("option"), thm("selectop_addrsymbol"), thm("selectop_addrstack")]),
    @tactics.disch_then(h => @tactics.subst1_tac(@equal.sym(h))), rw([thm("selectlong_eval_longconst")]),
    @tactics.match_mp_tac(op), @tactics.exists_tac(@common.tm("(NIL : List[Val])")),
    @simp.asm_rewrite_tac(@list.List([nil, thm("eval_operation"), thm("eval_operation_with_symbols"),
      thm("genv_symbol_address")])),
  ]))
}
