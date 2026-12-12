// CompCert v3.18, backend/Selection.v and Selectionproof.v, conversion
// of conditions. See selection.mbt for the license.

///|
fn define_selection_condition() -> Unit raise {
  def("selection_condition_of_expr", (
    #|∀ a : Cminorsel_expr, selection_condition_of_expr(a) == (match a {
    #|  CminorSel_Eop(Ocmp(c), al) => (c, al);
    #|  other => (Ccompuimm(Cne, integers_zero), CminorSel_Econs(other, CminorSel_Enil))
    #|})
  ))
  // The two conversions share the Ocmp and default cases. Only the
  // conditional expression conversion descends through Econdition and Elet.
  let plain = (a : String) => {
    let pair = "selection_condition_of_expr(\{a})"
    "CminorSel_CEcond(FST(\{pair}), SND(\{pair}))"
  }
  rec_def("selection_condexpr_of_expr", thm("cminorsel_expr_recursion"), (
    $|(selection_condexpr_of_expr : (Cminorsel_expr) -> Cminorsel_condexpr)(CminorSel_Evar(id)) ==
    $|  \{plain("CminorSel_Evar(id)")} &&
    $|selection_condexpr_of_expr(CminorSel_Eop(op, al)) == \{plain("CminorSel_Eop(op, al)")} &&
    $|selection_condexpr_of_expr(CminorSel_Eload(chunk, addr, al)) == \{plain("CminorSel_Eload(chunk, addr, al)")} &&
    #|selection_condexpr_of_expr(CminorSel_Econdition(guard_expr, x, y)) ==
    #|  CminorSel_CEcondition(guard_expr, selection_condexpr_of_expr(x), selection_condexpr_of_expr(y)) &&
    #|selection_condexpr_of_expr(CminorSel_Elet(x, y)) == CminorSel_CElet(x, selection_condexpr_of_expr(y)) &&
    $|selection_condexpr_of_expr(CminorSel_Eletvar(n)) == \{plain("CminorSel_Eletvar(n)")} &&
    $|selection_condexpr_of_expr(CminorSel_Ebuiltin(ef, al)) == \{plain("CminorSel_Ebuiltin(ef, al)")} &&
    $|selection_condexpr_of_expr(CminorSel_Eexternal(id, sg, al)) == \{plain("CminorSel_Eexternal(id, sg, al)")}
  ))
}

///|
fn prove_selection_condition() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let values = [thm("val_bool_of_val_cases"), thm("val_of_optbool"), thm("val_of_bool"),
    thm("vtrue"), thm("vfalse"), @ind_types.distinctness("val"), @ind_types.injectivity("val")]
  let nonzero = @drule.match_mp(thm("integers_eq_false"))(thm("integers_one_not_zero"))
  lemma("selection_bool_of_val_of_optbool", (
    #|∀ ob : Option[Bool], ∀ b : Bool, val_bool_of_val(val_of_optbool(ob), b) → ob == SOME(b)
  ), seq([
    gens, cases_on("ob", "Option[Bool]", "option"), rw(values),
    @class.bool_cases_tac(@common.tm("(a : Bool)")), rw(values),
    @tactics.strip_tac, subst_vars(), rw([nonzero, thm("integers_eq_true")]),
  ]))
  let args = "cminorsel_eval_exprlist(ge, sp, e, m, le, "
  let cmp = seq([
    rw([thm("selectop_eval_op"), thm("eval_operation"), thm("eval_operation_with_symbols"),
      @ind_types.injectivity("option")]),
    @tactics.strip_tac, subst_vars(), op_meson([thm("selection_bool_of_val_of_optbool")]),
  ])
  let plain = seq([
    @tactics.disch_tac, rw([thm("val_bool_of_val_cases")]), @tactics.strip_tac, subst_vars(),
    @tactics.exists_tac(@common.tm("[(Vint(n))]")),
    @simp.asm_rewrite_tac(@list.List([thm("selectop_eval_cons"), thm("selectop_eval_nil"),
      thm("eval_condition"), thm("val_cmpu_bool"), thm("integers_cmpu")])), op_meson([]),
  ])
  lemma("selection_eval_condition_of_expr", cminorsel_eval_context + (
    #|∀ a : Cminorsel_expr, ∀ v : Val, ∀ b : Bool,
    $|\{selectop_eval}a, v) → val_bool_of_val(v, b) → (∃ vl : List[Val],
    $|  \{args}SND(selection_condition_of_expr(a)), vl) &&
    #|  eval_condition(FST(selection_condition_of_expr(a)), vl, m) == SOME(b))
  ), seq([
    gens, rw([thm("selection_condition_of_expr")]), selectop_match([cmp, plain]),
  ]))
  let cond = @bool.conjuncts_rule(thm("cminorsel_eval_condexpr_rules")).to_array()
  let cases = @bool.conjunct1(thm("cminorsel_eval_expr_cases"))
  let invert = seq([
    gens, @tactics.strip_tac, gens,
    @simp.once_rewrite_tac(@list.List([cases])),
    rw([@ind_types.distinctness("cminorsel_expr"), @ind_types.injectivity("cminorsel_expr")]),
    @tactics.strip_tac, subst_vars(), @tactics.disch_tac,
  ])
  let simple = seq([
    gens, @tactics.disch_tac, @tactics.disch_tac,
    @tactics.match_mp_tac(cond[0]), op_meson([thm("selection_eval_condition_of_expr")]),
  ])
  let branch = seq([
    invert, @tactics.match_mp_tac(cond[1]),
    @tactics.exists_tac(@common.tm("(va : Bool)")),
    @class.asm_cases_tac(@common.tm("(va : Bool)")),
    @tactics.pop_assum(h => seq([
      @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([h]))), rw([h]), op_meson([]),
    ])),
  ])
  let bind = seq([invert, @tactics.match_mp_tac(cond[2]), op_meson([])])
  let a = "∀ a : Cminorsel_expr, "
  let conclusion = (
    #|∀ v : Val, ∀ b : Bool,
    $|\{selectop_eval}a, v) → val_bool_of_val(v, b) →
    #|  cminorsel_eval_condexpr(ge, sp, e, m, le, selection_condexpr_of_expr(a), b)
  )
  let induction = @tactics.prove(@common.tm(a + cminorsel_eval_context + conclusion), seq([
    g => {
      let instance = @bool.ispecl(@list.List([
        @kernel.rand(g.1), @common.tm("(al : Cminorsel_exprlist) => T"),
        @common.tm("(ce : Cminorsel_condexpr) => T"),
      ]), thm("cminorsel_expr_induct"))
      @tactics.match_mp_tac(@simp.rewrite_rule(@list.List([]))(instance))(g)
    },
    rw([thm("selection_condexpr_of_expr")]),
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
      simple, simple, simple, branch, bind, simple, simple, simple,
    ])),
  ]))
  lemma("selection_eval_condexpr_of_expr", cminorsel_eval_context + a + conclusion,
    seq([gens, @tactics.match_accept_tac(induction)]))
}
