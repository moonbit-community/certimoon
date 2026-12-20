// Selectionproof.v, environments and function entry. See selection.mbt.
// Cminor and CminorSel share the parameter and local initialization code.

///|
fn define_selection_env_lessdef() -> Unit raise {
  def("selection_env_lessdef", (
    #|∀ e1 : Cminor_env, ∀ e2 : Cminor_env, selection_env_lessdef(e1, e2) ==
    #|  (∀ id : Positive, ∀ v1 : Val, ptree_get(id, e1) == SOME(v1) →
    #|    (∃ v2 : Val, ptree_get(id, e2) == SOME(v2) && val_lessdef(v1, v2)))
  ))
}

///|
fn prove_selection_env_lessdef() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let induct = @tactics.match_mp_tac(@ind_types.thm("list_INDUCT"))
  let env = thm("selection_env_lessdef")
  let write = "∀ e1 : Cminor_env, ∀ e2 : Cminor_env, "
  let less = "∀ v1 : Val, ∀ v2 : Val, selection_env_lessdef(e1, e2) → val_lessdef(v1, v2) → "
  lemma("selection_set_var_lessdef", write + "∀ id : Positive, " + less +
    "selection_env_lessdef(ptree_set(id, v1, e1), ptree_set(id, v2, e2))", seq([
    gens, @tactics.disch_tac, @tactics.disch_tac, rw([env, thm("ptree_gsspec")]),
    gens, @class.cond_cases_tac, rw([@ind_types.injectivity("option")]),
    @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([env]))), op_meson([]),
  ]))
  let set = thm("selection_set_var_lessdef")
  lemma("selection_set_optvar_lessdef", write + "∀ dst : Option[Positive], " + less +
    "selection_env_lessdef(cminor_set_optvar(dst, v1, e1), cminor_set_optvar(dst, v2, e2))",
    seq([gens, cases_on("dst", "Option[Positive]", "option"), rw([thm("cminor_set_optvar")]), op_meson([set])]))
  let undef = @tactics.prove(@common.tm("val_lessdef(Vundef, Vundef)"), rw([thm("val_lessdef_iff")]))
  lemma("selection_set_params_lessdef", (
    #|∀ ids : List[Positive], ∀ xs : List[Val], ∀ ys : List[Val], val_lessdef_list(xs, ys) →
    #|  selection_env_lessdef(cminor_set_params(xs, ids), cminor_set_params(ys, ids))
  ), seq([
    induct, @tactics.thenl(@tactics.conj_tac, @list.List([
      rw([thm("cminor_set_params"), env, thm("ptree_gempty"), @ind_types.distinctness("option")]),
      seq([
        gens, @tactics.disch_tac, gens, cases_on("xs", "List[Val]", "list"),
        rw([thm("val_lessdef_list_nil"), thm("val_lessdef_list_cons_l")]),
        @tactics.strip_tac, subst_vars(), rw([thm("cminor_set_params")]),
        op_meson([set, undef, @bool.conjunct1(thm("val_lessdef_list_rules"))]),
      ]),
    ])),
  ]))
  lemma("selection_set_locals_lessdef", write + (
    #|selection_env_lessdef(e1, e2) → (∀ ids : List[Positive],
    #|  selection_env_lessdef(cminor_set_locals(ids, e1), cminor_set_locals(ids, e2)))
  ), seq([
    gens, @tactics.disch_tac, induct, rw([thm("cminor_set_locals")]), op_meson([undef, set]),
  ]))
}
