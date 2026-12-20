// CompCert v3.18, Selection.v and Selectionproof.v. See selection.mbt
// for the license. RISC-V has no platform builtins. Only EF_builtin
// calls can be inlined here, even when EF_runtime has the same semantics.

///|
let selection_builtin_params : String =
  "∀ reloc : (Positive) -> Bool, ∀ size : Bool, ∀ dst : Option[Positive], ∀ ef : External_function, ∀ al : List[Cminor_expr], "

///|
fn define_selection_known() -> Unit raise {
  def("selection_sel_known_builtin", (
    #|∀ bf : Builtin_function, ∀ args : Cminorsel_exprlist,
    #|selection_sel_known_builtin(bf, args) == (match (bf, args) {
    #|  (BI_standard(BI_select(ty)), CminorSel_Econs(a1, CminorSel_Econs(a2, CminorSel_Econs(a3, CminorSel_Enil)))) =>
    #|    SOME(selection_sel_select(ty, a1, a2, a3));
    #|  (BI_standard(BI_fabs), CminorSel_Econs(a1, CminorSel_Enil)) => SOME(selectop_absf(a1));
    #|  (BI_standard(BI_fabsf), CminorSel_Econs(a1, CminorSel_Enil)) => SOME(selectop_absfs(a1));
    #|  other => NONE
    #|})
  ))
  def("selection_sno_op", "selection_sno_op == CminorSel_Sseq(CminorSel_Sskip, CminorSel_Sskip)")
  def("selection_builtin_lookup", (
    #|∀ ef : External_function, selection_builtin_lookup(ef) == (match ef {
    #|  EF_builtin(name, sg) => lookup_builtin_function(name, sg);
    #|  other => NONE
    #|})
  ))
  def("selection_sel_builtin_body", (
    #|∀ dst : Option[Positive], ∀ ef : External_function, ∀ al : Cminorsel_exprlist,
    #|selection_sel_builtin_body(dst, ef, al) == (match selection_builtin_lookup(ef) {
    #|  NONE => selection_sel_builtin_default(dst, ef, al);
    #|  SOME(bf) => match dst {
    #|    NONE => selection_sno_op;
    #|    SOME(id) => match selection_sel_known_builtin(bf, al) {
    #|      NONE => selection_sel_builtin_default(dst, ef, al);
    #|      SOME(a) => CminorSel_Sassign(id, a)
    #|    }
    #|  }
    #|})
  ))
  def("selection_sel_builtin", selection_builtin_params + (
    #|selection_sel_builtin(reloc, size, dst, ef, al) ==
    #|  selection_sel_builtin_body(dst, ef, selection_sel_exprlist(reloc, size, al))
  ))
}

///|
/// Split lookup, destination and expression recognition in that order.
/// Both failed lookups and unsupported expressions use the default call.
fn selection_builtin_cases(
  default : @tactics.Tactic,
  discard : @tactics.Tactic,
  assign : @tactics.Tactic,
) -> @tactics.Tactic raise {
  let cases = (term : String, x : String, no : @tactics.Tactic, yes : @tactics.Tactic) => {
    let fact = @bool.ispec(@common.tm(term), @ind_types.cases("option"))
    let expose = (eq : @kernel.Thm) => seq([
      @tactics.subst_all_tac(eq), @tactics.assume_tac(eq), rw([]),
    ])
    @tactics.thenl(
      @tactics.disj_cases_then2(expose, @tactics.x_choose_then(@common.tm(x))(expose))(fact),
      @list.List([no, yes]),
    )
  }
  let args = "selection_sel_exprlist((reloc : (Positive) -> Bool), (size : Bool), (al : List[Cminor_expr]))"
  let optimized = cases("selection_sel_known_builtin((bf : Builtin_function), \{args})",
    "(a : Cminorsel_expr)", default, assign)
  let known = cases("(dst : Option[Positive])", "(id : Positive)", discard, optimized)
  seq([
    rw([thm("selection_sel_builtin_body")]),
    cases("selection_builtin_lookup((ef : External_function))", "(bf : Builtin_function)", default, known),
  ])
}

///|
fn prove_selection_known() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let none = @ind_types.distinctness("option")
  let some = @ind_types.injectivity("option")
  let inputs = seq([
    rw([some, thm("selectop_eval_cons"), thm("selectop_eval_nil")]),
    @tactics.strip_tac, @tactics.strip_tac, subst_vars(),
    rw([thm("builtin_function_sem"), thm("standard_builtin_sem"), thm("builtin_apply1"), some]),
  ])
  let abs = (name : String) => {
    let sound = @simp.rewrite_rule(@list.List([thm("selectop_unary_constructor_sound")]))(
      thm("selectop_eval_" + name))
    seq([inputs, @tactics.disch_tac, subst_vars(), op_meson([sound])])
  }
  let selected = @tactics.prove(@common.tm((
    #|∀ n : Word[32], ∀ x : Val, ∀ y : Val, ∀ ty : Typ,
    #|val_normalize(if n == integers_zero { y } else { x }, ty) ==
    #|  val_select(SOME(!integers_eq(n, integers_zero)), x, y, ty)
  )), seq([
    gens, rw([thm("val_select"), thm("integers_eq"), thm("integers_unsigned"),
      @int.thm("INT_OF_NUM_EQ"), @words.thm("VAL_EQ")]),
    @class.cond_cases_tac, @simp.asm_rewrite_tac(@list.List([])),
  ]))
  let select = seq([
    inputs, @tactics.struct_cases_then(h => @tactics.subst_all_tac(h))(
      @bool.ispec(@common.tm("(x : Val)"), @ind_types.cases("val"))),
    rw([some, none, selected]),
    @tactics.disch_tac, subst_vars(),
    @tactics.pop_assum_list(hs => {
      guard hs.to_array() is [no, yes, cond] else { raise Failure("select arguments") }
      // The select test evaluates to Vint(n).
      let n = @kernel.rand(@kernel.rand(@kernel.concl(cond)))
      let truth = @bool.spec(n, thm("val_bool_of_val_rules"))
      let rule = [cond, yes, no, truth].fold(init=thm("selection_eval_sel_select"),
        (rule, fact) => @drule.match_mp(rule)(fact))
      @tactics.match_accept_tac(rule)
    }),
  ])
  lemma("selection_eval_sel_known_builtin", cminorsel_eval_context + (
    #|∀ bf : Builtin_function, ∀ args : Cminorsel_exprlist, ∀ a : Cminorsel_expr, ∀ vl : List[Val], ∀ v : Val,
    #|selection_sel_known_builtin(bf, args) == SOME(a) →
    #|cminorsel_eval_exprlist(ge, sp, e, m, le, args, vl) → builtin_function_sem(bf, vl) == SOME(v) →
    #|  (∃ v' : Val, cminorsel_eval_expr(ge, sp, e, m, le, a, v') && val_lessdef(v, v'))
  ), seq([
    gens, rw([thm("selection_sel_known_builtin")]),
    selectop_match([select, abs("absf"), abs("absfs"), rw([none])]),
  ]))
  lemma("selection_builtin_lookup_sem", (
    #|∀ ef : External_function, ∀ bf : Builtin_function, ∀ se : Senv, ∀ vl : List[Val], ∀ m : Mem,
    #|∀ t : List[Event], ∀ v : Val, ∀ m' : Mem,
    #|selection_builtin_lookup(ef) == SOME(bf) → external_call(ef, se, vl, m, t, v, m') →
    #|  t == e0 && m' == m && builtin_function_sem(bf, vl) == SOME(v)
  ), seq([
    gens, rw([thm("selection_builtin_lookup")]),
    selectop_match([
      @tactics.disch_then(h => rw([thm("external_call"), thm("builtin_or_external_sem"), h, thm("known_builtin_sem_cases")])),
      rw([none]),
    ]),
  ]))
  let no_label = rw([thm("selection_sno_op"), thm("selection_sel_builtin_default"), thm("cminorsel_find_label")])
  lemma("selection_sel_builtin_nolabel", selection_builtin_params + (
    #|∀ lbl : Positive, ∀ k : Cminorsel_cont,
    #|cminorsel_find_label(lbl, selection_sel_builtin(reloc, size, dst, ef, al), k) == NONE
  ), seq([
    gens, rw([thm("selection_sel_builtin")]), selection_builtin_cases(no_label, no_label, no_label),
  ]))
  prove_selection_builtin_call()
}

///|
/// The discarded result of a pure builtin still has to simulate a
/// source step. Entering the sequence and leaving the first skip gives
/// two target steps and no events.
fn prove_selection_builtin_call() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let steps = @bool.conjuncts_rule(thm("cminorsel_step_rules")).to_array()
  let state = ["(ge : Cminorsel_genv)", "(f : Cminorsel_function)", "CminorSel_Sskip"]
  let cont = ["(k : Cminorsel_cont)", "(sp : Val)", "(e : Cminor_env)", "(m : Mem)"]
  let enter = @bool.specl(@list.List((state + ["CminorSel_Sskip"] + cont).map(tm)), steps[8])
  let leave = @bool.specl(@list.List((state + cont).map(tm)), steps[0])
  let pair = @drule.match_mp(@drule.match_mp(thm("smallstep_plus_two"))(enter))(leave)
  lemma("selection_sno_op_step", selectop_ctx + (
    #|∀ f : Cminorsel_function, ∀ k : Cminorsel_cont,
    #|smallstep_plus(cminorsel_step, ge, CminorSel_State(f, selection_sno_op, k, sp, e, m),
    #|  e0, CminorSel_State(f, CminorSel_Sskip, k, sp, e, m))
  ), seq([
    gens, rw([thm("selection_sno_op")]), @tactics.match_mp_tac(pair),
    rw([thm("e0"), thm("eapp"), @lists.thm("APPEND")]),
  ]))
  let params = @list.List([
    "(tge : Cminorsel_genv)", "(reloc : (Positive) -> Bool)", "(size : Bool)",
    "(te : Cminor_env)", "(NIL : Cminorsel_letenv)", "(tm1 : Mem)",
  ].map(tm))
  let translate = @tactics.assum_list(hs => {
    guard hs.to_array() is [mem, env, _, source, equiv] else { raise Failure("builtin inputs") }
    let fields = @simp.rewrite_rule(@list.List([thm("senv_equiv"), thm("genv_to_senv_fields")]))(equiv)
    let symbols = @bool.conjunct1(fields)
    let rule = @drule.match_mp(thm("selection_sel_exprlist_correct"))(source)
    let run = @bool.mp(@bool.mp(@bool.mp(@bool.specl(params, rule), symbols), env), mem)
    @tactics.choose_then(@tactics.strip_assume_tac)(run)
  })
  let default = cshmgen_apply_facts(thm("selection_sel_builtin_default_correct"), 6, h =>
    @tactics.match_accept_tac(h))
  let pure = seq([
    cshmgen_apply_facts(thm("selection_builtin_lookup_sem"), 2, @tactics.strip_assume_tac),
    subst_vars(),
  ])
  let keep_memory = @tactics.exists_tac(tm("(tm1 : Mem)"))
  let discard = seq([
    pure, @tactics.exists_tac(tm("(te : Cminor_env)")), keep_memory,
    rw([thm("selection_sno_op_step"), thm("cminor_set_optvar")]), op_meson([]),
  ])
  // First transport the builtin semantics to the translated arguments,
  // then use the expression chosen for the builtin.
  let assign = seq([
    pure, cshmgen_apply_facts(thm("builtin_function_sem_lessdef"), 2,
      @tactics.choose_then(@tactics.strip_assume_tac)),
    cshmgen_apply_facts(thm("selection_eval_sel_known_builtin"), 3,
      @tactics.x_choose_then(tm("(result : Val)"))(@tactics.strip_assume_tac)),
    @tactics.exists_tac(tm("ptree_set((id : Positive), (result : Val), (te : Cminor_env))")),
    keep_memory, @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([
        rw([thm("e0")]), @tactics.match_mp_tac(thm("smallstep_plus_one")),
        @tactics.match_mp_tac(steps[3]), op_meson([]),
      ]),
      seq([rw([thm("cminor_set_optvar")]), op_meson([thm("selection_set_var_lessdef"), thm("lessdef_trans")])]),
    ])),
  ])
  let ctx = "∀ ge : Cminor_genv, ∀ tge : Cminorsel_genv, "
  lemma("selection_sel_builtin_correct", ctx + selection_builtin_params + (
    #|∀ sp : Val, ∀ e : Cminor_env, ∀ m1 : Mem, ∀ vl : List[Val], ∀ t : List[Event],
    #|∀ v : Val, ∀ m2 : Mem, ∀ te : Cminor_env, ∀ tm1 : Mem, ∀ f : Cminorsel_function, ∀ k : Cminorsel_cont,
    #|senv_equiv(genv_to_senv(ge), genv_to_senv(tge)) → cminor_eval_exprlist(ge, sp, e, m1, al, vl) →
    #|external_call(ef, genv_to_senv(ge), vl, m1, t, v, m2) → selection_env_lessdef(e, te) → mem_extends(m1, tm1) →
    #|  (∃ te' : Cminor_env, ∃ tm2 : Mem,
    #|    smallstep_plus(cminorsel_step, tge, CminorSel_State(f, selection_sel_builtin(reloc, size, dst, ef, al),
    #|      k, sp, te, tm1), t, CminorSel_State(f, CminorSel_Sskip, k, sp, te', tm2)) &&
    #|    selection_env_lessdef(cminor_set_optvar(dst, v, e), te') && mem_extends(m2, tm2))
  ), seq([
    gens, @tactics.repeat_tac(@tactics.disch_tac), translate, rw([thm("selection_sel_builtin")]),
    selection_builtin_cases(default, discard, assign),
  ]))
}
