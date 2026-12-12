// Selectionproof.v, properties of the statement classifier.
// See selection.mbt for the license.

///|
fn selection_induct(
  skip : @tactics.Tactic,
  assign : @tactics.Tactic,
  debug : @tactics.Tactic,
  sequence : @tactics.Tactic,
) -> @tactics.Tactic raise {
  let classify = thm("selection_classify_stmt")
  let trivial = rw([classify, @ind_types.distinctness("selection_stmt_class"), thm("selection_class_effect")])
  let branches = Array::make(15, trivial)
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  branches[0] = skip
  branches[1] = seq([gens, rw([classify]), @class.cond_cases_tac, assign])
  branches[5] = seq([
    gens, cases_on("a0", "Option[Positive]", "option"),
    cases_on("a1", "External_function", "external_function"), debug,
  ])
  branches[6] = seq([gens, @tactics.strip_tac, sequence])
  seq([@tactics.match_mp_tac(thm("cminor_stmt_induct")),
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List(branches))])
}

///|
fn prove_selection_classify_properties() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let classify = thm("selection_classify_stmt")
  let diff = @ind_types.distinctness("selection_stmt_class")
  let inj = @ind_types.injectivity("selection_stmt_class")
  let wt = thm("cminortyping_wt_stmt")
  let combine = thm("selection_seq_class")
  let sequence = seq([rw([classify, combine]), @tactics.repeat_tac(@class.cond_cases_tac)])
  let gen = @tactics.gen_tac
  lemma("selection_classify_stmt_wt", (
    $|∀ env : \{cmty_te}, ∀ ret : Xtype, ∀ id : Positive, ∀ a : Cminor_expr, ∀ s : Cminor_stmt,
    #|selection_classify_stmt(s) == Selection_SCassign(id, a) →
    #|cminortyping_wt_stmt(env, ret, s) → cminortyping_wt_expr(env, a, env(id))
  ), seq([gen, gen, gen, gen, selection_induct(
    rw([classify, diff]), seq([rw([inj, diff, wt]), op_meson([])]),
    rw([classify, diff]), seq([sequence, rw([wt, diff]), op_meson([])]),
  )]))
  let none = @tactics.prove(@common.tm((
    #|∀ x : Option[A], ∀ y : Option[A],
    #|((match x { SOME(a) => SOME(a); NONE => y }) == NONE) == (x == NONE && y == NONE)
  )), seq([gens, cases_on("x", "Option[A]", "option"), rw([@ind_types.distinctness("option")])]))
  let labels = [thm("cminor_find_label"), thm("selection_nolabel"), none]
  lemma("selection_classify_stmt_nolabel", (
    #|∀ s : Cminor_stmt, !(selection_classify_stmt(s) == Selection_SCother) → selection_nolabel(s)
  ), selection_induct(rw(labels), rw(labels), rw(labels), seq([
    sequence, @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List(labels))),
    rw(labels), op_meson([diff]),
  ])))
}

///|
/// A fragment with a fixed silent-step bound, independent of the
/// continuation. The final state may differ only in the local environment.
fn define_selection_exec() -> Unit raise {
  def("selection_exec", (
    #|∀ ge : Cminor_genv, ∀ n : Num, ∀ f : Cminor_function, ∀ s : Cminor_stmt, ∀ sp : Val,
    #|∀ e : Cminor_env, ∀ m : Mem, ∀ e' : Cminor_env,
    #|selection_exec(ge, n, f, s, sp, e, m, e') ==
    #|  (∀ k : Cminor_cont, selection_eventually(ge, n, Cminor_State(f, s, k, sp, e, m),
    #|    (u : Cminor_state) => u == Cminor_State(f, Cminor_Sskip, k, sp, e', m)))
  ))
  def("selection_class_effect", (
    #|(selection_class_effect : (Cminor_genv, Cminor_stmt, Selection_stmt_class) -> Bool)(ge, s, Selection_SCskip) ==
    #|  (∃ n : Num, ∀ f : Cminor_function, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, selection_exec(ge, n, f, s, sp, e, m, e)) &&
    #|selection_class_effect(ge, s, Selection_SCassign(id, a)) ==
    #|  (∃ n : Num, ∀ f : Cminor_function, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, ∀ v : Val,
    #|    cminor_eval_expr(ge, sp, e, m, a, v) → selection_exec(ge, n, f, s, sp, e, m, ptree_set(id, v, e))) &&
    #|selection_class_effect(ge, s, Selection_SCother) == T
  ))
}

///|
fn selection_invert_step() -> @tactics.Tactic raise {
  let types = ["cminor_state", "cminor_stmt", "cminor_cont"]
  let constructors = types.map(@ind_types.distinctness) + types.map(@ind_types.injectivity)
  @tactics.disch_then(h => seq([
    @tactics.strip_assume_tac(@simp.rewrite_rule(@list.List(constructors))(
      @simp.once_rewrite_rule(@list.List([thm("cminor_step_cases")]))(h))),
    // In the cases theorem, the source variables are on the left.
    // Substitute the fresh witnesses, retaining the two subderivations.
    @tactics.rule_assum_tac(h => {
      let (l, r) = @kernel.dest_eq(@kernel.concl(h)) catch { _ => return h }
      if @kernel.is_var(l) && @kernel.is_var(r) { @equal.sym(h) } else { h }
    }),
    subst_vars(), rw([thm("e0")]),
  ]))
}

///|
fn prove_selection_eventually() -> Unit raise {
  let ev = thm("selection_eventually")
  let exec = thm("selection_exec")
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  lemma("selection_eventually_step", (
    #|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ s : Cminor_stmt, ∀ k : Cminor_cont, ∀ sp : Val,
    #|∀ e : Cminor_env, ∀ m : Mem, ∀ n : Num, ∀ p : (Cminor_state) -> Bool,
    #|(∀ t : List[Event], ∀ u : Cminor_state, cminor_step(ge, Cminor_State(f, s, k, sp, e, m), t, u) →
    #|   t == e0 && selection_eventually(ge, n, u, p)) →
    #|selection_eventually(ge, SUC(n), Cminor_State(f, s, k, sp, e, m), p)
  ), rw([ev, thm("smallstep_eventually"), thm("cminor_final_state_cases"), @ind_types.distinctness("cminor_state")]))
  let next = @tactics.match_mp_tac(thm("selection_eventually_step"))
  let invert = selection_invert_step()
  let trans = @bool.ispecl(@list.List([@common.tm("cminor_step"), @common.tm("cminor_final_state")]),
    thm("smallstep_eventually_trans"))
  lemma("selection_exec_seq", (
    #|∀ ge : Cminor_genv, ∀ s1 : Cminor_stmt, ∀ s2 : Cminor_stmt, ∀ n1 : Num, ∀ n2 : Num,
    #|∀ f : Cminor_function, ∀ sp : Val, ∀ m : Mem, ∀ e : Cminor_env, ∀ e' : Cminor_env, ∀ e'' : Cminor_env,
    #|selection_exec(ge, n1, f, s1, sp, e, m, e') → selection_exec(ge, n2, f, s2, sp, e', m, e'') →
    #|selection_exec(ge, SUC(n1 + SUC(n2)), f, Cminor_Sseq(s1, s2), sp, e, m, e'')
  ), seq([
    rw([exec]), gens, @tactics.disch_then(first => @tactics.disch_then(second => {
      let start = @bool.ispec(@common.tm("Cminor_Kseq(s2, k)"), first)
      let tail = @simp.rewrite_rule(@list.List([]))(@drule.match_mp(trans)(@simp.rewrite_rule(@list.List([ev]))(start)))
      seq([
        @tactics.assume_tac(first), @tactics.assume_tac(second),
        @tactics.x_gen_tac(@common.tm("(k : Cminor_cont)")), next, gens, invert,
        rw([ev]), @tactics.match_mp_tac(tail), @tactics.gen_tac, @tactics.disch_then(h => @tactics.subst1_tac(h)),
        rw([@equal.gsym(ev)]), next, gens, invert,
        @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([thm("cminor_is_call_cont")]))),
        op_meson([second]),
      ])
    })),
  ]))
}

///|
fn prove_selection_exec() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ctx = "∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, "
  let exec = thm("selection_exec")
  let zero = [thm("selection_eventually"), thm("smallstep_eventually")]
  let one = seq([rw([exec]), @tactics.gen_tac, @tactics.match_mp_tac(thm("selection_eventually_step")),
    gens, selection_invert_step(), rw(zero + [@ind_types.injectivity("cminor_state")])])
  let same = @tactics.prove(@common.tm((
    #|∀ id : Positive, ∀ v : Val, ∀ e : Cminor_env, ptree_get(id, e) == SOME(v) → ptree_set(id, v, e) == e
  )), seq([gens, @tactics.disch_tac, @tactics.match_mp_tac(thm("ptree_extensionality")), @tactics.gen_tac,
    rw([thm("ptree_gsspec")]), @class.cond_cases_tac, op_meson([])]))
  lemma("selection_exec_self", ctx + (
    #|∀ id : Positive, selection_exec(ge, SUC(0), f, Cminor_Sassign(id, Cminor_Evar(id)), sp, e, m, e)
  ), seq([
    gens, one, @tactics.first_x_assum(h => {
      let cases = @simp.once_rewrite_rule(@list.List([thm("cminor_eval_expr_cases")]))(h)
      let lookup = @simp.rewrite_rule(@list.List([@ind_types.injectivity("cminor_expr"),
        @ind_types.distinctness("cminor_expr")]))(cases)
      @tactics.strip_assume_tac(lookup)
    }), subst_vars(), op_meson([same]),
  ]))
  lemma("selection_exec_assign", ctx + (
    #|∀ id : Positive, ∀ a : Cminor_expr, ∀ v : Val, cminor_eval_expr(ge, sp, e, m, a, v) →
    #|selection_exec(ge, SUC(0), f, Cminor_Sassign(id, a), sp, e, m, ptree_set(id, v, e))
  ), seq([
    gens, @tactics.disch_then(eval => seq([
      one, op_meson([@drule.match_mp(thm("cminor_eval_expr_determ"))(eval)]),
    ])),
  ]))
  lemma("selection_exec_debug", ctx + (
    #|∀ kind : Positive, ∀ text : Positive, ∀ ts : List[Typ], ∀ al : List[Cminor_expr],
    #|selection_exec(ge, SUC(0), f, Cminor_Sbuiltin(NONE, EF_debug(kind, text, ts), al), sp, e, m, e)
  ), seq([
    gens, one, @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([thm("external_call"),
      thm("extcall_debug_sem_cases"), thm("e0")]))), rw([thm("cminor_set_optvar")]), op_meson([]),
  ]))
}

///|
fn prove_selection_classify_sound() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let effect = thm("selection_class_effect")
  let classify = thm("selection_classify_stmt")
  let diff = @ind_types.distinctness("selection_stmt_class")
  let bound = (s : String) => @tactics.exists_tac(@common.tm(s))
  lemma("selection_class_effect_seq", (
    #|∀ ge : Cminor_genv, ∀ s1 : Cminor_stmt, ∀ s2 : Cminor_stmt,
    #|∀ c1 : Selection_stmt_class, ∀ c2 : Selection_stmt_class,
    #|selection_class_effect(ge, s1, c1) → selection_class_effect(ge, s2, c2) →
    #|  selection_class_effect(ge, Cminor_Sseq(s1, s2), selection_seq_class(c1, c2))
  ), seq([
    gens, cases_on("c1", "Selection_stmt_class", "selection_stmt_class"),
    cases_on("c2", "Selection_stmt_class", "selection_stmt_class"),
    rw([thm("selection_seq_class"), diff, effect]),
    @tactics.disch_then(@tactics.x_choose_then(@common.tm("(n1 : Num)"))(h => @tactics.assume_tac(h))),
    @tactics.disch_then(@tactics.x_choose_then(@common.tm("(n2 : Num)"))(h => @tactics.assume_tac(h))),
    bound("SUC((n1 : Num) + SUC(n2))"), @tactics.repeat_tac(@tactics.strip_tac),
    op_meson([thm("selection_exec_seq")]),
  ]))
  let init = rw([effect, classify])
  let instant = seq([init, bound("0"), rw([thm("selection_exec"), thm("selection_eventually"), thm("smallstep_eventually")])])
  let assignment = seq([init, bound("SUC(0)"), subst_vars(), rw([thm("selection_exec_self")]),
    op_meson([thm("selection_exec_assign")])])
  let debug = seq([init, bound("SUC(0)"), rw([thm("selection_exec_debug")])])
  let combine = seq([rw([classify]), op_meson([thm("selection_class_effect_seq")])])
  lemma("selection_classify_stmt_sound", (
    #|∀ ge : Cminor_genv, ∀ s : Cminor_stmt, selection_class_effect(ge, s, selection_classify_stmt(s))
  ), seq([@tactics.gen_tac, selection_induct(instant, assignment, debug, combine)]))
}
