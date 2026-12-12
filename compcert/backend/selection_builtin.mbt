// Selection.v and Selectionproof.v, default builtin calls. See selection.mbt.
// Factor out the translation of expressions. The input list here is the
// result of sel_exprlist. Its values may be more defined than the source
// arguments, and packaging those values as builtin arguments is exact.

///|
fn define_selection_builtin_args() -> Unit raise {
  def("selection_sel_builtin_arg", (
    #|∀ a : Cminorsel_expr, ∀ c : Builtin_arg_constraint,
    #|selection_sel_builtin_arg(a, c) ==
    #|  (if builtin_arg_ok(selectop_builtin_arg(a), c) { selectop_builtin_arg(a) } else { BA(a) })
  ))
  rec_def("selection_sel_builtin_args", thm("cminorsel_expr_recursion"), (
    #|(selection_sel_builtin_args : (Cminorsel_exprlist, List[Builtin_arg_constraint]) ->
    #|  List[Builtin_arg[Cminorsel_expr]])(CminorSel_Enil, cl) == NIL &&
    #|selection_sel_builtin_args(CminorSel_Econs(a, al), cl) ==
    #|  CONS(selection_sel_builtin_arg(a, match cl { NIL => OK_default; CONS(c, cs) => c }),
    #|    selection_sel_builtin_args(al, match cl { NIL => NIL; CONS(c, cs) => cs }))
  ))
  def("selection_sel_builtin_res", (
    #|∀ dst : Option[Positive], selection_sel_builtin_res(dst) ==
    #|  (match dst { NONE => BR_none; SOME(id) => BR(id) })
  ))
  def("selection_sel_builtin_default", (
    #|∀ dst : Option[Positive], ∀ ef : External_function, ∀ al : Cminorsel_exprlist,
    #|selection_sel_builtin_default(dst, ef, al) == CminorSel_Sbuiltin(selection_sel_builtin_res(dst), ef,
    #|  selection_sel_builtin_args(al, builtin_constraints(ef)))
  ))
}

///|
fn prove_selection_builtin_args() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let arg = thm("selection_sel_builtin_arg")
  let plain = @bool.conjunct1(thm("cminorsel_eval_builtin_arg_rules"))
  lemma("selection_sel_builtin_arg_ok", (
    #|∀ a : Cminorsel_expr, ∀ c : Builtin_arg_constraint, builtin_arg_ok(selection_sel_builtin_arg(a, c), c)
  ), seq([
    gens, rw([arg]), @class.cond_cases_tac, @simp.asm_rewrite_tac(@list.List([thm("builtin_arg_ok")])),
  ]))
  lemma("selection_sel_builtin_arg_correct", selectop_ctx + (
    #|∀ a : Cminorsel_expr, ∀ v : Val, ∀ c : Builtin_arg_constraint,
    #|cminorsel_eval_expr(ge, sp, e, m, NIL, a, v) →
    #|  cminorsel_eval_builtin_arg(ge, sp, e, m, selection_sel_builtin_arg(a, c), v)
  ), seq([
    gens, rw([arg]), @class.cond_cases_tac, op_meson([thm("selectop_eval_builtin_arg"), plain]),
  ]))
  let args = thm("selection_sel_builtin_args")
  let (nil, cons) = @bool.conj_pair(thm("list_forall2_rules"))
  lemma("selection_sel_builtin_args_correct", selectop_ctx + (
    #|∀ al : Cminorsel_exprlist, ∀ vl : List[Val], ∀ cl : List[Builtin_arg_constraint],
    #|cminorsel_eval_exprlist(ge, sp, e, m, NIL, al, vl) →
    #|  list_forall2(cminorsel_eval_builtin_arg(ge, sp, e, m), selection_sel_builtin_args(al, cl), vl)
  ), seq([
    @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac,
    @tactics.match_mp_tac(thm("cminorsel_exprlist_induct")),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([gens, cminorsel_invert_list(), rw([args, nil])]),
      seq([gens, @tactics.disch_tac, gens, cminorsel_invert_list(), rw([args]),
        @tactics.match_mp_tac(cons), @tactics.conj_tac, op_meson([thm("selection_sel_builtin_arg_correct")])]),
    ])),
  ]))
  lemma("selection_sel_builtin_res_correct", (
    #|∀ dst : Option[Positive], ∀ v : Val, ∀ e : Cminor_env, ∀ v' : Val, ∀ e' : Cminor_env,
    #|selection_env_lessdef(e, e') → val_lessdef(v, v') →
    #|  selection_env_lessdef(cminor_set_optvar(dst, v, e), cminorsel_set_builtin_res(selection_sel_builtin_res(dst), v', e'))
  ), seq([
    gens, cases_on("dst", "Option[Positive]", "option"),
    rw([thm("selection_sel_builtin_res"), thm("cminorsel_set_builtin_res"), thm("cminor_set_optvar")]),
    op_meson([thm("selection_set_var_lessdef")]),
  ]))
}

///|
fn prove_selection_builtin_default() -> Unit raise {
  let tm = @common.tm
  let step = @bool.conjuncts_rule(thm("cminorsel_step_rules")).to_array()[7]
  let res = tm("(r : Val)")
  let target = tm("(target : Mem)")
  let out = tm("cminorsel_set_builtin_res(selection_sel_builtin_res((dst : Option[Positive])), (r : Val), (te : Cminor_env))")
  let args = @bool.ispecl(@list.List([
    "(tge : Cminorsel_genv)", "(sp : Val)", "(te : Cminor_env)", "(tm1 : Mem)",
    "(al : Cminorsel_exprlist)", "(tvl : List[Val])", "builtin_constraints((ef : External_function))",
  ].map(tm)), thm("selection_sel_builtin_args_correct"))
  lemma("selection_sel_builtin_default_correct", (
    #|∀ ge : Cminor_genv, ∀ tge : Cminorsel_genv, ∀ dst : Option[Positive], ∀ ef : External_function,
    #|∀ al : Cminorsel_exprlist, ∀ sp : Val, ∀ e : Cminor_env, ∀ m1 : Mem, ∀ vl : List[Val], ∀ t : List[Event],
    #|∀ v : Val, ∀ m2 : Mem, ∀ te : Cminor_env, ∀ tm1 : Mem, ∀ tvl : List[Val],
    #|∀ f : Cminorsel_function, ∀ k : Cminorsel_cont,
    #|senv_equiv(genv_to_senv(ge), genv_to_senv(tge)) →
    #|cminorsel_eval_exprlist(tge, sp, te, tm1, NIL, al, tvl) → val_lessdef_list(vl, tvl) →
    #|external_call(ef, genv_to_senv(ge), vl, m1, t, v, m2) → selection_env_lessdef(e, te) → mem_extends(m1, tm1) →
    #|  (∃ te' : Cminor_env, ∃ tm2 : Mem,
    #|    smallstep_plus(cminorsel_step, tge, CminorSel_State(f, selection_sel_builtin_default(dst, ef, al), k, sp, te, tm1),
    #|      t, CminorSel_State(f, CminorSel_Sskip, k, sp, te', tm2)) &&
    #|    selection_env_lessdef(cminor_set_optvar(dst, v, e), te') && mem_extends(m2, tm2))
  ), seq([
    @tactics.repeat_tac(@tactics.strip_tac),
    cshmgen_apply_facts(thm("external_call_mem_extends"), 3,
      @tactics.x_choose_then(res)(@tactics.x_choose_then(target)(@tactics.strip_assume_tac))),
    @tactics.exists_tac(out), @tactics.exists_tac(target),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([
        rw([thm("selection_sel_builtin_default")]), @tactics.match_mp_tac(thm("smallstep_plus_one")),
        @tactics.match_mp_tac(step), @tactics.exists_tac(tm("(tvl : List[Val])")),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          op_meson([args]), cshmgen_apply_facts(thm("external_call_symbols_preserved"), 2, h => @tactics.accept_tac(h)),
        ])),
      ]),
      op_meson([thm("selection_sel_builtin_res_correct")]),
    ])),
  ]))
}
