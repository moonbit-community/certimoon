// Cminortyping.v, soundness of type inference. See cminortyping.mbt.
// For each syntax class a single induction characterizes satisfaction
// of the output constraints for any fixed assignment. Its two forward
// consequences are the incr and sound lemmas of the Coq development.

///|
fn cmty_constraints(rules : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.asm_rewrite_tac(@list.List(rules + [
    thm("unityping_accept_bind"), thm("unityping_accept_then"),
    thm("unityping_accept_ok"), thm("unityping_accept_error"),
    thm("unityping_set_spec"), @equal.gsym(@theorems.thm("CONJ_ASSOC")),
  ]))
}

///|
fn cmty_inference(
  name : String,
  args : String,
  check : String,
  judgment : String,
  tac : @tactics.Tactic,
) -> Unit raise {
  let env = cmty_env
  let ctx = "∀ te : \{cmty_te}, " + args + "∀ e : \{env}, "
  let prefix = "cminortyping_" + name
  lemma(prefix + "_spec", ctx + "unityping_accept(te, \{check}) == (unityping_satisf(te, e) && \{judgment})", tac)
  let spec = @simp.rewrite_rule(@list.List([thm("unityping_accept")]))(thm(prefix + "_spec"))
  let success = ctx + "∀ e' : \{env}, \{check} == OK(e') → unityping_satisf(te, e') → "
  lemma(prefix + "_incr", success + "unityping_satisf(te, e)", op_meson([spec]))
  lemma(prefix + "_sound", success + judgment, op_meson([spec]))
}

///|
fn prove_cminortyping_expr() -> Unit raise {
  let env = cmty_env
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let expect = thm("cminortyping_expect")
  let ctx = "∀ e : \{env}, ∀ t1 : Typ, ∀ t2 : Typ, "
  let check = "cminortyping_expect(e, t1, t2)"
  lemma("cminortyping_expect_spec", "∀ te : \{cmty_te}, " + ctx +
    "unityping_accept(te, \{check}) == (unityping_satisf(te, e) && t1 == t2)",
    seq([gens, rw([expect]), @class.cond_cases_tac, cmty_constraints([])]))
  let success = ctx + "∀ e' : \{env}, \{check} == OK(e') → "
  lemma("cminortyping_expect_incr", "∀ te : \{cmty_te}, " + success +
    "unityping_satisf(te, e') → unityping_satisf(te, e)",
    seq([gens, rw([expect]), @class.cond_cases_tac,
      rw([@ind_types.distinctness("res"), @ind_types.injectivity("res")]), op_meson([])]))
  lemma("cminortyping_expect_sound", success + "t1 == t2",
    seq([gens, rw([expect]), @class.cond_cases_tac, rw([@ind_types.distinctness("res")]), op_meson([])]))
  cmty_inference("type_expr", "∀ a : Cminor_expr, ∀ t : Typ, ",
    "cminortyping_type_expr(e, a, t)", "cminortyping_wt_expr(te, a, t)", seq([
      @tactics.gen_tac, @tactics.match_mp_tac(thm("cminor_expr_induct")),
      @tactics.repeat_tac(@tactics.conj_tac), @tactics.repeat_tac(@tactics.strip_tac),
      cmty_constraints([thm("cminortyping_type_expr"), thm("cminortyping_wt_expr"),
        thm("cminortyping_expect_spec")]),
    ]))
}

///|
fn cmty_discard_move() -> @kernel.Thm raise {
  let env = cmty_env
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  // A variable assignment discards the change flag of Unityping.move.
  @tactics.prove(@common.tm((
    $|∀ te : \{cmty_te}, ∀ r : Res[(Bool, \{env})],
    $|unityping_accept(te, bind2(r, (ch : Bool) => (e : \{env}) => OK(e))) == unityping_move_accept(te, r)
  )), seq([
    gens, @tactics.struct_cases_tac(@simp.rewrite_rule(@list.List([@pair.thm("EXISTS_PAIR_THM")]))(
      @bool.ispec(@common.tm("(r : Res[(Bool, \{env})])"), @ind_types.cases("res")))),
    rw([thm("bind2"), @pair.thm("FST"), @pair.thm("SND"),
      thm("unityping_accept_ok"), thm("unityping_accept_error"), thm("unityping_move_ok"), thm("unityping_move_error")]),
  ]))
}

///|
fn prove_cminortyping_assign() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let nil = @lists.thm("NOT_CONS_NIL")
  let cons = @tactics.prove(@common.tm((
    #|∀ p : (A, B) -> Bool, ∀ a : A, ∀ al : List[A], ∀ b : B, ∀ bl : List[B],
    #|list_forall2(p, CONS(a, al), CONS(b, bl)) == (p(a, b) && list_forall2(p, al, bl))
  )), seq([rw([thm("list_forall2_cons_l"), @lists.thm("CONS_11")]), op_meson([])]))
  cmty_inference("type_exprlist", "∀ al : List[Cminor_expr], ∀ ts : List[Typ], ",
    "cminortyping_type_exprlist(e, al, ts)", "list_forall2(cminortyping_wt_expr(te), al, ts)", seq([
      @tactics.gen_tac, @lists.list_induct_tac, gens, cases_on("ts", "List[Typ]", "list"),
      cmty_constraints([thm("cminortyping_type_exprlist"), thm("cminortyping_type_expr_spec"),
        cons, thm("list_forall2_nil_l"), nil, @equal.gsym(nil)]),
      rw([thm("list_forall2_cons_l"), @equal.gsym(nil)]),
    ]))
  let discard = cmty_discard_move()
  cmty_inference("type_assign", "∀ id : Positive, ∀ a : Cminor_expr, ",
    "cminortyping_type_assign(e, id, a)", "cminortyping_wt_expr(te, a, te(id))", seq([
      gens, cases_on("a", "Cminor_expr", "cminor_expr"),
      cmty_constraints([thm("cminortyping_type_assign"), thm("cminortyping_wt_expr"),
        thm("cminortyping_type_expr_spec"), discard, thm("unityping_move_spec")]),
      op_meson([]),
    ]))
}

///|
fn prove_cminortyping_stmt() -> Unit raise {
  let env = cmty_env
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ctx = "∀ te : \{cmty_te}, ∀ dst : Option[Positive], "
  let cases = cases_on("dst", "Option[Positive]", "option")
  let opt = thm("cminortyping_opt_set")
  lemma("cminortyping_opt_set_incr", ctx + (
    $|∀ t : Typ, ∀ e : \{env}, ∀ e' : \{env},
    #|cminortyping_opt_set(e, dst, t) == OK(e') → unityping_satisf(te, e') → unityping_satisf(te, e)
  ), seq([gens, cases, rw([opt, @ind_types.injectivity("res")]), op_meson([thm("unityping_set_incr")])]))
  let sig_ctx = ctx + "∀ sg : Signature, ∀ e : \{env}, "
  let check = "cminortyping_opt_set(e, dst, proj_sig_res(sg))"
  let judgment = "cminortyping_wt_opt_assign(te, dst, sig_res(sg))"
  lemma("cminortyping_opt_set_spec", sig_ctx + "unityping_accept(te, \{check}) == (unityping_satisf(te, e) && \{judgment})",
    seq([gens, cases, cmty_constraints([opt, thm("proj_sig_res"), thm("cminortyping_wt_opt_assign")]), op_meson([])]))
  let spec = @simp.rewrite_rule(@list.List([thm("unityping_accept")]))(thm("cminortyping_opt_set_spec"))
  lemma("cminortyping_opt_set_sound", sig_ctx + "∀ e' : \{env}, \{check} == OK(e') → unityping_satisf(te, e') → \{judgment}",
    op_meson([spec]))
  let branches = Array::make(15, @tactics.all_tac)
  branches[4] = seq([rw([thm("cminortyping_type_stmt")]), @class.cond_cases_tac])
  branches[12] = cases_on("a", "Option[Cminor_expr]", "option")
  cmty_inference("type_stmt", "∀ ret : Xtype, ∀ s : Cminor_stmt, ",
    "cminortyping_type_stmt(ret, e, s)", "cminortyping_wt_stmt(te, ret, s)", seq([
      @tactics.gen_tac, @tactics.gen_tac, @tactics.match_mp_tac(thm("cminor_stmt_induct")),
      @tactics.thenl(seq([@tactics.repeat_tac(@tactics.conj_tac),
        @tactics.repeat_tac(@tactics.strip_tac)]), @list.List(branches)),
      cmty_constraints([thm("cminortyping_type_stmt"), thm("cminortyping_wt_stmt"),
        thm("cminortyping_type_assign_spec"), thm("cminortyping_type_expr_spec"),
        thm("cminortyping_type_exprlist_spec"), thm("cminortyping_opt_set_spec"), thm("assertion_failed")]),
    ]))
}

///|
fn prove_cminortyping_function() -> Unit raise {
  let te = cmty_te
  let env = cmty_env
  let typing = thm("cminortyping_type_function")
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  lemma("cminortyping_type_function_sound", (
    $|∀ f : Cminor_function, ∀ te : \{te},
    #|cminortyping_type_function(f) == OK(te) → cminortyping_wt_function(te, f)
  ), seq([
    gens, @tactics.disch_then(h => {
      let eq = @simp.rewrite_rule(@list.List([typing]))(h)
      cminorgen_binds(2, eq, (steps, solved) => {
        let sat = cminorgen_apply("unityping_solve_sound", [solved])
        let initial = cminorgen_apply("cminortyping_type_stmt_incr", [steps[1], sat])
        let params = cminorgen_apply("unityping_set_list_sound", [steps[0], initial])
        let body = cminorgen_apply("cminortyping_type_stmt_sound", [steps[1], sat])
        rw([thm("cminortyping_wt_function"), h, params, body])
      })
    }),
  ]))
  // A consistent assignment need not be the one returned by the solver.
  // In particular an unconstrained variable gets the default type Tint.
  let solved = @tactics.prove(@common.tm((
    $|∀ te : \{te}, ∀ r : Res[\{env}], ∀ k : (\{env}) -> Res[\{env}],
    #|unityping_accept(te, bind(r, k)) →
    $|  (∃ sol : \{te}, bind(r, (e : \{env}) => bind(k(e), (e2 : \{env}) => unityping_solve(Tint, e2))) == OK(sol))
  )), seq([
    gens, cases_on("r", "Res[\{env}]", "res"), rw([thm("bind"), thm("unityping_accept_error")]),
    rw([thm("unityping_accept")]), @tactics.repeat_tac(@tactics.strip_tac),
    @simp.asm_rewrite_tac(@list.List([thm("bind")])), op_meson([thm("unityping_solve_complete")]),
  ]))
  lemma("cminortyping_type_function_complete", (
    $|∀ f : Cminor_function, ∀ te : \{te},
    #|MAP(te, cminor_fn_params(f)) == proj_sig_args(cminor_fn_sig(f)) →
    #|cminortyping_wt_stmt(te, sig_res(cminor_fn_sig(f)), cminor_fn_body(f)) →
    $|  (∃ sol : \{te}, cminortyping_type_function(f) == OK(sol))
  ), seq([
    gens, @tactics.disch_tac, @tactics.disch_tac, rw([typing]),
    @tactics.match_mp_tac(@bool.ispec(@common.tm("(te : \{te})"), solved)),
    rw([thm("unityping_accept_bind"), thm("cminortyping_type_stmt_spec"), thm("unityping_accept_then"),
      thm("unityping_set_list_spec"), thm("unityping_satisf_initial")]),
    op_meson([]),
  ]))
}
