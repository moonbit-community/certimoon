// Cminortyping.v, subject reduction. See cminortyping.mbt for the license.

///|
fn prove_cminortyping_frame() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let te = "∀ env : \{cmty_te}, "
  let args = "∀ dst : Option[Positive], ∀ v : Val, ∀ e : Cminor_env, "
  let assign = thm("cminor_set_optvar")
  let cases = cases_on("dst", "Option[Positive]", "option")
  lemma("cminortyping_wt_set_optvar", te + args + (
    #|∀ ret : Xtype, cminortyping_wt_opt_assign(env, dst, ret) → val_has_type(v, proj_xtype(ret)) →
    #|  cminortyping_wt_env(env, e) → cminortyping_wt_env(env, cminor_set_optvar(dst, v, e))
  ), seq([gens, cases, rw([assign, thm("cminortyping_wt_opt_assign")]), strip,
    op_meson([thm("cminortyping_wt_env_assign")])]))
  lemma("cminortyping_def_set_optvar", "∀ f : Cminor_function, " + args +
    "cminortyping_def_env(f, e) → cminortyping_def_env(f, cminor_set_optvar(dst, v, e))",
    seq([gens, cases, rw([assign]), op_meson([thm("cminortyping_def_env_assign")])]))
  let init = "cminor_set_locals(cminor_fn_vars(f), cminor_set_params(vargs, cminor_fn_params(f)))"
  lemma("cminortyping_wt_entry", te + (
    #|∀ f : Cminor_function, ∀ vargs : List[Val], cminortyping_wt_function(env, f) →
    #|val_has_type_list(vargs, proj_sig_args(cminor_fn_sig(f))) →
    $|  cminortyping_wt_env(env, \{init}) && cminortyping_def_env(f, \{init})
  ), seq([
    rw([thm("cminortyping_wt_function")]), gens, @tactics.strip_tac, @tactics.disch_tac,
    @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([@tactics.match_mp_tac(thm("cminortyping_wt_env_set_locals")),
        @tactics.match_mp_tac(thm("cminortyping_wt_env_set_params")), @simp.asm_rewrite_tac(@list.List([]))]),
      seq([rw([thm("cminortyping_def_env")]), gens, @tactics.disch_tac,
        @tactics.match_mp_tac(thm("cminortyping_def_set_locals")), op_meson([thm("cminortyping_def_set_params")])]),
    ])),
  ]))
  lemma("cminortyping_wt_goto", te + (
    #|∀ f : Cminor_function, ∀ k : Cminor_cont, ∀ lbl : Positive, ∀ s' : Cminor_stmt, ∀ k' : Cminor_cont,
    #|cminortyping_wt_function(env, f) → cminortyping_wt_cont(env, sig_res(cminor_fn_sig(f)), k) →
    #|cminor_find_label(lbl, cminor_fn_body(f), cminor_call_cont(k)) == SOME((s', k')) →
    #|  cminortyping_wt_stmt(env, sig_res(cminor_fn_sig(f)), s') && cminortyping_wt_cont(env, sig_res(cminor_fn_sig(f)), k')
  ), seq([
    gens, @tactics.disch_then(fn_wt => @tactics.disch_then(cont => {
      let body = @bool.conjuncts_rule(@simp.rewrite_rule(@list.List([thm("cminortyping_wt_function")]))(fn_wt)).to_array()[2]
      let call = cminorgen_apply("cminortyping_call_cont_wt", [cont])
      let other = @bool.ispec(@common.tm("(env : \{cmty_te})"), thm("cminortyping_wt_cont_other"))
      let valid = @drule.match_mp(other)(call)
      op_meson([cminorgen_apply("cminortyping_wt_find_label", [body, valid])])
    })),
  ]))
}

///|
/// Reuse the current (or saved) function's assignment when constructing
/// the next normal state. Only a call or return changes the frame.
fn cmty_frame_env(g : @tactics.Goal) -> @tactics.Goalstate raise {
  let h = cminorgen_fact(g, "cminortyping_wt_function")
  @tactics.exists_tac(@basics.strip_comb(@kernel.concl(h)).1.unsafe_nth(0))(g)
}

///|
fn prove_cminortyping_step() -> Unit raise {
  let lookup = (
    #|(∀ v : Val, ∀ fd : Cminor_fundef, genv_find_funct(ge, v) == SOME(fd) → cminortyping_wt_fundef(fd))
  )
  let rules = [
    thm("cminortyping_wt_state"), thm("cminortyping_wt_cont"), thm("cminortyping_wt_cont_call"),
    thm("cminortyping_wt_stmt"), thm("cminortyping_wt_fundef"), thm("cminor_funsig"),
  ]
  let setup = seq([rw(rules), @tactics.repeat_tac(@tactics.strip_tac), subst_vars()])
  let clear = @simp.asm_rewrite_tac(@list.List([]))
  let plain = seq([setup, cmty_frame_env, clear])
  // Cases follow cminor_step_rules. Pure control-flow steps and stores
  // only reassemble the current frame, keeping its variable environment.
  let cases = Array::make(23, plain)
  let undef = @tactics.prove(@common.tm("∀ t : Typ, val_has_type(Vundef, t)"), rw([thm("val_has_type")]))
  let expr = thm("cminortyping_wt_eval_expr")
  let args = thm("cminortyping_wt_eval_exprlist")
  let call = thm("cminortyping_call_cont_wt")
  let external = @simp.rewrite_rule(@list.List([thm("proj_sig_res")]))(thm("external_call_well_typed"))
  let assign = [thm("cminortyping_wt_set_optvar"), thm("cminortyping_def_set_optvar")]
  let ret = @tactics.exists_tac(@common.tm("sig_res(cminor_fn_sig(f))"))
  cases[2] = seq([setup, ret, rw([undef]), op_meson([thm("cminortyping_wt_is_call_cont")])])
  cases[3] = seq([setup, cmty_frame_env, clear,
    op_meson([expr, thm("cminortyping_wt_env_assign"), thm("cminortyping_def_env_assign")])])
  // Calls, tail calls and builtins.
  cases[5] = seq([setup, op_meson([args])])
  cases[6] = seq([setup, op_meson([args, call])])
  cases[7] = seq([setup, cmty_frame_env, clear, op_meson(assign + [external])])
  cases[9] = seq([setup, cmty_frame_env, @class.cond_cases_tac, clear])
  // Returns discard pending sequence and block continuations.
  cases[16] = seq([setup, ret, rw([undef]), op_meson([call])])
  cases[17] = seq([setup, ret, op_meson([call, expr])])
  cases[19] = seq([setup, cmty_frame_env, clear, op_meson([thm("cminortyping_wt_goto")])])
  // Enter an internal function, execute an external one, or resume the caller.
  cases[20] = seq([setup, cmty_frame_env, clear, @tactics.repeat_tac(@tactics.conj_tac),
    op_meson([thm("cminortyping_wt_entry"), thm("cminortyping_wt_cont_other"), thm("cminortyping_wt_function")])])
  cases[21] = seq([setup, @tactics.exists_tac(@common.tm("sig_res(ef_sig(ef))")), clear, op_meson([external])])
  cases[22] = seq([setup, cmty_frame_env, clear, op_meson(assign)])
  let checked : Array[@tactics.Tactic] = []
  for i, tac in cases {
    checked.push(stage("Cminor step \{i}", tac))
  }
  lemma("cminortyping_subject_reduction_gen", (
    #|∀ ge : Cminor_genv, ∀ s : Cminor_state, ∀ t : List[Event], ∀ s' : Cminor_state, cminor_step(ge, s, t, s') →
    $|  \{lookup} → cminortyping_wt_state(s) → cminortyping_wt_state(s')
  ), seq([@tactics.match_mp_tac(thm("cminor_step_induct")),
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List(checked))]))
}

///|
fn prove_cminortyping_reduction() -> Unit raise {
  let ctx = "∀ p : Cminor_program, cminortyping_wt_program(p) → "
  let states = "∀ s : Cminor_state, ∀ t : List[Event], ∀ s' : Cminor_state, "
  let preserves = " → cminortyping_wt_state(s) → cminortyping_wt_state(s')"
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  lemma("cminortyping_subject_reduction", ctx + "(" + states +
    "cminor_step(genv_globalenv(p), s, t, s')" + preserves + ")", seq([
      @tactics.gen_tac, @tactics.disch_then(wt => seq([
        gens, @tactics.disch_then(step =>
          @tactics.accept_tac(cminorgen_apply("cminortyping_subject_reduction_gen", [
            step, @drule.match_mp(thm("cminortyping_wt_find_funct"))(wt),
          ]))),
      ])),
    ]))
  lemma("cminortyping_subject_reduction_star", ctx + "(" + states +
    "smallstep_star(cminor_step, genv_globalenv(p), s, t, s')" + preserves + ")", seq([
      @tactics.gen_tac, @tactics.disch_then(wt => seq([
        @tactics.match_mp_tac(thm("smallstep_star_induct_fixed")),
        op_meson([@drule.match_mp(thm("cminortyping_subject_reduction"))(wt)]),
      ])),
    ]))
  lemma("cminortyping_wt_initial_state", ctx +
    "(∀ s : Cminor_state, cminor_initial_state(p, s) → cminortyping_wt_state(s))", seq([
      @tactics.gen_tac, @tactics.disch_then(wt => seq([
        @tactics.gen_tac, @tactics.disch_then(h => @tactics.strip_assume_tac(
          @simp.once_rewrite_rule(@list.List([thm("cminor_initial_state_cases")]))(h))),
        subst_vars(), @simp.asm_rewrite_tac(@list.List([thm("cminortyping_wt_state"),
          thm("cminortyping_wt_cont_call"), thm("signature_main"), thm("sig_res"),
          thm("proj_sig_args"), thm("sig_args"), @lists.thm("MAP"), thm("val_has_type_list")])),
        op_meson([@drule.match_mp(thm("cminortyping_wt_find_funct_ptr"))(wt)]),
      ])),
    ]))
}
