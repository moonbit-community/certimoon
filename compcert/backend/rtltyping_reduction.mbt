// CompCert v3.18, backend/RTLtyping.v, subject reduction. See rtltyping.mbt.
// Generalize the global environment to use rtl_step_induct. Only calls
// need the fact that lookup returns a well-typed function.

///|
fn rtltyping_frame_env(g : @tactics.Goal) -> @tactics.Goalstate raise {
  let wt = cminorgen_fact(g, "rtltyping_wt_function")
  @tactics.exists_tac(@kernel.rand(@kernel.concl(wt)))(g)
}

///|
fn rtltyping_instruction(g : @tactics.Goal) -> @tactics.Goalstate raise {
  let wt = cminorgen_fact(g, "rtltyping_wt_function")
  let at = cminorgen_fact(g, "ptree_get")
  @tactics.assume_tac(cminorgen_apply("rtltyping_wt_instr_at", [wt, at]))(g)
}

///|
fn prove_rtltyping_reduction() -> Unit raise {
  let lookup = (
    $|(∀ ros : Sum[Positive, Positive], ∀ rs : \{rtlgen_rs}, ∀ fd : Fundef[Rtl_function],
    #|  rtl_find_function(ge, ros, rs) == SOME(fd) → rtltyping_wt_fundef(fd))
  )
  let rules = [
    thm("rtltyping_wt_state"), thm("rtltyping_wt_stackframes_cons"),
    thm("rtltyping_wt_fundef"), thm("rtl_funsig"),
  ]
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let setup = seq([
    rw(rules), gens, @tactics.repeat_tac(@tactics.disch_then(@tactics.strip_assume_tac)), subst_vars(),
  ])
  let clear = @simp.asm_rewrite_tac(@list.List([]))
  let plain = seq([setup, rtltyping_frame_env, clear])
  let assign = (name : String) => seq([
    setup, rtltyping_instruction, rtltyping_frame_env, clear, op_meson([thm("rtltyping_wt_exec_" + name)]),
  ])
  // Cases follow rtl_step_rules. Calls save the caller's assignment.
  // A tail call reuses the stack at the same result type.
  let cases = Array::make(13, plain)
  cases[1] = assign("iop")
  cases[2] = assign("iload")
  let args = thm("rtltyping_wt_regset_list")
  let instr = thm("rtltyping_wt_instr")
  let call = seq([
    setup, rtltyping_instruction,
    @tactics.first_x_assum(h => {
      let eq = @simp.rewrite_rule(@list.List([instr]))(h)
      @tactics.conjuncts_then(@tactics.strip_assume_tac)(eq)
    }),
  ])
  cases[4] = seq([call, @tactics.conj_tac, @tactics.try_tac(rtltyping_frame_env), clear, op_meson([args])])
  cases[5] = seq([call, op_meson([args, thm("rtltyping_wt_stackframes_change_sig")])])
  cases[6] = assign("ibuiltin")
  let undef = @tactics.prove(@common.tm("∀ t : Typ, val_has_type(Vundef, t)"), rw([thm("val_has_type")]))
  cases[9] = seq([
    setup, rtltyping_instruction, @tactics.exists_tac(@common.tm("rtl_fn_sig(f)")), clear,
    @tactics.first_x_assum(h => @tactics.mp_tac(h)), cases_on("optarg", "Option[Positive]", "option"),
    rw([instr, thm("regmap_optget"), undef]), op_meson([thm("rtltyping_wt_regset")]),
  ])
  cases[10] = seq([
    setup, rtltyping_frame_env, clear, @tactics.match_mp_tac(thm("rtltyping_wt_init_regs")),
    op_meson([thm("rtltyping_wt_function")]),
  ])
  cases[11] = seq([
    setup, @tactics.exists_tac(@common.tm("ef_sig(ef)")), clear, op_meson([thm("external_call_well_typed")]),
  ])
  cases[12] = seq([plain, op_meson([thm("rtltyping_wt_regset_assign")])])
  let checked : Array[@tactics.Tactic] = []
  for i, tac in cases {
    checked.push(stage("RTL step \{i}", tac))
  }
  let states = "∀ st : Rtl_state, ∀ t : List[Event], ∀ st' : Rtl_state, "
  let preserves = " → rtltyping_wt_state(st) → rtltyping_wt_state(st')"
  lemma("rtltyping_subject_reduction_gen", "∀ ge : Genv[Fundef[Rtl_function], Unit], " + states +
    "rtl_step(ge, st, t, st') → " + lookup + preserves, seq([
      @tactics.match_mp_tac(thm("rtl_step_induct")),
      @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List(checked)),
    ]))
  let ctx = "∀ p : Program[Fundef[Rtl_function], Unit], rtltyping_wt_program(p) → "
  lemma("rtltyping_subject_reduction", ctx + "(" + states +
    "rtl_step(genv_globalenv(p), st, t, st')" + preserves + ")", seq([
      @tactics.gen_tac, @tactics.disch_then(wt => seq([
        gens, @tactics.disch_then(step =>
          @tactics.accept_tac(cminorgen_apply("rtltyping_subject_reduction_gen", [
            step, @drule.match_mp(thm("rtltyping_wt_find_function"))(wt),
          ]))),
      ])),
    ]))
  lemma("rtltyping_subject_reduction_star", ctx + "(" + states +
    "smallstep_star(rtl_step, genv_globalenv(p), st, t, st')" + preserves + ")", seq([
      @tactics.gen_tac, @tactics.disch_then(wt => seq([
        @tactics.match_mp_tac(thm("smallstep_star_induct_fixed")),
        op_meson([@drule.match_mp(thm("rtltyping_subject_reduction"))(wt)]),
      ])),
    ]))
}
