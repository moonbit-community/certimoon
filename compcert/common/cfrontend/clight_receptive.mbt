// CompCert's cfrontend/Clight.v (v3.18), semantics_receptive.
// See clight.mbt for the license and porting notes.

///|
fn prove_clight_receptive() -> Unit raise {
  let entry = "(Clight_function, List[Val], Mem, Clight_env, Clight_temp_env, Mem) -> Bool"
  let args = "∀ ge : Clight_genv, ∀ entry : \{entry}, ∀ s : Clight_state, ∀ t1 : List[Event], ∀ s1 : Clight_state"
  let step = "clight_step(ge, entry, s, t1, s1)"
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let substitute = @tactics.repeat_tac(@tactics.first_x_assum(eq => {
    let (left, right) = @kernel.dest_eq(@kernel.concl(eq))
    if @kernel.is_var(left) { @tactics.subst_all_tac(eq) }
    else if @kernel.is_var(right) { @tactics.subst_all_tac(@equal.sym(eq)) }
    else { @tactics.no_tac }
  }))
  let invert_step = @tactics.disch_then(h => seq([
    @tactics.assume_tac(h),
    @tactics.strip_assume_tac(
      @simp.once_rewrite_rule(@list.List([thm("clight_step_cases")]))(h),
    ),
    substitute,
  ]))
  let silent = @simp.rewrite_rule(@list.List([thm("e0")]))(thm("match_traces_e0"))
  let receptive = thm("external_call_receptive")
  let rules = @bool.conjuncts_rule(thm("clight_step_rules")).to_array()
  let reuse_silent_step = seq([
    rw([silent]), @tactics.disch_then(h => @tactics.subst1_tac(h)), meson([]),
  ])
  // Only step_builtin and step_external_function can emit an event.
  let replace_external_call = seq([
    @tactics.disch_tac,
    @tactics.first_assum(call => @tactics.first_assum(matches =>
      @tactics.strip_assume_tac(
        @drule.match_mp(@drule.match_mp(receptive)(call))(matches),
      ),
    )),
    meson([rules[3], rules[23]]),
  ])
  let select_step = @tactics.orelse_tac(reuse_silent_step, replace_external_call)
  lemma(
    "clight_step_receptive",
    "\{args}, ∀ t2 : List[Event], \{step} → match_traces(genv_to_senv(clight_genv_genv(ge)), t1, t2) → " +
      "(∃ s2 : Clight_state, clight_step(ge, entry, s, t2, s2))",
    seq([gen, invert_step, select_step]),
  )
  lemma(
    "clight_step_trace_length",
    "\{args}, \{step} → LENGTH(t1) <= 1",
    seq([
      gen, invert_step,
      rw([@lists.thm("LENGTH"), @calc_num.num_reduce_conv(tm("0 <= 1"))]),
      @tactics.first_assum(h => @tactics.accept_tac(
        @drule.match_mp(thm("external_call_trace_length"))(h),
      )),
    ]),
  )
  lemma(
    "clight_semantics_receptive",
    "∀ p : Clight_program, smallstep_receptive(clight_semantics1(p))",
    seq([
      rw(["smallstep_receptive", "smallstep_single_events", "clight_semantics1", "clight_step1",
        "smallstep_semantics_gen", "smallstep_run", "smallstep_step", "smallstep_globalenv",
        "smallstep_symbolenv"].map(thm)),
      meson([thm("clight_step_receptive"), thm("clight_step_trace_length")]),
    ]),
  )
}
