// CompCert v3.18, backend/RTLgenproof.v. See rtlgen.mbt for the license.
// A translated entry point starts in an empty stack. At termination
// the source integer cannot lose information under Val.lessdef.

///|
fn prove_rtlgen_endpoints() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let states = @bool.conjuncts_rule(thm("rtlgen_match_states_rules")).to_array()
  let stop = @bool.conjunct1(thm("rtlgen_match_stacks_rules"))
  lemma("rtlgen_transl_initial_states", rtlgen_prog_params + rtlgen_prog + (
    #| → (∀ s : Cminorsel_state, cminorsel_initial_state(p, s) →
    #|    (∃ r : Rtl_state, rtl_initial_state(tp, r) && rtlgen_match_states(likely, s, r)))
  ), seq([
    gens, @tactics.disch_then(h => {
      let full = @simp.rewrite_rule(@list.List([thm("rtlgen_match_prog"), thm("match_program")]))(h)
      let main = cminorgen_apply("match_program_gen_main", [full])
      let memory = cminorgen_apply("genv_init_mem_match", [full])
      let symbols = cminorgen_apply("rtlgen_symbols_preserved", [h])
      let translated = cminorgen_apply("rtlgen_function_ptr_translated", [h])
      seq([
        rw([thm("cminorsel_initial_state_cases")]), strip, subst_vars(),
        cshmgen_apply_facts(translated, 1, @tactics.strip_assume_tac),
        cshmgen_apply_facts(memory, 1, fact => @tactics.assume_tac(fact)),
        cshmgen_apply_facts(thm("rtlgen_sig_transl_function"), 1, fact => @tactics.assume_tac(fact)),
        @tactics.exists_tac(tm("Callstate(NIL, (tfd : Fundef[Rtl_function]), NIL, (m0 : Mem))")),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([
            @tactics.match_mp_tac(thm("rtl_initial_state_rules")),
            @tactics.exists_tac(tm("(b : Positive)")), @simp.asm_rewrite_tac(@list.List([symbols, main])),
          ]),
          seq([
            @tactics.match_mp_tac(states[1]),
            @simp.asm_rewrite_tac(@list.List([stop, thm("val_lessdef_list_nil"), thm("mem_extends_refl")])),
          ]),
        ])),
      ])
    }),
  ]))
  let integer = @tactics.prove(tm("∀ n : Word[32], ∀ v : Val, val_lessdef(Vint(n), v) == (v == Vint(n))"),
    rw([thm("val_lessdef_cases"), @ind_types.distinctness("val"), @equal.gsym(@ind_types.distinctness("val"))]))
  let constructors = [
    @ind_types.distinctness("cminorsel_state"), @ind_types.injectivity("cminorsel_state"),
    @ind_types.distinctness("cminorsel_cont"), @ind_types.injectivity("cminorsel_cont"),
  ]
  lemma("rtlgen_transl_final_states", (
    $|∀ likely : \{rtlgen_likely}, ∀ s : Cminorsel_state, ∀ r : Rtl_state, ∀ n : Word[32],
    #|rtlgen_match_states(likely, s, r) → cminorsel_final_state(s, n) → rtl_final_state(r, n)
  ), seq([
    strip, cminorgen_invert("cminorsel_final_state", []),
    cminorgen_invert("rtlgen_match_states", constructors),
    cminorgen_invert("rtlgen_match_stacks", constructors),
    @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([integer]))), subst_vars(),
    @tactics.match_accept_tac(thm("rtl_final_state_rules")),
  ]))
}

///|
/// Use the well-founded order from the step diagram for silent source
/// transitions that emit no RTL instruction.
fn rtlgen_simulation(wf : @kernel.Thm, diagram : @kernel.Thm) -> @tactics.Tactic raise {
  let tm = @common.tm
  let unfold = [
    "cminorsel_semantics", "rtl_semantics", "smallstep_semantics", "smallstep_semantics_gen",
    "smallstep_run", "smallstep_plus_run", "smallstep_star_run", "smallstep_initial_state",
    "smallstep_final_state", "smallstep_step", "smallstep_globalenv", "smallstep_symbolenv",
  ].map(thm)
  let likely = tm("(likely : \{rtlgen_likely})")
  let rule = @bool.ispecl(@list.List([
    tm("cminorsel_semantics((p : Cminorsel_program))"),
    tm("rtl_semantics((tp : Program[Fundef[Rtl_function], Unit]))"),
    tm("rtlgen_match_states((likely : \{rtlgen_likely}))"),
  ]), thm("smallstep_forward_simulation_star_wf"))
  let theorem = @simp.rewrite_rule(@list.List(unfold))(rule)
  seq([
    @tactics.repeat_tac(@tactics.gen_tac), @tactics.disch_then(h => {
      let senv = cminorgen_apply("rtlgen_senv_preserved", [h])
      let fields = @simp.rewrite_rule(@list.List([thm("senv_equiv")]))(senv)
      let symbols = @bool.conjunct1(@bool.conjunct2(fields))
      let init = cminorgen_apply("rtlgen_transl_initial_states", [h])
      let terminal = @bool.spec(likely, thm("rtlgen_transl_final_states"))
      let progress = @drule.match_mp(diagram)(h)
      let order = @kernel.rand(@kernel.concl(wf))
      let simulation = @bool.spec(order, rtlgen_apply(theorem, [symbols, init, terminal]))
      seq([rw(unfold), @tactics.match_accept_tac(rtlgen_apply(simulation, [wf, progress]))])
    }),
  ])
}

///|
fn prove_rtlgen_correct() -> Unit raise {
  let goal = "smallstep_forward_simulation(cminorsel_semantics(p), rtl_semantics(tp))"
  lemma("rtlgen_transl_program_correct", rtlgen_prog_params + rtlgen_prog + " → " + goal,
    rtlgen_simulation(thm("rtlgen_lt_state_wf"), thm("rtlgen_transl_step_correct")))
  lemma("rtlgen_transf_program_correct", rtlgen_prog_params +
    "rtlgen_transl_program(likely, p) == OK(tp) → " + goal, seq([
      @tactics.repeat_tac(@tactics.gen_tac), @tactics.disch_then(h => {
        let matched = cminorgen_apply("rtlgen_transf_program_match", [h])
        @tactics.accept_tac(cminorgen_apply("rtlgen_transl_program_correct", [matched]))
      }),
    ]))
}
