// Cshmgenproof.v, initial and final states and program correctness.
// See cshmgenproof.mbt for the license.

///|
fn prove_cshmgen_correctness() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (rules : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(rules))
  let prog = "(prog : Clight_program)"
  let tp = "(tp : Csharpminor_program)"
  let ce = "ctypes_prog_comp_env((cu : Clight_program))"
  let signature = "ctypes_signature_of_type(NIL, ctypes_type_int32s, cc_default)"
  let match_prog = "∀ prog : Clight_program, ∀ tp : Csharpminor_program, cshmgen_match_prog(prog, tp) → "
  let states = @bool.conjuncts_rule(thm("cshmgen_match_states_rules")).to_array()
  let final_diagram = "(∀ s1 : Clight_state, ∀ s2 : Csharpminor_state, ∀ r : Word[32], cshmgen_match_states(prog, tp, s1, s2) → clight_final_state(s1, r) → csharpminor_final_state(s2, r))"
  let constructor_rules = [
    @ind_types.distinctness("clight_state"), @ind_types.injectivity("clight_state"),
    @ind_types.distinctness("clight_cont"), @ind_types.injectivity("clight_cont"),
  ]
  let invert = (name : String) => @tactics.first_x_assum(h => {
    let (head, _) = @basics.strip_comb(@kernel.concl(h))
    guard head is Const(id, _) && name == id else { raise Failure("expected " + name) }
    seq([
      @tactics.mp_tac(@simp.once_rewrite_rule(@list.List([thm(name + "_cases")]))(h)),
      asm_rw(constructor_rules), strip, subst_vars(),
    ])
  })
  let main_signature = @tactics.prove(tm("\{signature} == signature_main"), seq([
    rw([thm("ctypes_signature_of_type"), thm("ctypes_rettype_of_type"), thm("ctypes_type_int32s"), thm("signature_main"), @lists.thm("MAP")]),
    cshmgen_match_conv(), rw([thm("ctypes_argtype_of_type")]), cshmgen_match_conv(), rw([]),
  ]))
  let assume_consequent = (name : String, n : Int) =>
    cshmgen_apply_facts(thm(name), n, h => @tactics.assume_tac(h))
  let link = [thm("cshmgen_match_prog")]
  let simpl_ge = [thm("clight_globalenv"), thm("clight_genv_genv")]
  let simpl_main = [thm("ctypes_program_of_program"), thm("prog_main")]
  let tcall = "Csharpminor_Callstate((tf : Csharpminor_fundef), NIL, Csharpminor_Kstop, (m0 : Mem))"
  lemma("cshmgen_transl_initial_states", match_prog + (
    #|(∀ s1 : Clight_state, clight_initial_state(prog, s1) →
    #| (∃ s2 : Csharpminor_state, csharpminor_initial_state(tp, s2) && cshmgen_match_states(prog, tp, s1, s2)))
  ), seq([
    gens, strip, invert("clight_initial_state"),
    @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List(simpl_ge))),
    cshmgen_apply_facts(thm("cshmgen_function_ptr_translated"), 2, h => @tactics.strip_assume_tac(h)),
    assume_consequent("cshmgen_transl_fundef_sig2", 2),
    @tactics.first_assum(h => {
      let (head, _) = @basics.strip_comb(@kernel.concl(h))
      guard head is Const("cshmgen_match_prog", _) else { raise Failure("expected program matching") }
      let full = @simp.rewrite_rule(@list.List(link))(h)
      let main = @drule.match_mp(thm("match_program_gen_main"))(full)
      let init = @drule.match_mp(thm("genv_init_mem_match"))(full)
      let symbol = @drule.match_mp(thm("cshmgen_symbols_preserved"))(h)
      seq([
        @tactics.assume_tac(@simp.rewrite_rule(@list.List(simpl_main))(main)),
        cshmgen_apply_facts(init, 1, applied => @tactics.assume_tac(applied)), @tactics.assume_tac(symbol),
      ])
    }),
    @tactics.exists_tac(tm(tcall)),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([
        @tactics.match_mp_tac(thm("csharpminor_initial_state_rules")),
        @tactics.exists_tac(tm("(b : Positive)")), asm_rw([main_signature]),
      ]),
      seq([
        @tactics.match_mp_tac(states[1]),
        @tactics.exists_tac(tm("(cu : Clight_program)")), @tactics.exists_tac(tm(ce)),
        @tactics.exists_tac(tm("(NIL : List[Ctypes_type])")), @tactics.exists_tac(tm("ctypes_type_int32s")),
        @tactics.exists_tac(tm("cc_default")),
        asm_rw([thm("clight_is_call_cont"), thm("cshmgen_match_cont_rules"), thm("val_has_argtype_list"), thm("list_forall2_rules"), @lists.thm("MAP")]),
        cshmgen_match_conv(), rw([]),
      ]),
    ])),
  ]))
  lemma("cshmgen_transl_final_states", "∀ prog : Clight_program, ∀ tp : Csharpminor_program, " + final_diagram,
    seq([
      gens, strip, invert("clight_final_state"), invert("cshmgen_match_states"), invert("cshmgen_match_cont"),
      @tactics.match_accept_tac(thm("csharpminor_final_state_rules")),
    ]))
  let semantics = "smallstep_forward_simulation(clight_semantics2(prog), csharpminor_semantics(tp))"
  let unfold = [
    "clight_semantics2", "csharpminor_semantics", "smallstep_semantics", "smallstep_semantics_gen",
    "smallstep_run", "smallstep_plus_run", "smallstep_initial_state", "smallstep_final_state",
    "smallstep_step", "smallstep_globalenv", "smallstep_symbolenv", "clight_globalenv", "clight_genv_genv",
  ].map(thm)
  let diagram = @bool.ispecl(@list.List([
    tm("clight_semantics2(\{prog})"), tm("csharpminor_semantics(\{tp})"), tm("cshmgen_match_states(\{prog}, \{tp})"),
  ]), thm("smallstep_forward_simulation_plus"))
  lemma("cshmgen_transl_program_correct", match_prog + semantics, seq([
    gens, @tactics.disch_then(h => {
      let preserved = @drule.match_mp(thm("cshmgen_senv_preserved"))(h)
      let senv = @simp.rewrite_rule(@list.List([thm("senv_equiv")]))(preserved)
      let public_symbols = @bool.conjunct1(@bool.conjunct2(senv))
      let init = @drule.match_mp(thm("cshmgen_transl_initial_states"))(h)
      let steps = @simp.rewrite_rule(@list.List(unfold))(@drule.match_mp(thm("cshmgen_transl_step"))(h))
      let mut applied = @simp.rewrite_rule(@list.List(unfold))(diagram)
      let terminal = @bool.specl(@list.List([tm(prog), tm(tp)]), thm("cshmgen_transl_final_states"))
      for premise in [public_symbols, init, terminal, steps] {
        applied = @drule.match_mp(applied)(premise)
      }
      seq([rw(unfold), @tactics.match_accept_tac(applied)])
    }),
  ]))
  lemma("cshmgen_transf_program_correct",
    "∀ prog : Clight_program, ∀ tp : Csharpminor_program, cshmgen_transl_program(prog) == OK(tp) → " + semantics,
    seq([gens, strip, assume_consequent("cshmgen_transf_program_match", 1),
      cshmgen_apply_facts(thm("cshmgen_transl_program_correct"), 1, h => @tactics.match_accept_tac(h)),
    ]))
}
