// CompCert v3.18, backend/Stackingproof.v, the simulation diagrams.
// See stacking_states.mbt for the license. The Coq theorem under
// match_prog is stacking_match_program_correct. Its corollary
// stacking_transf_program_correct accepts a successful translation.
// Both quantify the return-offset predicate after the two programs
// so the driver can supply the predicate when composing with Asmgen.

///|
fn prove_stacking_step() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let source = "genv_globalenv(p)"
  let target = "genv_globalenv(tp)"
  let rel = "stacking_match_states(\{source}, \{target}, "
  let invert = tailcall_inversion("stacking_match_states", tailcall_constructor_rules(["linear_state", "val"]))
  lemma("stacking_transf_step_correct", stacking_offsets +
    "(" + stacking_context + (
    #|(∀ s1 : Linear_state, ∀ t : List[Event], ∀ s2 : Linear_state,
    $| linear_step(\{source}, s1, t, s2) → lineartyping_wt_state(s1) →
    $| (∀ u1 : Mach_state, \{rel}s1, u1) →
    $|  (∃ u2 : Mach_state, smallstep_plus(mach_step(rao), \{target}, u1, t, u2) &&
    $|    \{rel}s2, u2)))))
  ), seq([
    gens, @tactics.disch_then(offsets => {
      // Same order as the Linear step rules. The return-offset
      // hypothesis is used only for a call that saves a continuation.
      let cases = [
        stacking_step_slots(true), stacking_step_slots(false),
        stacking_step_memory(2), stacking_step_memory(3), stacking_step_memory(4),
        stacking_step_call(offsets), stacking_step_exit(true), stacking_step_external(true),
        stacking_step_branch(8), stacking_step_branch(9), stacking_step_branch(10),
        stacking_step_branch(11), stacking_step_branch(12), stacking_step_exit(false),
        stacking_step_entry(true), stacking_step_external(false), stacking_step_entry(false),
      ]
      let translate = rw([thm("stacking_transl_code_eq"), thm("stacking_transl_instr")])
      seq([
        gens, @tactics.disch_tac, gens,
        @tactics.thenl(@tactics.disch_then(tailcall_inversion("linear_step", [])), @list.List(
          cases.mapi((i, proof) => stage("Linear step \{i}", seq([
            @tactics.disch_tac, gens, @tactics.disch_then(invert), translate, proof,
          ]))),
        )),
      ])
    }),
  ]))
}

///|
/// Strengthen the matching relation with source typing. Initial states
/// satisfy it and every Linear step preserves it independently of the
/// choice of return offsets.
fn prove_stacking_program_correct() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let goal = "smallstep_forward_simulation(linear_semantics(p), mach_semantics(rao, tp))"
  let unfold = [
    "linear_semantics", "mach_semantics", "smallstep_semantics", "smallstep_semantics_gen",
    "smallstep_run", "smallstep_plus_run", "smallstep_initial_state", "smallstep_final_state",
    "smallstep_step", "smallstep_globalenv", "smallstep_symbolenv",
  ].map(thm)
  let plus = kildall_spec_at(thm("smallstep_forward_simulation_plus"), [
    "linear_semantics((p : Linear_program))",
    "mach_semantics((rao : \{stacking_rao_type}), (tp : Mach_program))",
    (
      #|(s : Linear_state) => (u : Mach_state) => lineartyping_wt_state(s) &&
      #|  stacking_match_states(genv_globalenv((p : Linear_program)), genv_globalenv((tp : Mach_program)), s, u)
    ),
  ])
  let diagram = @simp.rewrite_rule(@list.List(unfold))(plus)
  let accept = (both : @kernel.Thm, typed : @kernel.Thm) => {
    let (run, related) = @bool.conj_pair(both)
    seq([
      @tactics.exists_tac(@kernel.rand(@kernel.concl(related))),
      @tactics.accept_tac(@bool.conj(run, @bool.conj(typed, related))),
    ])
  }
  lemma("stacking_match_program_correct", stacking_context + "(" + stacking_offsets + goal + ")", seq([
    gens, @tactics.disch_then(prog => seq([gens, @tactics.disch_then(offsets => {
      let apply = cminorgen_apply
      let wt = apply("stacking_wt_prog", [prog])
      let equivalence = @simp.rewrite_rule(@list.List([thm("senv_equiv")]))(
        apply("stacking_senv_preserved", [prog]))
      let symbols = @bool.conjunct1(@bool.conjunct2(equivalence))
      let initial = seq([gens, @tactics.disch_then(start => {
        let typed = apply("lineartyping_wt_initial_state", [wt, start])
        @tactics.choose_then(pair => accept(pair, typed))(apply("stacking_transf_initial_states", [prog, start]))
      })])
      let finish = seq([gens, cminorgen_intros(2, h =>
        @tactics.accept_tac(apply("stacking_transf_final_states", [@bool.conjunct2(h[0]), h[1]])))])
      let step = seq([gens, @tactics.disch_then(run => seq([gens, @tactics.disch_then(before => {
        let (typed, matched) = @bool.conj_pair(before)
        let after = apply("lineartyping_step_type_preservation", [wt, run, typed])
        let simulation = apply("stacking_transf_step_correct", [offsets, prog, run, typed, matched])
        @tactics.choose_then(pair => accept(pair, after))(simulation)
      })]))])
      seq([
        rw(unfold), @tactics.thenl(cminorgen_premises(diagram),
          @list.List([@tactics.accept_tac(symbols), initial, finish, step])),
      ])
    })])),
  ]))
  lemma("stacking_transf_program_correct", (
    #|∀ p : Linear_program, ∀ tp : Mach_program, stacking_transf_program(p) == OK(tp) →
    $|  (\{stacking_offsets}\{goal})
  ), seq([
    gens, @tactics.disch_then(ok => {
      let matched = cminorgen_apply("stacking_transf_program_match", [ok])
      @tactics.accept_tac(cminorgen_apply("stacking_match_program_correct", [matched]))
    }),
  ]))
}
