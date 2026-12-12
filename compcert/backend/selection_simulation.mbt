// CompCert v3.18, Selectionproof.v, transf_program_correct.
// See selection.mbt for the license.

///|
/// Preserve typing through a matching target run, a silent source
/// transition or the bounded source computation after if-conversion.
fn selection_typed_step(prog : @kernel.Thm, wt : @kernel.Thm) -> @tactics.Tactic raise {
  let diagram = cminorgen_apply("selection_sel_step_correct", [prog])
  let reduction = cminorgen_apply("cminortyping_subject_reduction", [wt])
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  seq([gens, @tactics.disch_then(run => seq([
    @tactics.gen_tac, @tactics.disch_then(relation => {
      let (state, typed) = @bool.conj_pair(relation)
      let post = @drule.match_mp(@drule.match_mp(reduction)(run))(typed)
      let step = @drule.match_mp(@drule.match_mp(@drule.match_mp(diagram)(run))(state))(typed)
      let plus = @tactics.choose_then(h => {
        let (transition, next) = @bool.conj_pair(h)
        seq([@tactics.disj1_tac, @tactics.exists_tac(@kernel.rand(@kernel.concl(transition))),
          rw([transition, next, post])])
      })
      let silent = (h : @kernel.Thm) => {
        let facts = @bool.conjuncts_rule(h).to_array()
        seq([
          @tactics.disj1_tac, @tactics.exists_tac(@kernel.rand(@kernel.concl(state))),
          rw(facts + [thm("smallstep_star_refl"), post]),
        ])
      }
      let later = @tactics.choose_then(y => @tactics.choose_then(h => {
        let (transition, eventual) = @bool.conj_pair(h)
        let n = @basics.strip_comb(@kernel.concl(eventual)).1.unsafe_nth(3)
        let both = cminorgen_apply("smallstep_eventually_and_invariant", [reduction, eventual, post])
        seq([
          @tactics.disj2_tac, @tactics.exists_tac(n), @tactics.exists_tac(@kernel.rand(@kernel.concl(transition))),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            seq([@tactics.match_mp_tac(thm("smallstep_plus_one")), @tactics.accept_tac(transition)]),
            @tactics.accept_tac(@equal.conv_rule(@equal.depth_conv(@equal.beta_conv), both)),
          ])),
        ])
      })(y))
      @tactics.disj_cases_then2(plus, @tactics.disj_cases_then2(silent, later))(step)
    }),
  ]))])
}

///|
fn prove_selection_correct() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let goal = "smallstep_forward_simulation(cminor_semantics(p), cminorsel_semantics(tp))"
  let unfold = [
    "cminor_semantics", "cminorsel_semantics", "smallstep_semantics", "smallstep_semantics_gen",
    "smallstep_run", "smallstep_plus_run", "smallstep_star_run", "smallstep_eventually_run",
    "smallstep_initial_state", "smallstep_final_state", "smallstep_step", "smallstep_globalenv",
    "smallstep_symbolenv",
  ].map(thm)
  let states = "(s : Cminor_state) => (ts : Cminorsel_state) => \{selection_states}s, ts) && cminortyping_wt_state(s)"
  let rule = @bool.ispecl(@list.List([
    tm("cminor_semantics((p : Cminor_program))"), tm("cminorsel_semantics((tp : Cminorsel_program))"), tm(states),
  ]), thm("smallstep_forward_simulation_eventually_star"))
  let theorem = @simp.rewrite_rule(@list.List(unfold))(rule)
  lemma("selection_sel_program_correct", selection_prog_params + selection_prog + " → " + goal,
    seq([gens, @tactics.disch_then(h => {
      let wt = cminorgen_apply("selection_wt_prog", [h])
      let senv = cminorgen_apply("selection_senv_preserved", [h])
      let fields = @simp.rewrite_rule(@list.List([thm("senv_equiv")]))(senv)
      let symbols = @bool.conjunct1(@bool.conjunct2(fields))
      let init = cminorgen_apply("selection_sel_initial_states", [h])
      let initial_type = cminorgen_apply("cminortyping_wt_initial_state", [wt])
      let first = @bool.mp(theorem, symbols)
      let apply = @tactics.subgoal_then(@basics.dest_imp(@kernel.concl(first)).0, initial => {
        let second = @bool.mp(first, initial)
        @tactics.subgoal_then(@basics.dest_imp(@kernel.concl(second)).0, terminal =>
          @tactics.match_mp_tac(@bool.spec(tm("selection_measure"), @bool.mp(second, terminal))))
      })
      seq([rw(unfold), @tactics.thenl(apply, @list.List([
        seq([gens, @tactics.disch_then(start => @tactics.choose_then(result => {
          let (target, matched) = @bool.conj_pair(result)
          seq([@tactics.exists_tac(@kernel.rand(@kernel.concl(target))),
            rw([target, matched, @drule.match_mp(initial_type)(start)])])
        })(@drule.match_mp(init)(start)))]),
        seq([gens, @tactics.disch_then(pair =>
          @tactics.match_accept_tac(cminorgen_apply("selection_sel_final_states", [@bool.conjunct1(pair)])))]),
        selection_typed_step(h, wt),
      ]))])
    })]))
  lemma("selection_transf_program_correct", selection_prog_params +
    "selection_sel_program(\{selection_flags}, p) == OK(tp) → " + goal,
    seq([gens, @tactics.disch_then(tr => {
      let matched = cminorgen_apply("selection_transf_program_match", [tr])
      @tactics.accept_tac(cminorgen_apply("selection_sel_program_correct", [matched]))
    })]))
}
