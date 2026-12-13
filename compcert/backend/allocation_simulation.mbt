// CompCert v3.18, backend/Allocproof.v, semantic preservation.
// See allocation.mbt for the license. allocation_match_states_wt
// recovers the source typing invariant from the witnesses in the
// matching relation. Thus step_simulation needs no extra wt_state
// premise and forward_simulation_plus can use this relation directly.
// The match_prog form is allocation_match_program_correct. The public
// success theorem specializes it to the program returned by the pass.

///|
fn prove_allocation_step() -> Unit raise {
  let skip = allocation_step_skip
  let live = allocation_step_live
  let frame = allocation_step_frame
  lemma("allocation_step_simulation", allocation_diagram, @tactics.thenl(
    allocation_step_cases(), @list.List([
      stage("nop", skip(0)), stage("move", skip(1)),
      stage("operation", live(false)), stage("dead operation", skip(3)),
      stage("load", live(true)), stage("dead load", skip(5)),
      stage("store", allocation_step_store), stage("call", allocation_step_call(7)),
      stage("tail call", allocation_step_call(8)), stage("builtin", allocation_step_builtin),
      stage("branch", allocation_step_branch(false)), stage("jump table", allocation_step_branch(true)),
      stage("return", allocation_step_return), stage("enter function", frame(13)),
      stage("external function", frame(14)), stage("resume caller", frame(15)),
    ]),
  ))
}

///|
fn prove_allocation_correct() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let tm = @common.tm
  let goal = "smallstep_forward_simulation(rtl_semantics(p), ltl_semantics(tp))"
  let unfold = [
    "rtl_semantics", "ltl_semantics", "smallstep_semantics", "smallstep_semantics_gen",
    "smallstep_run", "smallstep_plus_run", "smallstep_initial_state", "smallstep_final_state",
    "smallstep_step", "smallstep_globalenv", "smallstep_symbolenv",
  ].map(thm)
  let plus = @bool.ispecl(@list.List([
    tm("rtl_semantics((p : Program[Fundef[Rtl_function], Unit]))"),
    tm("ltl_semantics((tp : Ltl_program))"),
    tm("allocation_match_states((ra : \{allocation_regalloc_ty}), genv_globalenv((tp : Ltl_program)))"),
  ]), thm("smallstep_forward_simulation_plus"))
  let apply = @simp.rewrite_rule(@list.List(unfold))(plus)
  lemma("allocation_match_program_correct", allocation_context + goal, seq([
    gens, @tactics.disch_then(prog => {
      let get = (name : String) => cminorgen_apply("allocation_" + name, [prog])
      let senv = @simp.rewrite_rule(@list.List([thm("senv_equiv")]))(get("senv_preserved"))
      let symbols = @bool.conjunct1(@bool.conjunct2(senv))
      let simulation = rtlgen_apply(apply, [
        symbols, get("initial_states_simulation"), get("final_states_simulation"), get("step_simulation"),
      ])
      seq([rw(unfold), @tactics.accept_tac(simulation)])
    }),
  ]))
  lemma("allocation_transf_program_correct", allocation_program_args +
    "allocation_transf_program(ra, p) == OK(tp) → " + goal, seq([
      gens, @tactics.disch_then(h => {
        let matched = cminorgen_apply("allocation_transf_program_match", [h])
        @tactics.accept_tac(cminorgen_apply("allocation_match_program_correct", [matched]))
      }),
    ]))
}
