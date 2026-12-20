// CompCert v3.18, riscV/Asmgenproof.v, transf_program_correct.
// See asmgen.mbt for the license. The Mach semantics uses the same
// relocation decisions and return offsets as the RV64 translation.

///|
fn prove_asmgen_simulation() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let apply = cminorgen_apply
  let result = (
    #|smallstep_forward_simulation(mach_semantics(asmgen_return_address_offset(reloc), p), asm_semantics(tp))
  )
  let unfold = [
    "mach_semantics", "asm_semantics", "smallstep_semantics", "smallstep_semantics_gen",
    "smallstep_run", "smallstep_plus_run", "smallstep_initial_state", "smallstep_final_state",
    "smallstep_step", "smallstep_globalenv", "smallstep_symbolenv", "e0",
  ].map(thm)
  let oracle = tm("(reloc : (Positive) -> Bool)")
  let src = tm("(p : Mach_program)")
  let tgt = tm("(tp : Asm_program)")
  let offsets = linearize_mk("asmgen_return_address_offset", [oracle])
  let ge = linearize_mk("genv_globalenv", [src])
  let diagram = @bool.ispecl(@list.List([
    linearize_mk("mach_semantics", [offsets, src]),
    linearize_mk("asm_semantics", [tgt]),
    linearize_mk("asmgen_match_states", [oracle, ge]),
  ]), thm("smallstep_forward_simulation_star"))
  lemma("asmgen_match_program_correct", asmgen_context + result, seq([
    gens, @tactics.disch_then(prog => {
      let senv = @simp.rewrite_rule(@list.List([thm("senv_equiv")]))(apply("asmgen_senv_preserved", [prog]))
      let symbols = @bool.conjunct1(@bool.conjunct2(senv))
      let initial = apply("asmgen_transf_initial_states", [prog])
      let final_states = @bool.specl(@list.List([oracle, ge]), thm("asmgen_transf_final_states"))
      let simulation = rtlgen_apply(@simp.rewrite_rule(@list.List(unfold))(diagram),
        [symbols, initial, final_states])
      let measured = @bool.spec(tm("asmgen_measure"), simulation)
      let steps = apply("asmgen_step_simulation", [prog])
      seq([rw(unfold), @tactics.accept_tac(@drule.match_mp(measured)(steps))])
    }),
  ]))
  lemma("asmgen_transf_program_correct", asmgen_reloc + (
    #|∀ p : Mach_program, ∀ tp : Asm_program, asmgen_transf_program(reloc, p) == OK(tp) →
  ) + result, seq([
    gens, @tactics.disch_then(ok => {
      let matched = apply("asmgen_transf_program_match", [ok])
      @tactics.accept_tac(apply("asmgen_match_program_correct", [matched]))
    }),
  ]))
}
