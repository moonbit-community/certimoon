// CompCert v3.18, driver/Compiler.v, the adjacent Cshmgen and
// Cminorgen passes. See LICENSE for the INRIA Non-Commercial License.
// The input here is Clight after SimplLocals, with semantics2. Stop at
// Cminor, before instruction selection. Printing and timing are omitted.

///|
fn prove_compiler_clight_to_cminor() -> Unit raise {
  def("compiler_clight_to_cminor",
    "∀ p : Clight_program, compiler_clight_to_cminor(p) == bind(cshmgen_transl_program(p), cminorgen_transl_program)")
  lemma("compiler_clight_to_cminor_correct",
    (
      #|∀ p : Clight_program, ∀ tp : Cminor_program, compiler_clight_to_cminor(p) == OK(tp) →
      #|  smallstep_forward_simulation(clight_semantics2(p), cminor_semantics(tp))
    ),
    seq([
      rw([thm("compiler_clight_to_cminor")]), @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(h => @tactics.choose_then(parts => {
        let first = @drule.match_mp(thm("cshmgen_transf_program_correct"))(@bool.conjunct1(parts))
        let second = @drule.match_mp(thm("cminorgen_transf_program_correct"))(@bool.conjunct2(parts))
        let compose = @drule.match_mp(thm("smallstep_compose_forward_simulations"))(first)
        @tactics.accept_tac(@drule.match_mp(compose)(second))
      })(@drule.match_mp(thm("bind_inversion"))(h))),
    ]))
}
