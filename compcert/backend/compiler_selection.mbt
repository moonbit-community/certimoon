// CompCert v3.18, driver/Compiler.v. See LICENSE for the INRIA
// Non-Commercial License. Extend the Clight semantics2 fragment by
// instruction selection. The four target choices stay explicit.

///|
fn prove_compiler_clight_to_cminorsel() -> Unit raise {
  let params = selection_options + "∀ p : Clight_program, "
  let result = "compiler_clight_to_cminorsel(\{selection_flags}, p)"
  def("compiler_clight_to_cminorsel", params + result +
    " == bind(compiler_clight_to_cminor(p), selection_sel_program(\{selection_flags}))")
  lemma("compiler_clight_to_cminorsel_correct", params + (
    $|∀ tp : Cminorsel_program, \{result} == OK(tp) →
    #|  smallstep_forward_simulation(clight_semantics2(p), cminorsel_semantics(tp))
  ), seq([
    rw([thm("compiler_clight_to_cminorsel")]), @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.disch_then(h => @tactics.choose_then(parts => {
      let first = cminorgen_apply("compiler_clight_to_cminor_correct", [@bool.conjunct1(parts)])
      let second = cminorgen_apply("selection_transf_program_correct", [@bool.conjunct2(parts)])
      @tactics.accept_tac(cminorgen_apply("smallstep_compose_forward_simulations", [first, second]))
    })(cminorgen_apply("bind_inversion", [h]))),
  ]))
}
