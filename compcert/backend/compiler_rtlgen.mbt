// CompCert v3.18, driver/Compiler.v. See LICENSE for the INRIA
// Non-Commercial License. Extend the Clight semantics2 fragment by RTLgen.

///|
fn prove_compiler_clight_to_rtl() -> Unit raise {
  let params = selection_options + "∀ likely : \{rtlgen_likely}, ∀ p : Clight_program, "
  let result = "compiler_clight_to_rtl(\{selection_flags}, likely, p)"
  def("compiler_clight_to_rtl", params + result +
    " == bind(compiler_clight_to_cminorsel(\{selection_flags}, p), rtlgen_transl_program(likely))")
  lemma("compiler_clight_to_rtl_correct", params + (
    $|∀ tp : Program[Fundef[Rtl_function], Unit], \{result} == OK(tp) →
    #|  smallstep_forward_simulation(clight_semantics2(p), rtl_semantics(tp))
  ), seq([
    rw([thm("compiler_clight_to_rtl")]), @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.disch_then(h => @tactics.choose_then(parts => {
      let first = cminorgen_apply("compiler_clight_to_cminorsel_correct", [@bool.conjunct1(parts)])
      let second = cminorgen_apply("rtlgen_transf_program_correct", [@bool.conjunct2(parts)])
      @tactics.accept_tac(cminorgen_apply("smallstep_compose_forward_simulations", [first, second]))
    })(cminorgen_apply("bind_inversion", [h]))),
  ]))
}
