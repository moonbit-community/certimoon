// CompCert v3.18, driver/Compiler.v. See compiler_linear.mbt.
// Extend the smaller compiler from Clight semantics2 by one pass.
// Asmgen will provide the return offsets for the Mach semantics.

///|
fn prove_compiler_clight_to_mach() -> Unit raise {
  let params = selection_options + "∀ likely : \{rtlgen_likely}, ∀ ra : \{allocation_regalloc_ty}, " +
    linearize_oracle_arg + "∀ debug : Bool, ∀ p : Clight_program, "
  let args = "(\{selection_flags}, likely, ra, enumerate_aux, debug, p)"
  let result = "compiler_clight_to_mach" + args
  def("compiler_clight_to_mach", params + result +
    " == bind(compiler_clight_to_linear\{args}, stacking_transf_program)")
  lemma("compiler_clight_to_mach_correct", params + (
    $|∀ tp : Mach_program, \{result} == OK(tp) →
    $|  (\{stacking_offsets}smallstep_forward_simulation(clight_semantics2(p), mach_semantics(rao, tp)))
  ), seq([
    rw([thm("compiler_clight_to_mach")]), @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.disch_then(ok => @tactics.choose_then(parts => {
      let front = cminorgen_apply("compiler_clight_to_linear_correct", [@bool.conjunct1(parts)])
      let back = cminorgen_apply("stacking_transf_program_correct", [@bool.conjunct2(parts)])
      seq([@tactics.gen_tac, @tactics.disch_then(offsets => {
        let stacked = @drule.match_mp(back)(offsets)
        @tactics.accept_tac(cminorgen_apply("smallstep_compose_forward_simulations", [front, stacked]))
      })])
    })(cminorgen_apply("bind_inversion", [ok]))),
  ]))
}
