// CompCert v3.18, driver/Compiler.v. See compiler_linear.mbt.
// This compiler starts at Clight semantics2 and goes directly from
// RTLgen to Allocation. The same relocation function controls Selection,
// Asmgen and the return offsets used in the intervening Mach semantics.

///|
fn prove_compiler_clight_to_asm() -> Unit raise {
  let params = selection_options + "∀ likely : \{rtlgen_likely}, ∀ ra : \{allocation_regalloc_ty}, " +
    linearize_oracle_arg + "∀ debug : Bool, ∀ p : Clight_program, "
  let args = "(\{selection_flags}, likely, ra, enumerate_aux, debug, p)"
  let mach = "compiler_clight_to_mach" + args
  let result = "compiler_clight_to_asm" + args
  def("compiler_clight_to_asm", params + result +
    " == bind(\{mach}, asmgen_transf_program(reloc))")
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let expand = thm("compiler_clight_to_asm")
  lemma("compiler_clight_to_asm_correct", params + (
    $|∀ tp : Asm_program, \{result} == OK(tp) →
    #|  smallstep_forward_simulation(clight_semantics2(p), asm_semantics(tp))
  ), seq([
    rw([expand]), gens,
    @tactics.disch_then(ok => @tactics.choose_then(parts => {
      let front = cminorgen_apply("compiler_clight_to_mach_rv64_correct", [@bool.conjunct1(parts)])
      let back = cminorgen_apply("asmgen_transf_program_correct", [@bool.conjunct2(parts)])
      @tactics.accept_tac(cminorgen_apply("smallstep_compose_forward_simulations", [front, back]))
    })(cminorgen_apply("bind_inversion", [ok]))),
  ]))
  // Failures from either side of the Mach boundary keep their original
  // error list, including function names and instruction positions.
  lemma("compiler_clight_to_asm_error", params + (
    $|∀ err : List[Errcode], (\{result} == Error(err)) ==
    $|  (\{mach} == Error(err) ||
    $|    (∃ mp : Mach_program, \{mach} == OK(mp) && asmgen_transf_program(reloc, mp) == Error(err)))
  ), seq([
    gens, rw([expand]),
    g => {
      let lhs = @equal.lhand(@equal.lhand(g.1))
      let mp = @kernel.rand(@kernel.rator(lhs))
      @tactics.struct_cases_tac(@bool.ispec(mp, @ind_types.cases("res")))(g)
    },
    rw([thm("bind"), @ind_types.distinctness("res"), @ind_types.injectivity("res")]),
    op_meson([]),
  ]))
}
