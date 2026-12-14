// CompCert v3.18, driver/Compiler.v. See compiler_linear.mbt.
// Extend the smaller compiler from Clight semantics2 by one pass.
// The RV64 specialization below uses the return offsets proved in Asmgen.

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

///|
/// Instantiate the abstract return-address predicate. Asmgen and
/// Selection use the same symbol relocation oracle.
fn prove_compiler_mach_rv64() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let args = "(\{selection_flags}, likely, ra, enumerate_aux, debug, p)"
  let params = selection_options + "∀ likely : \{rtlgen_likely}, ∀ ra : \{allocation_regalloc_ty}, " +
    linearize_oracle_arg + "∀ debug : Bool, ∀ p : Clight_program, "
  let target = "mach_semantics(asmgen_return_address_offset(reloc), tp)"
  let oracle = "(reloc : (Positive) -> Bool)"
  let rao = tm("asmgen_return_address_offset(\{oracle})")
  let offsets = @bool.spec(tm(oracle), thm("asmgen_return_address_exists"))
  let instantiate = (name : String) => seq([
    gens, @tactics.disch_then(h => {
      let sim = cminorgen_apply(name, [h])
      @tactics.accept_tac(@bool.mp(@bool.spec(rao, sim), offsets))
    }),
  ])
  lemma("stacking_transf_program_rv64_correct", asmgen_reloc + (
    #|∀ p : Linear_program, ∀ tp : Mach_program, stacking_transf_program(p) == OK(tp) →
    $|smallstep_forward_simulation(linear_semantics(p), \{target})
  ), instantiate("stacking_transf_program_correct"))
  lemma("compiler_clight_to_mach_rv64_correct", params + (
    $|∀ tp : Mach_program, compiler_clight_to_mach\{args} == OK(tp) →
    $|smallstep_forward_simulation(clight_semantics2(p), \{target})
  ), instantiate("compiler_clight_to_mach_correct"))
}
