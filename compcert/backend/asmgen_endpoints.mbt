// CompCert v3.18, riscV/Asmgenproof.v, initial and final states.
// See asmgen.mbt for the license. Both machines start with the same
// memory and a null stack and return address. R10 carries the result.

///|
fn prove_asmgen_endpoints() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let apply = cminorgen_apply
  let program = [thm("asmgen_match_prog"), thm("match_program")]
  let preg = @ind_types.distinctness("asm_preg")
  let ir = @ind_types.distinctness("asm_ireg")
  let values = @ind_types.distinctness("val")
  let empty = @bool.conjunct1(thm("asmgen_match_stack_rules"))
  lemma("asmgen_transf_initial_states", asmgen_context + (
    #|(∀ s1 : Mach_state, mach_initial_state(p, s1) →
    #| (∃ s2 : Asm_state, asm_initial_state(tp, s2) &&
    #|   asmgen_match_states(reloc, genv_globalenv(p), s1, s2)))
  ), seq([
    gens, @tactics.disch_then(prog => {
      let matched = @simp.rewrite_rule(@list.List(program))(prog)
      let main = apply("match_program_gen_main", [matched])
      let symbols = apply("asmgen_symbols_preserved", [prog])
      let memory = apply("genv_init_mem_match", [matched])
      seq([
        gens, rw([thm("mach_initial_state_cases")]),
        @tactics.disch_then(ex => stacking_choose(["(fb : Positive)", "(m0 : Mem)"], ex, body => {
          let a = @bool.conjuncts_rule(body).to_array()
          let init = apply("asm_initial_state_rules", [@drule.match_mp(memory)(a[1])])
          let start = @kernel.rand(@kernel.concl(init))
          seq([
            @tactics.exists_tac(start), rw([init, a[0]]),
            @tactics.match_mp_tac(@bool.conjuncts_rule(thm("asmgen_match_states_rules")).unsafe_nth(1)),
            rw([empty, thm("mem_extends_refl"), thm("asmgen_agree"), thm("mach_parent_sp"), thm("mach_parent_ra"),
              thm("genv_symbol_address"), main, symbols, a[2], thm("emap_set"), thm("emap_init"),
              thm("vnullptr"), thm("archi_ptr64"), @bool.conjunct2(thm("val_lessdef_rules")),
              @ind_types.injectivity("asm_preg"), preg, @equal.gsym(preg), ir, @equal.gsym(ir), values, @equal.gsym(values)]),
          ])
        })),
      ])
    }),
  ]))
  let output = @tactics.prove(tm("loc_result(signature_main) == One(R10)"),
    rw(["signature_main", "loc_result", "proj_sig_res", "sig_res", "proj_xtype"].map(thm)))
  lemma("asmgen_transf_final_states", asmgen_reloc + (
    #|∀ ge : Mach_genv, ∀ s1 : Mach_state, ∀ s2 : Asm_state, ∀ r : Word[32],
    #|asmgen_match_states(reloc, ge, s1, s2) → mach_final_state(s1, r) → asm_final_state(s2, r)
  ), seq([
    gens, @tactics.disch_tac, @tactics.disch_then(tailcall_inversion("mach_final_state", [
      output, @ind_types.injectivity("rpair"),
    ])),
    tailcall_assume_head("asmgen_match_states", asmgen_match_inversion()),
    @tactics.match_mp_tac(thm("asm_final_state_rules")),
    @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([thm("mach_parent_ra")]))),
    tailcall_assume_head("asmgen_agree", ag => seq([
      @tactics.mp_tac(@bool.spec(tm("R10"), apply("asmgen_preg_val", [ag]))),
      kildall_asm_rw([thm("asm_preg_of"), thm("val_lessdef_iff"), values, @equal.gsym(values)]),
      @tactics.disch_then(eq => rw([eq])),
    ])),
  ]))
}
