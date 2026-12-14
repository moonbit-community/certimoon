// CompCert v3.18, riscV/Asmgenproof.v, return to the caller.
// See asmgen.mbt for the license. The callee already jumped to the
// return address. Popping a Mach frame takes no additional Asm step.

///|
fn asmgen_match_inversion() -> @tactics.ThmTactic raise {
  tailcall_inversion("asmgen_match_states",
    tailcall_constructor_rules(["mach_state"]))
}

///|
fn prove_asmgen_resume() -> Unit raise {
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let frames = tailcall_inversion("asmgen_match_stack",
    tailcall_constructor_rules(["list"]) + [@ind_types.injectivity("mach_stackframe")])
  lemma("asmgen_match_resume", asmgen_reloc + (
    #|∀ ge : Mach_genv, ∀ s : List[Mach_stackframe], ∀ fb : Positive, ∀ sp : Val,
    #|∀ ra : Val, ∀ c : Mach_code, ∀ ms : Mach_regset, ∀ m : Mem, ∀ st : Asm_state,
    #|asmgen_match_states(reloc, ge, Mach_Returnstate(CONS(Mach_Stackframe(fb, sp, ra, c), s), ms, m), st) →
    #|asmgen_match_states(reloc, ge, Mach_State(s, fb, sp, c, ms, m), st)
  ), seq([
    gen, @tactics.disch_then(asmgen_match_inversion()),
    tailcall_assume_head("asmgen_match_stack", frames),
    @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([thm("mach_parent_sp"), thm("mach_parent_ra")]))),
    subst_vars(), @tactics.assum_list(facts => {
      let h = (name : String) => stacking_hyp(facts.to_array(), name)
      let next = cminorgen_apply("asmgen_match_running", [
        h("asmgen_match_stack"), h("genv_find_funct_ptr"), h("mem_extends"),
        h("asmgen_transl_code_at_pc"), h("asmgen_agree"),
      ])
      @tactics.accept_tac(@simp.rewrite_rule(@list.List([]))(next))
    }),
  ]))
}
