// CompCert v3.18, riscV/Asmgenproof.v, inversion of match_states.
// See asmgen.mbt for the license. Expose just the witnesses not already
// determined by the source state. Register and memory names can then
// stay fixed when the instruction rules are used in the diagram.

///|
fn prove_asmgen_inversion() -> Unit raise {
  let env = asmgen_reloc + "∀ ge : Mach_genv, ∀ s : List[Mach_stackframe], ∀ fb : Positive, "
  let rest = "∀ ms : Mach_regset, ∀ m : Mem, ∀ st : Asm_state, "
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let invert = @tactics.disch_then(asmgen_match_inversion())
  let witnesses = (running : Bool) => @tactics.assum_list(facts => {
    let h = (name : String) => linearize_args(@kernel.concl(stacking_hyp(facts.to_array(), name)))
    let vars = [h("asmgen_agree")[2], h("mem_extends")[1]]
    if running {
      let at = h("asmgen_transl_code_at_pc")
      for i in [4, 6, 7, 8] { vars.push(at[i]) }
    }
    seq(vars.map(@tactics.exists_tac) + [kildall_asm_rw([])])
  })
  lemma("asmgen_match_running_inv", env + "∀ sp : Val, ∀ c : Mach_code, " + rest + (
    #|asmgen_match_states(reloc, ge, Mach_State(s, fb, sp, c, ms, m), st) →
    #| (∃ rs : Asm_regset, ∃ t0 : Mem, ∃ f : Mach_function, ∃ ep : Bool, ∃ tf : Asm_function, ∃ tc : Asm_code,
    #|  st == Asm_State(rs, t0) && asmgen_match_stack(reloc, ge, s) && asmgen_agree(ms, sp, rs) &&
    #|  mem_extends(m, t0) && (ep → rs(Asm_IR(Asm_X30)) == mach_parent_sp(s)) &&
    #|  genv_find_funct_ptr(ge, fb) == SOME(Internal(f)) &&
    #|  asmgen_transl_code_at_pc(reloc, ge, rs(Asm_PC), fb, f, c, ep, tf, tc))
  ), seq([gen, invert, witnesses(true)]))
  lemma("asmgen_match_call_inv", env + rest + (
    #|asmgen_match_states(reloc, ge, Mach_Callstate(s, fb, ms, m), st) →
    #| (∃ rs : Asm_regset, ∃ t0 : Mem, st == Asm_State(rs, t0) &&
    #|  asmgen_match_stack(reloc, ge, s) && asmgen_agree(ms, mach_parent_sp(s), rs) &&
    #|  mem_extends(m, t0) && rs(Asm_PC) == Vptr(fb, integers_zero) &&
    #|  rs(Asm_IR(Asm_X1)) == mach_parent_ra(s))
  ), seq([gen, invert, witnesses(false)]))
  // Recover both halves of a successful translation. In particular a
  // branch still needs a translation for its fall-through continuation.
  lemma("asmgen_code_at_cons", asmgen_reloc + (
    #|∀ ge : Mach_genv, ∀ pc : Val, ∀ fb : Positive, ∀ f : Mach_function, ∀ i : Mach_instruction,
    #|∀ c : Mach_code, ∀ ep : Bool, ∀ tf : Asm_function, ∀ tc : Asm_code,
    #|asmgen_transl_code_at_pc(reloc, ge, pc, fb, f, CONS(i, c), ep, tf, tc) →
    #| (∃ k : Asm_code, asmgen_transl_code(reloc, f, c, asmgen_it1_is_parent(ep, i)) == OK(k) &&
    #|  asmgen_transl_instr(reloc, f, i, ep, k) == OK(tc))
  ), seq([
    gen, rw([thm("asmgen_transl_code_at_pc_cases"), thm("asmgen_transl_code")]),
    @tactics.disch_then(@tactics.choose_then(info =>
      @tactics.accept_tac(cminorgen_apply("bind_inversion", [@bool.conjuncts_rule(info).unsafe_nth(3)])))),
  ]))
}
