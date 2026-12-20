// CompCert v3.18, riscV/Asmgenproof.v, match_states.
// See asmgen.mbt for the license. At a call the PC names the callee and
// X1 holds the return address. At a return the PC itself holds that
// address. Only a running state needs the X30 cache invariant.

///|
fn define_asmgen_match_states() -> Unit raise {
  let env = asmgen_reloc + "∀ ge : Mach_genv, ∀ s : List[Mach_stackframe], "
  let regs = "∀ ms : Mach_regset, ∀ m : Mem, ∀ t0 : Mem, ∀ rs : Asm_regset, "
  let link = (
    #|asmgen_match_stack(reloc, ge, s) && mem_extends(m, t0) &&
    #|asmgen_agree(ms, mach_parent_sp(s), rs) &&
  )
  relation("asmgen_match_states", "((Positive) -> Bool, Mach_genv, Mach_state, Asm_state) -> Bool", [
    env + "∀ fb : Positive, ∀ sp : Val, ∀ c : Mach_code, ∀ ep : Bool, " + regs + (
      #|∀ f : Mach_function, ∀ tf : Asm_function, ∀ tc : Asm_code,
      #|asmgen_match_stack(reloc, ge, s) && genv_find_funct_ptr(ge, fb) == SOME(Internal(f)) &&
      #|mem_extends(m, t0) && asmgen_transl_code_at_pc(reloc, ge, rs(Asm_PC), fb, f, c, ep, tf, tc) &&
      #|asmgen_agree(ms, sp, rs) && (ep → rs(Asm_IR(Asm_X30)) == mach_parent_sp(s)) →
      #|asmgen_match_states(reloc, ge, Mach_State(s, fb, sp, c, ms, m), Asm_State(rs, t0))
    ),
    env + "∀ fb : Positive, " + regs + link + (
      #|rs(Asm_PC) == Vptr(fb, integers_zero) && rs(Asm_IR(Asm_X1)) == mach_parent_ra(s) →
      #|asmgen_match_states(reloc, ge, Mach_Callstate(s, fb, ms, m), Asm_State(rs, t0))
    ),
    env + regs + link + (
      #|rs(Asm_PC) == mach_parent_ra(s) →
      #|asmgen_match_states(reloc, ge, Mach_Returnstate(s, ms, m), Asm_State(rs, t0))
    ),
  ])
  let rules = @bool.conjuncts_rule(thm("asmgen_match_states_rules")).to_array()
  let curry = @simp.rewrite_rule(@list.List([@equal.gsym(@theorems.thm("IMP_IMP"))]))
  for i, name in ["running", "call", "return"] {
    record("asmgen_match_" + name, curry(rules[i]), "lemma")
  }
}
