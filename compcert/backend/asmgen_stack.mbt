// CompCert v3.18, backend/Asmgenproof0.v, section MATCH_STACK.
// See asmgen.mbt for the license. Each saved return address identifies
// the translated continuation of its caller. This excludes Vundef even
// though an arbitrary Val can occur in a Mach stack frame.

///|
fn prove_asmgen_stack() -> Unit raise {
  let env = asmgen_reloc + "∀ ge : Mach_genv, "
  let frames = "∀ s : List[Mach_stackframe], "
  let stack = "asmgen_match_stack(reloc, ge, s)"
  relation("asmgen_match_stack", "((Positive) -> Bool, Mach_genv, List[Mach_stackframe]) -> Bool", [
    env + "asmgen_match_stack(reloc, ge, NIL)",
    env + (
      #|∀ fb : Positive, ∀ sp : Val, ∀ ra : Val, ∀ c : Mach_code, ∀ s : List[Mach_stackframe],
      #|∀ f : Mach_function, ∀ tf : Asm_function, ∀ tc : Asm_code,
      #|genv_find_funct_ptr(ge, fb) == SOME(Internal(f)) &&
      #|asmgen_transl_code_at_pc(reloc, ge, ra, fb, f, c, F, tf, tc) &&
      #|!(sp == Vundef) && asmgen_match_stack(reloc, ge, s) →
      #|asmgen_match_stack(reloc, ge, CONS(Mach_Stackframe(fb, sp, ra, c), s))
    ),
  ])
  let diff = @ind_types.distinctness("val")
  let induction = @tactics.match_mp_tac(thm("asmgen_match_stack_induct"))
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  for field in ["sp", "ra"] {
    let name = "asmgen_parent_\{field}_def"
    let parent = "mach_parent_\{field}"
    lemma(name, env + frames + stack + " → !(\{parent}(s) == Vundef)", seq([
      induction, rw([thm(parent), thm("vnullptr"), thm("archi_ptr64"), diff, @equal.gsym(diff),
        thm("asmgen_transl_code_at_pc_cases")]),
      gens, @tactics.disch_then(h => @tactics.strip_assume_tac(h)), subst_vars(),
      kildall_asm_rw([diff, @equal.gsym(diff)]),
    ]))
    lemma("asmgen_lessdef_parent_" + field, env + frames + "∀ v : Val, " + stack +
      " → val_lessdef(\{parent}(s), v) → v == \{parent}(s)", seq([
        gens, @tactics.disch_then(h => rw([thm("val_lessdef_cases"), cminorgen_apply(name, [h])])),
      ]))
  }
}
