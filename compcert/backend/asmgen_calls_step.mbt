// CompCert v3.18, riscV/Asmgenproof.v, calls and returns.
// See asmgen.mbt for the license.

///|
/// Fetch the first instruction from a translated suffix, evaluate its
/// instruction equation, and discharge the internal Asm step rule.
fn asmgen_internal_step(
  pc : @kernel.Thm,
  lookup : @kernel.Thm,
  tail : @kernel.Thm,
  memory : @kernel.Term,
  extra? : Array[@kernel.Thm] = [],
) -> @kernel.Thm raise {
  let read = cminorgen_apply("asmgen_find_instr_tail", [tail])
  let ge = @basics.strip_comb(@equal.lhs(@kernel.concl(lookup))).1.unsafe_nth(0)
  let tf = @kernel.rand(@kernel.rand(@equal.rhs(@kernel.concl(lookup))))
  let rs = @kernel.rator(@equal.lhs(@kernel.concl(pc)))
  let i = @kernel.rand(@equal.rhs(@kernel.concl(read)))
  let exec = @bool.specl(@list.List([ge, tf, i, rs, memory]), thm("asm_exec_instr"))
  let reduce = @simp.rewrite_rule(@list.List(asmgen_exec_instr_rules()[1:].to_owned() + extra))
  @drule.match_mp(@bool.conjunct1(thm("asm_step_rules")))(unusedglob_conjoin([pc, lookup, read, reduce(exec)]))
}
