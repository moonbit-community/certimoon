// CompCert v3.18, backend/Asmgenproof0.v. See asmgen_regs_proof.mbt.
// Check the RV64 register map and caller-save invalidation.

///|
test "Asmgen checks register classes and preserves agreement across calls" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let distinct = @ind_types.distinctness
  let ireg_error = @lib.coq_string("Asmgen.ireg_of")
  let freg_error = @lib.coq_string("Asmgen.freg_of")
  let classes = @tactics.prove(tm((
    #|asmgen_ireg_of(R30) == OK(Asm_X30) &&
    #|asmgen_freg_of(F31) == OK(Asm_F31) &&
    $|asmgen_ireg_of(F31) == Error(msg(\{ireg_error})) &&
    $|asmgen_freg_of(R30) == Error(msg(\{freg_error})) &&
    #|asmgen_mreg_of(Asm_IR(Asm_X31)) == NONE &&
    #|asmgen_preg_notin(Asm_IR(Asm_X2), [R30, F31]) &&
    #|!asmgen_preg_notin(Asm_FR(Asm_F31), [R30, F31])
  )), @simp.rewrite_tac(@list.List([
    th("asmgen_ireg_of"), th("asmgen_freg_of"), th("asm_preg_of"),
    th("asmgen_mreg_of"), th("asmgen_preg_notin"),
    @ind_types.injectivity("asm_preg"), distinct("asm_preg"), @equal.gsym(distinct("asm_preg")),
    distinct("asm_ireg"), @equal.gsym(distinct("asm_ireg")),
  ])))
  // Initialize just the stack pointer, write R10 and X10 in parallel,
  // advance the PC, then invalidate the caller-save registers.
  let ms = "((r : Mreg) => Vundef)"
  let sp = "Vptr(XH, integers_zero)"
  let rs = "emap_set(Asm_IR(Asm_X2), \{sp}, (r : Asm_preg) => Vundef)"
  let v = "Vlong(integers_one)"
  let initial = @tactics.prove(tm("asmgen_agree(\{ms}, \{sp}, \{rs})"), @simp.rewrite_tac(@list.List([
    th("asmgen_agree"), th("emap_gss"), distinct("val"), @equal.gsym(distinct("val")), th("val_lessdef_iff"),
  ])))
  let update = @bool.ispecl(@list.List([tm(ms), tm(sp), tm(rs), tm("R10"), tm(v), tm(v)]),
    th("asmgen_agree_set_mreg_parallel"))
  let written = @bool.mp(@bool.mp(update, initial), @bool.spec(tm(v), @bool.conjunct1(th("val_lessdef_rules"))))
  let advanced = @drule.match_mp(th("asmgen_agree_nextinstr"))(written)
  let result = @drule.match_mp(th("asmgen_agree_undef_caller_save_regs"))(advanced)
  let expected = tm((
    $|asmgen_agree(mach_undef_caller_save_regs(emap_set(R10, \{v}, \{ms})), \{sp},
    $|  asm_undef_caller_save_regs(asm_nextinstr(emap_set(asm_preg_of(R10), \{v}, \{rs}))))
  ))
  assert_true(@basics.aconv(@kernel.concl(result), expected))
  for proof in [classes, result] {
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
}
