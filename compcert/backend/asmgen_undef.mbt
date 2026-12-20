// CompCert v3.18, backend/Mach.v and backend/Asmgenproof0.v.
// See asmgen_regs_proof.mbt for the license.

///|
fn prove_asmgen_undef() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let regs = "∀ rl : List[Mreg], ∀ ms : Mach_regset, "
  let read = "mach_undef_regs(rl, ms, r)"
  let lookup = @tactics.prove(tm(regs + (
    $|∀ r : Mreg, \{read} == (if MEM(r, rl) { Vundef } else { ms(r) })
  )), seq([
    @lists.list_induct_tac, gens, rw([thm("mach_undef_regs"), @lists.thm("MEM")]),
    @class.asm_cases_tac(tm("(h : Mreg) == (r : Mreg)")), kildall_asm_rw([thm("emap_set")]),
    @tactics.repeat_tac(@class.cond_cases_tac), op_meson([]),
  ]))
  let reg = "∀ r : Mreg, " + regs
  lemma("mach_undef_regs_same", reg + "MEM(r, rl) → \{read} == Vundef",
    seq([gens, @tactics.disch_tac, kildall_asm_rw([lookup])]))
  lemma("mach_undef_regs_other", reg + "!MEM(r, rl) → \{read} == ms(r)",
    seq([gens, @tactics.disch_tac, kildall_asm_rw([lookup])]))
  let sp = "Asm_IR(Asm_X2)"
  let neq = @equal.gsym(thm("asmgen_preg_of_not_SP"))
  let injective = @tactics.prove(tm((
    #|∀ r : Mreg, ∀ r' : Mreg, (asm_preg_of(r) == asm_preg_of(r')) == (r == r')
  )), op_meson([thm("asmgen_preg_of_injective")]))
  let notin = thm("asmgen_preg_notin_charact")
  let avoid = @tactics.prove(tm((
    #|∀ r : Mreg, ∀ rl : List[Mreg], asmgen_preg_notin(asm_preg_of(r), rl) == !MEM(r, rl)
  )), seq([rw([notin, injective]), op_meson([])]))
  let saved = @tactics.prove(tm("∀ rl : List[Mreg], asmgen_preg_notin(\{sp}, rl)"), rw([notin, neq]))
  let agree = thm("asmgen_agree")
  let undef = @bool.conjunct2(thm("val_lessdef_rules"))
  let mr = tm("(mr : Mreg)")
  let mapped = tm("asm_preg_of((mr : Mreg))")
  let list = "∀ rl : List[Mreg], "
  let rs = "∀ rs : Asm_regset, ∀ rs' : Asm_regset, "
  let head = "∀ ms : Mach_regset, ∀ sp : Val, " + list + rs
  let tail = "asmgen_preg_notin(r', rl) → rs'(r') == rs(r')) → "
  let keep = "(∀ r' : Asm_preg, asm_data_preg(r') → "
  let simplify = @simp.rewrite_rule(@list.List([
    thm("asmgen_preg_of_data"), thm("asmgen_data_sp"), neq, saved, injective, avoid,
  ]))
  // In both variants discarded Mach values are Vundef. Registers not
  // listed in rl keep their existing less-defined relation.
  for (suffix, before) in [("", "ms"), ("2", "mach_undef_regs(rl, ms)")] {
    lemma("asmgen_agree_undef_regs" + suffix, head +
      "asmgen_agree(\{before}, sp, rs) → " + keep + tail +
      "asmgen_agree(mach_undef_regs(rl, ms), sp, rs')", seq([
        gens, rw([agree]), cminorgen_intros(2, h => {
          let old = @bool.conjuncts_rule(h[0]).to_array()
          let stack = simplify(@bool.spec(tm(sp), h[1]))
          let same = simplify(@bool.spec(mapped, h[1]))
          seq([
            rw([stack, old[0], old[1]]), @tactics.x_gen_tac(mr),
            @class.asm_cases_tac(tm("MEM((mr : Mreg), (rl : List[Mreg]))")),
            @tactics.mp_tac(@bool.spec(mr, old[2])), @tactics.mp_tac(same),
            kildall_asm_rw([lookup, undef]), op_meson([]),
          ])
        }),
      ]))
  }
  lemma("asmgen_agree_set_undef_mreg", asmgen_reg_args + "∀ r : Mreg, ∀ v : Val, " + list +
    "∀ rs' : Asm_regset, " + asmgen_agreement + "val_lessdef(v, rs'(asm_preg_of(r))) → " +
    keep + "!(r' == asm_preg_of(r)) → " + tail +
    "asmgen_agree(emap_set(r, v, mach_undef_regs(rl, ms)), sp, rs')", seq([
      gens, rw([agree]), cminorgen_intros(3, h => {
        let old = @bool.conjuncts_rule(h[0]).to_array()
        let stack = simplify(@bool.spec(tm(sp), h[2]))
        let same = simplify(@bool.spec(mapped, h[2]))
        seq([
          rw([stack, old[0], old[1]]), @tactics.x_gen_tac(mr), rw([thm("emap_set"), lookup]),
          @tactics.repeat_tac(@class.cond_cases_tac), op_meson([same, h[1], @bool.spec(mr, old[2]), undef]),
        ])
      }),
    ]))
  let caller = @tactics.prove(tm((
    #|∀ r : Mreg, MEM(asm_preg_of(r), MAP(asm_preg_of, FILTER(is_callee_save, all_mregs))) == is_callee_save(r)
  )), seq([
    rw([@lists.thm("MEM_MAP"), @lists.thm("MEM_FILTER"), thm("all_mregs_complete"), injective]),
    op_meson([]),
  ]))
  lemma("asmgen_agree_undef_caller_save_regs", asmgen_reg_args + asmgen_agreement + (
    #|asmgen_agree(mach_undef_caller_save_regs(ms), sp, asm_undef_caller_save_regs(rs))
  ), seq([
    rw([agree, thm("mach_undef_caller_save_regs"), thm("asm_undef_caller_save_regs"),
      thm("asmgen_preg_of_not_SP"), caller]),
    @tactics.repeat_tac(@tactics.strip_tac), @tactics.repeat_tac(@class.cond_cases_tac), op_meson([undef]),
  ]))
  lemma("asmgen_agree_change_sp", asmgen_reg_args + "∀ sp' : Val, " + asmgen_agreement + (
    $|!(sp' == Vundef) → asmgen_agree(ms, sp', emap_set(\{sp}, sp', rs))
  ), seq([rw([agree, thm("emap_set"), thm("asmgen_preg_of_not_SP")]), op_meson([])]))
}
