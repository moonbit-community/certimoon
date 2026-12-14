// CompCert v3.18, riscV/Asmgenproof.v, Mgoto, Mcond true, Mjumptable.
// See asmgen.mbt for the license.

///|
fn prove_asmgen_jumps() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let apply = cminorgen_apply
  let clear = tm((
    #|emap_set(Asm_IR(Asm_X31), Vundef, emap_set(Asm_IR(Asm_X6), Vundef, (rs : Asm_regset)))
  ))
  let nondata = (reg : String) => @tactics.prove(tm("!asm_data_preg(\{reg})"), rw([thm("asm_data_preg")]))
  let pc = nondata("Asm_PC")
  let scratch = nondata("Asm_IR(Asm_X31)")
  let base = "∀ ms : Mach_regset, ∀ sp : Val, ∀ rs : Asm_regset, "
  let agree_cond = @tactics.prove(tm(base + (
    #|∀ out : Asm_regset, ∀ cond : Condition, asmgen_agree(ms, sp, rs) →
    #|(∀ r : Asm_preg, !(r == Asm_PC) → !(r == Asm_IR(Asm_X31)) → out(r) == rs(r)) →
    #|asmgen_agree(mach_undef_regs(destroyed_by_cond(cond), ms), sp, out)
  )), seq([
    gens, cminorgen_intros(2, h => seq([
      @tactics.match_mp_tac(apply("asmgen_agree_undef_regs", [h[0]])),
      gens, @tactics.disch_then(data => rw([rtlgen_apply(h[1], [
        apply("asmgen_data_diff", [data, pc]), apply("asmgen_data_diff", [data, scratch]),
      ])])),
    ])),
  ]))
  let agree_table = @tactics.prove(tm(base + (
    #|asmgen_agree(ms, sp, rs) →
    #|asmgen_agree(mach_undef_regs(destroyed_by_jumptable, ms), sp,
    #|  emap_set(Asm_IR(Asm_X31), Vundef, emap_set(Asm_IR(Asm_X6), Vundef, rs)))
  )), seq([
    gens, @tactics.disch_then(ag => @tactics.match_mp_tac(apply("asmgen_agree_undef_regs", [ag]))),
    gens, @tactics.disch_then(data => rw([
      thm("destroyed_by_jumptable"), thm("asmgen_preg_notin"), thm("asm_preg_of"),
      thm("emap_set"), apply("asmgen_data_diff", [data, scratch]),
    ])), @tactics.disch_then(ne => rw([ne])),
  ]))
  let to_label = "asmgen_exec_straight_opt_steps_goto"
  let tr = @simp.rewrite_rule(@list.List([thm("asmgen_transl_instr"), @ind_types.injectivity("res")]))
  let samepc = @kernel.refl(tm("(rs : Asm_regset)(Asm_PC)"))
  // Goto and jump table have no setup instructions.
  let direct = (
    h : Array[@kernel.Thm], code : @kernel.Thm, agree : @kernel.Thm, same : @kernel.Thm,
    extra : Array[@kernel.Thm], index : Int, at : Int,
  ) => {
    let prefix = [tm("genv_globalenv((tp : Asm_program))"), tm("(tf : Asm_function)")]
    let c = @equal.lhs(@kernel.concl(code))
    let state = [tm("(rs : Asm_regset)"), tm("(t0 : Mem)")]
    let opt = @bool.specl(@list.List(prefix + [c] + state), thm("asmgen_exec_straight_opt_refl"))
    let instruction = @kernel.rand(@kernel.rator(c))
    let eval = @bool.specl(@list.List(prefix + [instruction] + state), thm("asm_exec_instr"))
    let exec = @simp.rewrite_rule(@list.List(asmgen_exec_instr_rules()[1:].to_owned() + extra))(eval)
    let start = @simp.rewrite_rule(@list.List([@equal.sym(code)]))(h[at])
    @tactics.accept_tac(apply(to_label, [
      h[0], h[1], h[3], h[index], h[index + 1], start, opt, agree, same, exec,
    ]))
  }
  prove_asmgen_case(10, seq([
    gens, cminorgen_intros(10, h => direct(h, tr(h[9]), h[2], samepc, [], 5, 7)),
  ]))
  prove_asmgen_case(11, seq([
    gens, cminorgen_intros(12, h => {
      let branch = apply("asmgen_transl_cbranch_correct_true", [tr(h[11]), h[5], h[2], h[3]])
      let true_case = @bool.specl(@list.List([
        tm("genv_globalenv((tp : Asm_program))"), tm("(tf : Asm_function)"),
      ]), branch)
      stacking_choose(["(out : Asm_regset)", "(jmp : Asm_instruction)"], true_case, fact => {
        let a = @bool.conjuncts_rule(fact).to_array()
        let keep = @bool.spec(tm("(cond : Condition)"), rtlgen_apply(agree_cond, [h[2], a[2]]))
        let same = @kernel.refl(tm("(out : Asm_regset)(Asm_PC)"))
        let run = apply(to_label, [h[0], h[1], h[3], h[6], h[7], h[9], a[0], keep, same, a[1]])
        seq([rw([h[8]]), @tactics.accept_tac(run)])
      })
    }),
  ]))
  let table_pc = @simp.rewrite_conv(@list.List([thm("emap_set"), @ind_types.distinctness("asm_preg")]))(
    @kernel.mk_comb(clear, tm("Asm_PC")))
  prove_asmgen_case(13, seq([
    gens, cminorgen_intros(13, h => cminorgen_binds(1, tr(h[12]), (regs, last) => {
      let kept = @drule.match_mp(agree_table)(h[2])
      let value = apply("asmgen_ireg_val", [h[2], regs[0]])
      let index = @simp.rewrite_rule(@list.List([h[5], thm("val_lessdef_iff"), @ind_types.distinctness("val")]))(value)
      seq([
        rw([h[9]]), direct(h, tr(last), kept, table_pc, [@equal.sym(index), h[6]], 7, 10),
      ])
    })),
  ]))
}
