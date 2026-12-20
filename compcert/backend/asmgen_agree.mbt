// CompCert v3.18, backend/Asmgenproof0.v, register agreement.
// See asmgen_regs_proof.mbt for the license.

///|
let asmgen_reg_args : String = "∀ ms : Mach_regset, ∀ sp : Val, ∀ rs : Asm_regset, "

///|
let asmgen_agreement : String = "asmgen_agree(ms, sp, rs) → "

///|
fn prove_asmgen_agree() -> Unit raise {
  let tm = @common.tm
  let gen = @tactics.gen_tac
  let gens = @tactics.repeat_tac(gen)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let args = asmgen_reg_args
  let pre = asmgen_agreement
  let sp = "Asm_IR(Asm_X2)"
  let stack = "rs(\{sp}) == sp"
  let defined = "!(sp == Vundef)"
  let values = "(∀ r : Mreg, val_lessdef(ms(r), rs(asm_preg_of(r))))"
  let res = "asmgen_agree(ms, sp, rs)"
  def("asmgen_agree", args + "\{res} == (\{stack} && \{defined} && \{values})")
  let agree = thm("asmgen_agree")
  let fields = seq([rw([agree]), op_meson([])])
  lemma("asmgen_mkagree", args + "\{stack} → \{defined} → \{values} → \{res}", fields)
  for (name, field) in [("agree_sp", stack), ("agree_sp_def", defined), ("agree_mregs", values)] {
    lemma("asmgen_" + name, args + pre + field, fields)
  }
  lemma("asmgen_preg_val", args + "∀ r : Mreg, " + pre + "val_lessdef(ms(r), rs(asm_preg_of(r)))", fields)
  let preg = thm("asmgen_preg_val")
  lemma("asmgen_preg_vals", args + pre + (
    #|(∀ l : List[Mreg], val_lessdef_list(MAP(ms, l), MAP(rs, MAP(asm_preg_of, l))))
  ), seq([
    gens, @tactics.disch_then(h => seq([
      @lists.list_induct_tac,
      kildall_asm_rw([@lists.thm("MAP"), @bool.conjunct1(thm("val_lessdef_list_rules")),
        thm("val_lessdef_list_cons"), @drule.match_mp(preg)(h)]),
    ])),
  ]))
  lemma("asmgen_sp_val", args + pre + "sp == rs(\{sp})", fields)
  for (name, ty, cls) in [("ireg", "Asm_ireg", "Asm_IR"), ("freg", "Asm_freg", "Asm_FR")] {
    lemma("asmgen_" + name + "_val", args + "∀ r : Mreg, ∀ r' : \{ty}, " + pre + (
      $|asmgen_\{name}_of(r) == OK(r') → val_lessdef(ms(r), rs(\{cls}(r')))
    ), seq([
      gens, cminorgen_intros(2, h => {
        let eq = cminorgen_apply("asmgen_" + name + "_of_eq", [h[1]])
        seq([rw([@equal.sym(eq)]), @tactics.match_accept_tac(@drule.match_mp(preg)(h[0]))])
      }),
    ]))
  }
  lemma("asmgen_data_sp", "asm_data_preg(\{sp})", rw([thm("asm_data_preg"), @ind_types.distinctness("asm_ireg"),
    @equal.gsym(@ind_types.distinctness("asm_ireg"))]))
  let data = thm("asmgen_preg_of_data")
  let stack_data = thm("asmgen_data_sp")
  let outside = thm("asmgen_preg_of_not_SP")
  let neq = @equal.gsym(outside)
  let same = @tactics.prove(tm((
    #|∀ r1 : Mreg, ∀ r2 : Mreg, (asm_preg_of(r1) == asm_preg_of(r2)) == (r1 == r2)
  )), op_meson([thm("asmgen_preg_of_injective")]))
  let exten = args + "∀ rs' : Asm_regset, " + pre
  lemma("asmgen_agree_exten_1", exten + (
    #|(∀ mr : Mreg, rs'(asm_preg_of(mr)) == rs(asm_preg_of(mr))) →
    $|rs'(\{sp}) == rs(\{sp}) → asmgen_agree(ms, sp, rs')
  ), fields)
  lemma("asmgen_agree_exten", exten + (
    #|(∀ r : Asm_preg, asm_data_preg(r) → rs'(r) == rs(r)) → asmgen_agree(ms, sp, rs')
  ), seq([
    gens, @tactics.disch_then(h => seq([
      @tactics.disch_tac, @tactics.match_mp_tac(@simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))(
        cminorgen_apply("asmgen_agree_exten_1", [h]))), op_meson([data, stack_data]),
    ])),
  ]))
  let reg = "∀ r : Mreg, ∀ v : Val, "
  let dst = "val_lessdef(v, rs'(asm_preg_of(r))) → "
  let ext = "(∀ r' : Asm_preg, asm_data_preg(r') → !(r' == asm_preg_of(r)) → rs'(r') == rs(r'))"
  let set = thm("emap_set")
  lemma("asmgen_agree_set_mreg", args + reg + "∀ rs' : Asm_regset, " + pre + dst + ext + (
    #| → asmgen_agree(emap_set(r, v, ms), sp, rs')
  ), seq([
    gens, rw([agree]), cminorgen_intros(3, h => {
      let current = @bool.conjuncts_rule(h[0]).to_array()
      let keep = @simp.rewrite_rule(@list.List([data, stack_data, neq, same]))
      let ptr = keep(@bool.spec(tm(sp), h[2]))
      let others = keep(@bool.spec(tm("asm_preg_of((mr : Mreg))"), h[2]))
      seq([
        rw([ptr, current[0], current[1], set]), @tactics.x_gen_tac(tm("(mr : Mreg)")),
        @class.cond_cases_tac, op_meson([h[1], current[2], others]),
      ])
    }),
  ]))
  lemma("asmgen_agree_set_mreg_parallel", args + reg + "∀ v' : Val, " + pre + (
    #|val_lessdef(v, v') → asmgen_agree(emap_set(r, v, ms), sp, emap_set(asm_preg_of(r), v', rs))
  ), seq([
    rw([agree, set, neq, same]), strip, @tactics.repeat_tac(@class.cond_cases_tac), op_meson([]),
  ]))
  let other = args + "∀ r : Asm_preg, ∀ v : Val, " + pre
  let assign = "asmgen_agree(ms, sp, emap_set(r, v, rs))"
  lemma("asmgen_agree_set_other", other + "!asm_data_preg(r) → " + assign, seq([
    gens, @tactics.disch_then(h => seq([
      @tactics.disch_tac, @tactics.match_mp_tac(cminorgen_apply("asmgen_agree_exten", [h])),
      op_meson([thm("emap_gso")]),
    ])),
  ]))
  lemma("asmgen_agree_set_other_1", other + "!(r == \{sp}) → (∀ mr : Mreg, !(r == asm_preg_of(mr))) → " + assign,
    seq([rw([agree, set]), strip, @tactics.repeat_tac(@class.cond_cases_tac), op_meson([])]))
  lemma("asmgen_agree_nextinstr", args + pre + "asmgen_agree(ms, sp, asm_nextinstr(rs))", seq([
    gens, @tactics.disch_then(h => seq([
      rw([thm("asm_nextinstr")]), @tactics.match_mp_tac(cminorgen_apply("asmgen_agree_set_other", [h])),
      rw([thm("asm_data_preg")]),
    ])),
  ]))
  lemma("asmgen_agree_set_pair", (
    #|∀ sp : Val, ∀ p : Rpair[Mreg], ∀ v : Val, ∀ v' : Val, ∀ ms : Mach_regset, ∀ rs : Asm_regset,
    #|asmgen_agree(ms, sp, rs) → val_lessdef(v, v') →
    #|  asmgen_agree(mach_set_pair(p, v, ms), sp, asm_set_pair(map_rpair(asm_preg_of, p), v', rs))
  ), seq([
    gen, gen, cases_on("p", "Rpair[Mreg]", "rpair"),
    rw([thm("mach_set_pair"), thm("asm_set_pair"), thm("map_rpair")]),
    op_meson([thm("asmgen_agree_set_mreg_parallel"), thm("hiword_lessdef"), thm("loword_lessdef")]),
  ]))
  lemma("asmgen_agree_undef_nondata_regs", (
    #|∀ ms : Mach_regset, ∀ sp : Val, ∀ rl : List[Asm_preg], ∀ rs : Asm_regset,
    #|asmgen_agree(ms, sp, rs) → (∀ r : Asm_preg, MEM(r, rl) → !asm_data_preg(r)) →
    #|  asmgen_agree(ms, sp, asm_undef_regs(rl, rs))
  ), seq([
    gen, gen, @lists.list_induct_tac, rw([thm("asm_undef_regs"), @lists.thm("MEM")]),
    op_meson([thm("asmgen_agree_set_other")]),
  ]))
}
