// CompCert v3.18, backend/Mach.v and backend/Asmgenproof0.v.
// See asmgen.mbt for the license. A successful label search returns
// the suffix immediately after the first occurrence of that label.

///|
fn prove_asmgen_positions() -> Unit raise {
  let gen = @tactics.gen_tac
  let gens = @tactics.repeat_tac(gen)
  let tm = @common.tm
  let opt = tailcall_constructor_rules(["option"])
  let label = "∀ lbl : Positive, "
  let premise = label + (
    #|∀ c : Mach_code, ∀ c' : Mach_code, mach_find_label(lbl, c) == SOME(c') →
  )
  lemma("mach_is_label_correct", label + (
    #|∀ i : Mach_instruction,
    #|(if mach_is_label(lbl, i) { i == Mach_Mlabel(lbl) } else { !(i == Mach_Mlabel(lbl)) })
  ), seq([
    gens, cases_on("i", "Mach_instruction", "mach_instruction"),
    rw([thm("mach_is_label"), @equal.gsym(@ind_types.distinctness("mach_instruction"))] +
      tailcall_constructor_rules(["mach_instruction"])),
    @class.cond_cases_tac, op_meson([]),
  ]))
  let tails = @bool.conjuncts_rule(thm("is_tail_rules")).to_array()
  lemma("mach_find_label_tail", premise + "is_tail(c', c)", seq([
    gen, @lists.list_induct_tac, rw([thm("mach_find_label")] + opt),
    gens, @class.cond_cases_tac, rw(opt), op_meson(tails),
  ]))
  lemma("mach_find_label_incl", premise + "incl(c', c)",
    op_meson([thm("mach_find_label_tail"), thm("is_tail_incl")]))
  let (start, next) = @bool.conj_pair(thm("asmgen_code_tail_rules"))
  let advance = tm("(pos : Int) + int_of_num(1)")
  let len = thm("asmgen_code_length_cons")
  let position = thm("asm_label_pos")
  let first = seq([
    rw(opt), @tactics.disch_then(eq => seq([
      @tactics.exists_tac(advance),
      rw([@equal.sym(eq), len, @int.int_arith(tm(
        "∀ x : Int, x + int_of_num(1) - x == int_of_num(0) + int_of_num(1)"))]),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([@tactics.match_mp_tac(next), rw([start])]),
        seq([@tactics.mp_tac(@bool.spec(tm("(t : Asm_code)"), thm("asmgen_code_length_pos"))), @int.int_arith_tac]),
      ])),
    ])),
  ])
  let later = (ih : @kernel.Thm) => @tactics.disch_then(found =>
    @tactics.choose_then(result => {
      let h = @bool.conjuncts_rule(result).to_array()
      let step = @bool.spec(tm("(h : Asm_instruction)"), @drule.match_mp(next)(h[1]))
      let pos = @kernel.rand(@equal.rhs(@kernel.concl(h[0])))
      let cancel = @int.int_arith(tm((
        #|∀ y : Int, ∀ x : Int, y - (x + int_of_num(1)) + int_of_num(1) == y - x
      )))
      seq([
        @tactics.exists_tac(pos), rw([h[0], @simp.rewrite_rule(@list.List([cancel]))(step), len]),
        @tactics.mp_tac(@bool.conj(h[2], h[3])), @int.int_arith_tac,
      ])
    })(@drule.match_mp(@bool.spec(advance, ih))(found)))
  lemma("asmgen_label_pos_code_tail", label + (
    #|∀ c : Asm_code, ∀ pos : Int, ∀ c' : Asm_code,
    #|asmgen_find_label(lbl, c) == SOME(c') →
    #| (∃ pos' : Int, asm_label_pos(lbl, pos, c) == SOME(pos') &&
    #|   asmgen_code_tail(pos' - pos, c, c') && pos < pos' && pos' <= pos + list_length_z(c))
  ), seq([
    gen, @lists.list_induct_tac, rw([thm("asmgen_find_label"), position] + opt), gens,
    @tactics.pop_assum(ih => @tactics.thenl(@class.cond_cases_tac, @list.List([first, later(ih)]))),
  ]))
}
