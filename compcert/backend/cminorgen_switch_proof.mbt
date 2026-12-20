// Cminorgenproof.v, switch_table_select. See cminorgen.mbt for the
// license. The table offset counts inserted blocks before the selected
// suffix. A missing case leaves the caller's default unchanged.

///|
fn define_cminorgen_switch_targets() -> Unit raise {
  let sl = "Csharpminor_lbl_stmt"
  let tm = @common.tm
  let p = tm("(p : (\{sl}) -> Bool)")
  let induction = @bool.specl(@list.List([tm("(s : Csharpminor_stmt) => T"), p]),
    thm("csharpminor_stmt_induct"))
  let induction = @bool.gen(p, @simp.rewrite_rule(@list.List([]))(induction))
  lemma("cminorgen_labels_induct",
    (
      $|∀ p : (\{sl}) -> Bool, p(Csharpminor_LSnil) &&
      $|  (∀ c : Option[Int], ∀ s : Csharpminor_stmt, ∀ ls : \{sl}, p(ls) → p(Csharpminor_LScons(c, s, ls))) →
      $|  (∀ ls : \{sl}, p(ls))
    ),
    @tactics.accept_tac(induction))
  relation("cminorgen_lbl_stmt_tail", "(\{sl}, Num, \{sl}) -> Bool", [
    "∀ ls : \{sl}, cminorgen_lbl_stmt_tail(ls, 0, ls)",
    (
      $|∀ c : Option[Int], ∀ s : Csharpminor_stmt, ∀ ls : \{sl}, ∀ n : Num, ∀ rest : \{sl},
      $|cminorgen_lbl_stmt_tail(ls, n, rest) →
      $|  cminorgen_lbl_stmt_tail(Csharpminor_LScons(c, s, ls), SUC(n), rest)
    ),
  ])
  def("cminorgen_table_target",
    (
      $|∀ ls : \{sl}, ∀ base : Num, ∀ dst : Num, ∀ rest : \{sl},
      $|cminorgen_table_target(ls, base, dst, rest) ==
      $|  (∃ n : Num, cminorgen_lbl_stmt_tail(ls, n, rest) && dst == n + base)
    ))
  def("cminorgen_case_target",
    (
      $|(cminorgen_case_target : (\{sl}, Num, Num, Num, Option[\{sl}]) -> Bool)
      $|  (ls, base, dfl, dst, NONE) == (dst == dfl) &&
      $|cminorgen_case_target(ls, base, dfl, dst, SOME(rest)) == cminorgen_table_target(ls, base, dst, rest)
    ))
}

///|
fn prove_cminorgen_switch_targets() -> Unit raise {
  let sl = "Csharpminor_lbl_stmt"
  let rules = thm("cminorgen_lbl_stmt_tail_rules")
  let target = thm("cminorgen_table_target")
  let cases = thm("cminorgen_case_target")
  let add = @arith.thm("ADD_CLAUSES")
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let arg = "∀ c : Option[Int], ∀ s : Csharpminor_stmt, ∀ ls : \{sl}, ∀ base : Num, ∀ dst : Num, "
  lemma("cminorgen_table_here",
    "∀ ls : \{sl}, ∀ base : Num, cminorgen_table_target(ls, base, base, ls)",
    seq([rw([target]), gens, @tactics.exists_tac(@common.tm("0")), rw([rules, add])]))
  lemma("cminorgen_table_next",
    arg + (
      $|∀ rest : \{sl}, cminorgen_table_target(ls, SUC(base), dst, rest) →
      $|  cminorgen_table_target(Csharpminor_LScons(c, s, ls), base, dst, rest)
    ),
    seq([
      rw([target]), gens, @tactics.disch_then(@tactics.choose_then(h => {
        let (tail, eq) = @bool.conj_pair(h)
        let n = @kernel.rand(@kernel.rator(@kernel.concl(tail)))
        seq([
          @tactics.exists_tac(@kernel.mk_comb(@common.tm("SUC"), n)),
          rw([eq, add]), @tactics.match_mp_tac(@bool.conjunct2(rules)), @tactics.accept_tac(tail),
        ])
      })),
    ]))
  lemma("cminorgen_case_next",
    arg + (
      $|∀ dfl : Num, ∀ found : Option[\{sl}], cminorgen_case_target(ls, SUC(base), dfl, dst, found) →
      $|  cminorgen_case_target(Csharpminor_LScons(c, s, ls), base, dfl, dst, found)
    ),
    seq([
      rw([@ind_types.thm("FORALL_OPTION_THM"), cases]),
      @tactics.repeat_tac(@tactics.strip_tac),
      @meson.asm_meson_tac(@list.List([thm("cminorgen_table_next")])),
    ]))
  lemma("cminorgen_switch_target_cons",
    (
      #|∀ i : Int, ∀ d : Num, ∀ j : Int, ∀ k : Num, ∀ table : Switch_table,
      #|switch_target(i, d, CONS((j, k), table)) == (if j == i { k } else { switch_target(i, d, table) })
    ),
    seq([
      rw([thm("switch_target"), @pair.thm("FST"), @pair.thm("SND")]),
      gens, @class.cond_cases_tac, subst_vars(), rw([]),
      @class.cond_cases_tac, @meson.asm_meson_tac(@list.List([])),
    ]))
}

///|
fn prove_cminorgen_switch_table() -> Unit raise {
  let sl = "Csharpminor_lbl_stmt"
  let induction = @tactics.match_mp_tac(thm("cminorgen_labels_induct"))
  let table = "cminorgen_switch_table(ls, base)"
  let match_conv = @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv))
  let unfold = [@ind_types.thm("FORALL_OPTION_THM"), thm("cminorgen_switch_table")]
  let here = thm("cminorgen_table_here")
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  lemma("cminorgen_switch_table_default",
    (
      $|∀ ls : \{sl}, ∀ base : Num,
      $|cminorgen_table_target(ls, base, SND(\{table}), csharpminor_select_switch_default(ls))
    ),
    seq([
      induction, rw(unfold + [thm("csharpminor_select_switch_default")]), match_conv,
      rw([@pair.thm("SND"), here]), strip,
      @tactics.match_mp_tac(thm("cminorgen_table_next")), @simp.asm_rewrite_tac(@list.List([])),
    ]))
  let cases = thm("cminorgen_case_target")
  lemma("cminorgen_switch_table_case",
    (
      $|∀ ls : \{sl}, ∀ i : Int, ∀ base : Num, ∀ dfl : Num,
      $|cminorgen_case_target(ls, base, dfl, switch_target(i, dfl, FST(\{table})),
      $|  csharpminor_select_switch_case(i, ls))
    ),
    seq([
      induction, rw(unfold + [thm("csharpminor_select_switch_case")]), match_conv,
      rw([@pair.thm("FST"), thm("cminorgen_switch_target_cons"),
          @bool.conjunct1(thm("switch_target")), cases]), strip,
      @tactics.try_tac(@class.cond_cases_tac),
      @simp.asm_rewrite_tac(@list.List([cases, here])),
      @tactics.match_mp_tac(thm("cminorgen_case_next")), @simp.asm_rewrite_tac(@list.List([])),
    ]))
  lemma("cminorgen_switch_table_dispatch",
    (
      $|∀ ls : \{sl}, ∀ dfl : Num, ∀ dst : Num, ∀ found : Option[\{sl}],
      $|cminorgen_table_target(ls, 0, dfl, csharpminor_select_switch_default(ls)) →
      $|cminorgen_case_target(ls, 0, dfl, dst, found) →
      $|  cminorgen_lbl_stmt_tail(ls, dst, match found {
      $|    SOME(rest) => rest; NONE => csharpminor_select_switch_default(ls)
      $|  })
    ),
    seq([
      rw([@ind_types.thm("FORALL_OPTION_THM"), cases, thm("cminorgen_table_target"),
          @arith.thm("ADD_CLAUSES")]),
      match_conv, strip, subst_vars(), @simp.asm_rewrite_tac(@list.List([])),
    ]))
  lemma("cminorgen_switch_table_select",
    (
      #|∀ i : Int, ∀ ls : Csharpminor_lbl_stmt,
      #|cminorgen_lbl_stmt_tail(ls,
      #|  switch_target(i, SND(cminorgen_switch_table(ls, 0)), FST(cminorgen_switch_table(ls, 0))),
      #|  csharpminor_select_switch(i, ls))
    ),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac), rw([thm("csharpminor_select_switch")]),
      g => {
        let ls = @common.tm("(ls : Csharpminor_lbl_stmt)")
        let i = @common.tm("(i : Int)")
        let zero = @common.tm("0")
        let dfl = @common.tm("SND(cminorgen_switch_table((ls : Csharpminor_lbl_stmt), 0))")
        let fallback = @bool.specl(@list.List([ls, zero]), thm("cminorgen_switch_table_default"))
        let selected = @bool.specl(@list.List([ls, i, zero, dfl]), thm("cminorgen_switch_table_case"))
        let dispatch = @drule.match_mp(thm("cminorgen_switch_table_dispatch"))(fallback)
        @tactics.accept_tac(@drule.match_mp(dispatch)(selected))(g)
      },
    ]))
}
