// Closed cases for Selection.v, conversion of conditions.
// See selection.mbt for the license.

///|
test "Selection converts comparisons, lets and nested conditions" {
  @compcert_backend.load()
  let rules = ["selection_condition_of_expr", "selection_condexpr_of_expr"].map(@compcert_backend.thm)
  let check = (goal : String) => {
    let proof = @tactics.prove(@common.tm(goal), @simp.rewrite_tac(@list.List(rules)))
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
  let single = (a : String) => "CminorSel_Econs(\{a}, CminorSel_Enil)"
  let x = "CminorSel_Evar(XH)"
  let c = "Ccompimm(Clt, word(7))"
  let args = single("CminorSel_Eletvar(0)")
  let cmp = "CminorSel_Eop(Ocmp(\{c}), \{args})"
  let yes = "CminorSel_CEcond(\{c}, \{args})"
  let nz = "Ccompuimm(Cne, integers_zero)"
  let no = "CminorSel_CEcond(\{nz}, \{single(x)})"
  let guard_expr = "CminorSel_CEcond(\{c}, \{single(x)})"
  let nested = "CminorSel_Elet(\{x}, CminorSel_Econdition(\{guard_expr}, \{cmp}, \{x}))"
  let op = "CminorSel_Eop(Ointconst(word(0)), CminorSel_Enil)"
  check("selection_condition_of_expr(\{cmp}) == (\{c}, \{args})")
  check("selection_condition_of_expr(\{nested}) == (\{nz}, \{single(nested)})")
  check("selection_condexpr_of_expr(\{op}) == CminorSel_CEcond(\{nz}, \{single(op)})")
  check("selection_condexpr_of_expr(\{nested}) == CminorSel_CElet(\{x}, CminorSel_CEcondition(\{guard_expr}, \{yes}, \{no}))")
}
