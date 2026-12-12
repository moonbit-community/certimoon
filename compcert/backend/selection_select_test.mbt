// Closed cases for Selection.v. See selection.mbt for the license.

///|
test "Selection emits supported selects, swaps comparisons and preserves unsupported branches" {
  @compcert_backend.load()
  let rules = [
    "selection_sel_select", "selection_sel_select_expr", "selection_sel_expr",
    "selection_condexpr_of_expr", "selection_condition_of_expr",
    "selectop_select", "selectop_select_supported", "selectop_select_swap",
    "negate_condition", "negate_comparison", "archi_ptr64",
  ].map(@compcert_backend.thm) + [@ind_types.distinctness("comparison")]
  let check = (goal : String) => {
    let proof = @tactics.prove(@common.tm(goal), @simp.rewrite_tac(@list.List(rules)))
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
  let x = "CminorSel_Evar(XH)"
  let y = "CminorSel_Evar(XO(XH))"
  let z = "CminorSel_Evar(XI(XH))"
  let args = "CminorSel_Econs(\{z}, CminorSel_Enil)"
  let cmp = "CminorSel_Eop(Ocmp(Ccompimm(Cge, word(3))), \{args})"
  let plain = "Ccompuimm(Cne, integers_zero)"
  let result = (ty : String, c : String, a : String, b : String) =>
    "CminorSel_Eop(Osel(\{c}, \{ty}), CminorSel_Econs(\{a}, CminorSel_Econs(\{b}, \{args})))"
  check("selection_sel_select(Tint, \{z}, \{x}, \{y}) == \{result("Tint", plain, x, y)}")
  check("selection_sel_select(Tlong, \{cmp}, \{x}, \{y}) == \{result("Tlong", "Ccompimm(Clt, word(3))", y, x)}")
  let branch = (c : String) => "CminorSel_Econdition(CminorSel_CEcond(\{c}, \{args}), \{x}, \{y})"
  check("selection_sel_select(Tfloat, \{z}, \{x}, \{y}) == \{branch(plain)}")
  check("selection_sel_select(Tsingle, \{cmp}, \{x}, \{y}) == \{branch("Ccompimm(Cge, word(3))")}")
  let source = "Cminor_Evar(XI(XH)), Cminor_Evar(XH), Cminor_Evar(XO(XH))"
  for size in ["T", "F"] {
    check("selection_sel_select_expr((id : Positive) => F, \{size}, Tint, \{source}) == \{result("Tint", plain, x, y)}")
  }
}
