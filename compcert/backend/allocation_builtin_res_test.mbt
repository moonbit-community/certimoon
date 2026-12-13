// Closed builtin result computations. See allocation.mbt for the license.

///|
test "Allocation checks builtin result shapes and restores a split result" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let single = "Alloc_Eq(Alloc_Full, XH, R(R5))"
  let eqs = "[Alloc_Eq(Alloc_High, XH, R(R5)), Alloc_Eq(Alloc_Low, XH, R(R6))]"
  let split = "BR_splitlong(BR(R5), BR(R6))"
  let env = "(r : Positive) => Tlong"
  let remove = (ty : String, res : String, dst : String, e : String) =>
    "allocation_remove_equations_builtin_res((r : Positive) => \{ty}, \{res}, \{dst}, \{e})"
  let goals = [
    "\{remove("Tint", "BR(XH)", "BR(R5)", "[\{single}]")} == SOME(NIL)",
    "\{remove("Tint", "BR_none", "BR_none", eqs)} == SOME(\{eqs})",
    "\{remove("Tint", "BR(XH)", "BR_none", eqs)} == NONE",
    "\{remove("Tint", "BR(XH)", split, eqs)} == NONE",
    "\{remove("Tlong", "BR(XH)", "BR_splitlong(BR(R5), BR(R5))", eqs)} == NONE",
    "\{remove("Tlong", "BR(XH)", "BR_splitlong(BR(R5), BR_none)", eqs)} == NONE",
  ]
  let rules = [
    "allocation_remove_equations_builtin_res", "allocation_remove_equation", "allocation_empty_eqs",
    "allocation_reg_unconstrained_iff", "allocation_loc_unconstrained_iff", "allocation_satisf",
    "params_of_builtin_res", "val_lessdef_rules",
  ].map(th) + [
    @lists.thm("FILTER"), @lists.thm("APPEND"), @lists.thm("ALL"), @lists.thm("MEM"),
    @ind_types.distinctness("mreg"), @ind_types.injectivity("allocation_equation"),
    @ind_types.distinctness("allocation_equation_kind"), @ind_types.distinctness("typ"),
  ]
  let eval = @simp.rewrite_tac(@list.List(rules))
  let checks = @tactics.prove(tm(goals.join(" && ")), eval)
  assert_true(@kernel.hyp(checks).is_empty())
  assert_true(@kernel.frees(@kernel.concl(checks)).is_empty())
  let rs = "pmap_init(Vundef)"
  let ls = "locmap_init(Vundef)"
  let v = "Vlong(word(4294967298))"
  let mut proof = @bool.ispecl(@list.List([
    tm(env), tm("BR(XH)"), tm(split), tm(eqs), tm("allocation_empty_eqs"), tm(rs), tm(ls), tm(v), tm(v),
  ]), th("allocation_parallel_set_builtin_res_satisf"))
  for _ in 0..<5 {
    let premise = @basics.dest_imp(@kernel.concl(proof)).0
    proof = @bool.mp(proof, @tactics.prove(premise, eval))
  }
  let expected = "allocation_satisf(regmap_setres(BR(XH), \{v}, \{rs}), locmap_setres(\{split}, \{v}, \{ls}), \{eqs})"
  assert_true(@basics.aconv(@kernel.concl(proof), tm(expected)))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}
