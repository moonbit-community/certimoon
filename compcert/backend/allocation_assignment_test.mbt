// Instantiate the parallel assignment theorem for a split result.
// See allocation.mbt for the license.

///|
test "Allocation restores both halves of a result after a parallel assignment" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let eqs = "[Alloc_Eq(Alloc_High, XH, R(R5)), Alloc_Eq(Alloc_Low, XH, R(R6))]"
  let pair = "Twolong(R5, R6)"
  let rs = "pmap_init(Vundef)"
  let ls = "locmap_init(Vundef)"
  let value = "Vlong(word(4294967298))"
  let expected = "allocation_satisf(pmap_set(XH, \{value}, \{rs}), locmap_setpair(\{pair}, \{value}, \{ls}), \{eqs})"
  let mut proof = @bool.ispecl(@list.List([
    tm(rs), tm(ls), tm("XH"), tm(pair), tm(eqs), tm("allocation_empty_eqs"), tm(value), tm(value),
  ]), th("allocation_parallel_assignment_satisf_2"))
  let facts = [
    "allocation_remove_equations_res", "allocation_remove_equation", "allocation_empty_eqs",
    "allocation_reg_unconstrained_iff", "allocation_loc_unconstrained_iff", "allocation_satisf",
    "regs_of_rpair", "val_lessdef_rules",
  ].map(th) + [
    @lists.thm("FILTER"), @lists.thm("MAP"), @lists.thm("ALL"), @lists.thm("MEM"),
    @ind_types.distinctness("mreg"), @ind_types.injectivity("allocation_equation"),
    @ind_types.distinctness("allocation_equation_kind"),
  ]
  for _ in 0..<5 {
    let premise = @basics.dest_imp(@kernel.concl(proof)).0
    proof = @bool.mp(proof, @tactics.prove(premise, @simp.rewrite_tac(@list.List(facts))))
  }
  assert_true(@basics.aconv(@kernel.concl(proof), tm(expected)))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}
