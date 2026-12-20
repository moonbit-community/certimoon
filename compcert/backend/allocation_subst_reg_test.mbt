// Closed computations for register substitution in Allocation.v.
// See allocation.mbt for the license.

///|
test "Allocation preserves self copies and merges colliding register equations" {
  @compcert_backend.load()
  let full = "Alloc_Eq(Alloc_Full, XH, R(R5))"
  let high = "Alloc_Eq(Alloc_High, XH, R(R5))"
  let low = "Alloc_Eq(Alloc_Low, XH, R(R5))"
  let copied = "Alloc_Eq(Alloc_Full, XO(XH), R(R5))"
  let replace = "allocation_subst_reg_kind(XH, Alloc_High, XH, Alloc_Full, "
  let goals = [
    "allocation_subst_reg(XH, XH, [\{full}]) == [\{full}]",
    "allocation_subst_reg_kind(XH, Alloc_High, XH, Alloc_High, [\{high}]) == [\{high}]",
    "allocation_subst_reg(XH, XO(XH), [\{full}, \{copied}, \{full}]) == [\{copied}]",
    // A self copy can still change the selected part of a register.
    "\{replace}[\{high}]) == [\{full}]",
    "\{replace}[\{high}, \{full}]) == [\{full}]",
    "\{replace}[\{low}]) == [\{low}]",
  ]
  let rules = [
    "allocation_subst_reg", "allocation_subst_reg_kind", "allocation_ereg", "allocation_ekind",
    "allocation_eloc", "allocation_eqs1", "allocation_elements", "allocation_insert",
  ].map(@compcert_backend.thm) + [
    @lists.thm("MAP"), @lists.thm("ITLIST"), @ind_types.distinctness("positive"),
    @ind_types.distinctness("allocation_equation_kind"),
  ]
  let proof = @tactics.prove(@common.tm(goals.join(" && ")), @simp.rewrite_tac(@list.List(rules)))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}
