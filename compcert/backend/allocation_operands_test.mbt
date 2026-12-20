// Closed computations for the operand equations in Allocation.v.
// See allocation.mbt for the license.

///|
fn allocation_operands_check(goals : Array[String]) -> Unit raise {
  @compcert_backend.load()
  let rules = [
    "allocation_add_equations", "allocation_add_equations_args", "allocation_add_equations_res",
    "allocation_remove_equations_res", "allocation_add_equation_ros", "allocation_add_equation",
    "allocation_remove_equation", "allocation_empty_eqs",
  ].map(@compcert_backend.thm) + [
    @lists.thm("MEM"), @lists.thm("FILTER"), @ind_types.distinctness("list"),
    @ind_types.injectivity("allocation_equation"), @ind_types.distinctness("allocation_equation_kind"),
    @ind_types.injectivity("loc"), @ind_types.distinctness("loc"),
    @ind_types.distinctness("positive"), @ind_types.distinctness("mreg"),
  ]
  let proof = @tactics.prove(@common.tm(goals.join(" && ")), @simp.rewrite_tac(@list.List(rules)))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}

///|
test "Allocation pairs register lists, skips duplicate equations and checks both lengths" {
  let first = "Alloc_Eq(Alloc_Full, XH, R(R5))"
  let second = "Alloc_Eq(Alloc_Full, XO(XH), R(R6))"
  allocation_operands_check([
    "allocation_add_equations([XH, XO(XH)], [R5, R6], allocation_empty_eqs) == SOME([\{second}, \{first}])",
    "allocation_add_equations([XH, XH], [R5, R5], allocation_empty_eqs) == SOME([\{first}])",
    "allocation_add_equations([XH], [R5, R6], allocation_empty_eqs) == NONE",
    "allocation_add_equations([XH, XO(XH)], [R5], allocation_empty_eqs) == NONE",
  ])
}

///|
test "Allocation pairs register and stack arguments and rejects split arguments on RV64" {
  let slot = "S(Outgoing, int_of_num(0), Tint)"
  let expected = "[Alloc_Eq(Alloc_Full, XO(XH), \{slot}), Alloc_Eq(Alloc_Full, XH, R(R10))]"
  allocation_operands_check([
    "allocation_add_equations_args([XH, XO(XH)], [Tlong, Tint], [One(R(R10)), One(\{slot})], NIL) == SOME(\{expected})",
    "allocation_add_equations_args([XH], [Tlong], [Twolong(R(R10), R(R11))], NIL) == NONE",
    "allocation_add_equations_args([XH], NIL, [One(R(R10))], NIL) == NONE",
    "allocation_add_equations_args([XH], [Tlong], NIL, NIL) == NONE",
    "allocation_add_equations_args([XH], [Tlong, Tint], [One(R(R10))], NIL) == NONE",
  ])
}

///|
test "Allocation rejects split results on RV64 and requires distinct registers for split removal" {
  let full = "Alloc_Eq(Alloc_Full, XH, R(R10))"
  let hi = "Alloc_Eq(Alloc_High, XH, R(R10))"
  let lo = "Alloc_Eq(Alloc_Low, XH, R(R11))"
  let other = "Alloc_Eq(Alloc_Low, XH, R(R10))"
  let eqs = "[\{lo}, \{full}, \{hi}, \{other}]"
  allocation_operands_check([
    "allocation_add_equations_res(XH, Tlong, One(R10), NIL) == SOME([\{full}])",
    "allocation_add_equations_res(XH, Tlong, Twolong(R10, R11), NIL) == NONE",
    "allocation_remove_equations_res(XH, One(R10), \{eqs}) == SOME([\{lo}, \{hi}, \{other}])",
    "allocation_remove_equations_res(XH, Twolong(R10, R11), \{eqs}) == SOME([\{full}, \{other}])",
    "allocation_remove_equations_res(XH, Twolong(R10, R10), \{eqs}) == NONE",
  ])
}

///|
test "Allocation pairs register callees and requires matching direct call symbols" {
  let eq = "Alloc_Eq(Alloc_Full, XH, R(R5))"
  allocation_operands_check([
    "allocation_add_equation_ros(INL(XH), INL(R5), NIL) == SOME([\{eq}])",
    "allocation_add_equation_ros(INR(XH), INR(XH), [\{eq}]) == SOME([\{eq}])",
    "allocation_add_equation_ros(INR(XH), INR(XO(XH)), NIL) == NONE",
    "allocation_add_equation_ros(INL(XH), INR(XH), NIL) == NONE",
    "allocation_add_equation_ros(INR(XH), INL(R5), NIL) == NONE",
  ])
}
