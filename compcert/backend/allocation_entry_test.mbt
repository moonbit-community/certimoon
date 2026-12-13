// Closed computations for local transfers, calling conventions and
// the entry check. See allocation.mbt for the license.

///|
fn allocation_check_constraints(goals : Array[String]) -> Unit raise {
  @compcert_backend.load()
  let rules = [
    "allocation_compat_entry", "allocation_compat_param", "allocation_compat_left", "allocation_compat_left2",
    "allocation_transfer_use_def", "allocation_add_equations", "allocation_add_equation", "allocation_remove_equation",
    "allocation_can_undef", "allocation_can_undef_except", "allocation_reg_loc_unconstrained",
    "allocation_reg_unconstrained", "allocation_loc_unconstrained", "allocation_equations_reg", "allocation_equations_loc",
    "allocation_elements_between", "allocation_eqs1", "allocation_eqs2", "allocation_elements", "allocation_insert",
    "allocation_orderedequation_lt", "allocation_orderedequation_lt'", "allocation_orderedeqkind_lt",
    "allocation_indexedeqkind_index", "allocation_ereg", "allocation_eloc", "allocation_ekind",
    "allocation_select_reg_l", "allocation_select_reg_h", "allocation_select_loc_l", "allocation_select_loc_h",
    "orderedloc_diff_low_bound", "orderedloc_diff_high_bound", "orderedloc_lt", "indexedmreg_index",
    "allocation_no_caller_saves", "allocation_ros_compatible_tailcall", "callee_save_loc", "is_callee_save",
    "plt", "ple", "pos_to_num", "positive_distinct", "positive_inj",
  ].map(@compcert_backend.thm) + [
    @lists.thm("MEM"), @lists.thm("ITLIST"), @lists.thm("FILTER"), @lists.thm("ALL"), @lists.thm("NOT_CONS_NIL"),
    @ind_types.injectivity("allocation_equation"), @ind_types.distinctness("allocation_equation_kind"),
    @ind_types.injectivity("loc"), @ind_types.distinctness("loc"), @ind_types.distinctness("mreg"),
    @ind_types.distinctness("slot"), @ind_types.distinctness("list"),
  ]
  let reduce = @equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(@simp.rewrite_conv(@list.List(rules))), @int.int_red_conv, @calc_num.num_red_conv,
  ])))
  let proof = @tactics.prove(@common.tm(goals.join(" && ")), @tactics.conv_tac(reduce))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}

///|
test "Allocation rejects a clobber of a live register while allowing a write to the destination" {
  let dst = "Alloc_Eq(Alloc_Full, XH, R(R5))"
  let live = "Alloc_Eq(Alloc_Full, XO(XH), R(R6))"
  let source = "Alloc_Eq(Alloc_Full, XI(XH), R(R7))"
  let step = (und : String) =>
    "allocation_transfer_use_def([XI(XH)], XH, [R7], R5, [\{und}], [\{dst}, \{live}])"
  allocation_check_constraints([
    "\{step("R5")} == SOME([\{source}, \{live}])",
    "\{step("R6")} == NONE",
    "!allocation_can_undef([R5], [\{dst}])",
    "allocation_can_undef_except(R(R5), [R5, R6], [\{dst}])",
    "!allocation_can_undef_except(R(R5), [R5, R6], [\{live}])",
    "allocation_transfer_use_def(NIL, XH, NIL, R6, NIL, [\{dst}]) == NONE",
  ])
}

///|
test "Allocation entry compatibility checks parameter counts and high and low word order" {
  let full = "Alloc_Eq(Alloc_Full, XH, R(R5))"
  let eqs = "[Alloc_Eq(Alloc_High, XH, R(R5)), Alloc_Eq(Alloc_Low, XH, R(R6))]"
  allocation_check_constraints([
    "allocation_compat_entry([XH], [One(R(R5))], [\{full}])",
    "!allocation_compat_entry([XH], [One(R(R6))], [\{full}])",
    "!allocation_compat_entry([XH], NIL, NIL)",
    "!allocation_compat_entry(NIL, [One(R(R5))], NIL)",
    "allocation_compat_entry([XH], [Twolong(R(R5), R(R6))], \{eqs})",
    "!allocation_compat_entry([XH], [Twolong(R(R6), R(R5))], \{eqs})",
  ])
}

///|
test "Allocation distinguishes call preservation from tail-call target availability" {
  let survives = (l : String) => "allocation_no_caller_saves([Alloc_Eq(Alloc_Full, XH, \{l})])"
  allocation_check_constraints([
    survives("R(R8)"), "!" + survives("R(R5)"),
    survives("S(Local, int_of_num(0), Tlong)"), "!" + survives("S(Outgoing, int_of_num(0), Tlong)"),
    "allocation_ros_compatible_tailcall(INR(XH))",
    "allocation_ros_compatible_tailcall(INL(R5))", "!allocation_ros_compatible_tailcall(INL(R8))",
  ])
}
