// Closed computations for Allocation's location substitutions.
// See allocation.mbt for the license.

///|
fn allocation_subst_loc_check(goals : Array[String]) -> Unit raise {
  @compcert_backend.load()
  let rules = [
    "allocation_subst_loc", "allocation_subst_loc_pair", "allocation_subst_loc_part", "allocation_subst_loc_map",
    "allocation_ereg", "allocation_ekind", "allocation_eloc", "allocation_eqs2", "allocation_elements",
    "allocation_insert", "allocation_equations_loc", "allocation_elements_between",
    "allocation_select_loc_l", "allocation_select_loc_h", "allocation_orderedequation_lt'",
    "allocation_orderedeqkind_lt", "allocation_indexedeqkind_index", "orderedloc_lt",
    "orderedloc_diff_low_bound", "orderedloc_diff_high_bound", "orderedtyp_lt", "indexedtyp_index",
    "orderedslot_lt", "indexedslot_index", "indexedmreg_index", "loc_diff", "locations_typesize",
    "plt", "pos_to_num", "allocation_well_typed_move", "allocation_loc_type_compat",
    "allocation_long_type_compat", "allocation_sel_type", "loc_type", "subtype",
  ].map(@compcert_backend.thm) + [
    @lists.thm("ALL"), @lists.thm("FILTER"), @lists.thm("ITLIST"), @lists.thm("APPEND"),
    @ind_types.injectivity("allocation_equation"), @ind_types.distinctness("allocation_equation_kind"),
    @ind_types.injectivity("loc"), @ind_types.distinctness("loc"),
    @ind_types.distinctness("typ"), @ind_types.distinctness("mreg"),
  ]
  let evaluate = @equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(@simp.rewrite_conv(@list.List(rules))),
    @int.int_red_conv, @calc_num.num_red_conv,
  ])))
  for goal in goals {
    let proof = @tactics.prove(@common.tm(goal), @tactics.conv_tac(evaluate)) catch {
      e => raise Failure(goal + " " + e.to_string())
    }
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
}

///|
test "Allocation rejects partially overlapping slots and checks the type of an exact store" {
  let slot = (n : Int, ty : String) => "S(Local, int_of_num(\{n}), \{ty})"
  let eq = (l : String) => "Alloc_Eq(Alloc_Full, XH, \{l})"
  let dst = slot(3, "Tlong")
  let subst = (l : String) => "allocation_subst_loc(\{dst}, R(R5), [\{eq(l)}])"
  let typed = (ty : String) => "allocation_well_typed_move((r : Positive) => \{ty}, \{dst}, [\{eq(dst)}])"
  allocation_subst_loc_check([
    subst(slot(2, "Tlong")) + " == NONE",
    subst(slot(4, "Tint")) + " == NONE",
    subst(slot(2, "Tint")) + " == SOME([\{eq(slot(2, "Tint"))}])",
    subst(dst) + " == SOME([\{eq("R(R5)")}])",
    typed("Tlong"), "!" + typed("Tint"),
  ])
}

///|
test "Allocation splits full equations and checks the requested part when merging" {
  let dst = "Alloc_Eq(Alloc_Full, XH, R(R10))"
  let hi = "Alloc_Eq(Alloc_High, XH, R(R5))"
  let lo = "Alloc_Eq(Alloc_Low, XH, R(R6))"
  let pair = "allocation_subst_loc_pair(R(R10), R(R5), R(R6), "
  let part = "allocation_subst_loc_part(R(R5), R(R10), "
  let typed = (ty : String) => "allocation_long_type_compat((r : Positive) => \{ty}, R(R10), [\{dst}])"
  allocation_subst_loc_check([
    "\{pair}[\{dst}]) == SOME([\{hi}, \{lo}])",
    "\{pair}[Alloc_Eq(Alloc_Low, XH, R(R10))]) == NONE",
    "\{part}Alloc_High, [\{hi}]) == SOME([\{dst}])",
    "\{part}Alloc_Low, [\{hi}]) == NONE",
    typed("Tlong"), "!" + typed("Tint"),
  ])
}
