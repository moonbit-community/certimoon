// Closed computations of both equation views and their range queries.
// See allocation_order.mbt and allocation_sets.mbt for the license.

///|
test "Allocation orders equations by register and location and detects partial overlap" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let eval = (rules : Array[@kernel.Thm]) => @equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(@simp.rewrite_conv(@list.List(rules))),
    @int.int_red_conv, @calc_num.num_red_conv,
  ])))
  let check = (reduce : @equal.Conv, expression : String, expected : String) => {
    let result = reduce(tm(expression))
    let value = @kernel.rand(@kernel.concl(result))
    assert_true(@kernel.hyp(result).is_empty())
    assert_true(@kernel.frees(@kernel.concl(result)).is_empty())
    guard @basics.aconv(value, tm(expected)) else {
      raise Failure("Unexpected result for " + expression + " = " + @common.show(value))
    }
    result
  }
  let rules = [
    "allocation_ereg", "allocation_eloc", "allocation_ekind",
    "orderedloc_lt", "orderedtyp_lt", "indexedtyp_index", "orderedslot_lt", "indexedslot_index",
    "plt", "ple", "pos_to_num", "positive_distinct", "positive_inj",
  ].map(th) + [
    @ind_types.injectivity("loc"), @ind_types.distinctness("slot"), @ind_types.distinctness("typ"),
    @ind_types.injectivity("allocation_equation"), @ind_types.distinctness("allocation_equation_kind"),
  ]
  let sort = eval(rules + [
    "allocation_orderedeqkind_lt", "allocation_indexedeqkind_index", "allocation_orderedequation_lt",
    "allocation_orderedequation_lt'", "allocation_eqs1", "allocation_eqs2", "allocation_elements", "allocation_insert",
  ].map(th) + [@lists.thm("ITLIST")])
  // Register 1 comes before register 2, but its stack location comes
  // after the two words at offset 0. The kind breaks a tie at offset 4.
  let word = "Alloc_Eq(Alloc_Full, XH, S(Local, int_of_num(4), Tint))"
  let low = "Alloc_Eq(Alloc_Low, XH, S(Local, int_of_num(4), Tint))"
  let wide = "Alloc_Eq(Alloc_Full, XO(XH), S(Local, int_of_num(0), Tlong))"
  let eqs = "[\{wide}, \{low}, \{wide}, \{word}]"
  let by_reg = check(sort, "allocation_eqs1(\{eqs})", "[\{word}, \{low}, \{wide}]")
  let by_loc = check(sort, "allocation_eqs2(\{eqs})", "[\{wide}, \{word}, \{low}]")
  let query = eval(rules + [
    "allocation_select_reg_l", "allocation_select_reg_h", "allocation_select_loc_l", "allocation_select_loc_h",
    "orderedloc_diff_low_bound", "orderedloc_diff_high_bound", "locations_typesize",
    "allocation_elements_between", "allocation_equations_reg", "allocation_equations_loc",
    "allocation_reg_unconstrained", "allocation_loc_unconstrained", "allocation_reg_loc_unconstrained",
  ].map(th) + [by_reg, by_loc, @lists.thm("FILTER"), @ind_types.distinctness("list")])
  // The preceding slot overlaps only when it holds a two-word value.
  // At the upper end the query spans words 3 and 4.
  let overlap = "S(Local, int_of_num(1), Tint)"
  let adjacent = "S(Local, int_of_num(2), Tint)"
  let after_word = "S(Local, int_of_num(5), Tint)"
  let other = "S(Incoming, int_of_num(1), Tint)"
  let upper = "S(Local, int_of_num(3), Tlong)"
  for (expression, expected) in [
    ("allocation_equations_reg(XH, \{eqs})", "[\{word}, \{low}]"),
    ("allocation_equations_loc(\{overlap}, \{eqs})", "[\{wide}]"),
    ("allocation_equations_loc(\{upper}, \{eqs})", "[\{word}, \{low}]"),
    ("allocation_reg_unconstrained(XH, \{eqs})", "F"),
    ("allocation_reg_unconstrained(XI(XH), \{eqs})", "T"),
    ("allocation_loc_unconstrained(\{overlap}, \{eqs})", "F"),
    ("allocation_loc_unconstrained(\{adjacent}, \{eqs})", "T"),
    ("allocation_loc_unconstrained(\{after_word}, \{eqs})", "T"),
    ("allocation_loc_unconstrained(\{other}, \{eqs})", "T"),
    ("allocation_reg_loc_unconstrained(XI(XH), \{adjacent}, \{eqs})", "T"),
    ("allocation_reg_loc_unconstrained(XI(XH), \{overlap}, \{eqs})", "F"),
    ("allocation_reg_loc_unconstrained(XH, \{adjacent}, \{eqs})", "F"),
  ] {
    ignore(check(query, expression, expected))
  }
}
