// CompCert v3.18, Allocation.v. Closed computations of the backwards
// transfer, including split shapes that RV64 block matching skips.
// See allocation.mbt for the license.

///|
fn allocation_transfer_rules(extra : Array[String]) -> Array[@kernel.Thm] raise {
  ([
    "allocation_transfer_aux", "allocation_track_moves", "allocation_bind_equations",
    "allocation_empty_eqs", "allocation_add_equations", "allocation_add_equation", "allocation_remove_equation",
    "allocation_transfer_use_def", "allocation_can_undef", "allocation_reg_loc_unconstrained",
    "allocation_reg_unconstrained", "allocation_loc_unconstrained", "allocation_equations_reg",
    "allocation_equations_loc", "allocation_elements_between", "allocation_select_reg_l",
    "allocation_select_reg_h", "allocation_select_loc_l", "allocation_select_loc_h",
    "allocation_eqs1", "allocation_eqs2", "allocation_insert", "allocation_elements",
    "allocation_ereg", "allocation_ekind", "allocation_eloc", "orderedloc_lt",
    "orderedloc_diff_low_bound", "orderedloc_diff_high_bound", "indexedmreg_index",
    "archi_ptr64", "ple", "plt", "pos_to_num",
  ] + extra).map(@compcert_backend.thm) + [
    @lists.thm("MAP"), @lists.thm("FILTER"), @lists.thm("ITLIST"), @lists.thm("APPEND"),
    @lists.thm("MEM"), @lists.thm("ALL"), @ind_types.distinctness("list"),
    @ind_types.injectivity("allocation_equation"), @ind_types.distinctness("allocation_equation_kind"),
    @ind_types.injectivity("loc"), @ind_types.distinctness("loc"),
    @ind_types.distinctness("positive"), @ind_types.distinctness("mreg"),
  ]
}

///|
fn allocation_transfer_checks(goals : Array[String], extra : Array[String]) -> Unit raise {
  @compcert_backend.load()
  let rules = allocation_transfer_rules(extra)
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
let allocation_transfer_fn : String = "Mkfunction(signature_main, NIL, int_of_num(0), ptree_empty, XH)"

///|
fn allocation_transfer_case(shape : String, post : String, pre : String) -> String {
  "allocation_transfer_aux(\{allocation_transfer_fn}, (r : Positive) => Tint, Alloc_BS\{shape}, \{post}) == \{pre}"
}

///|
test "Allocation retains incoming errors and reports the PC for unmatched and invalid blocks" {
  let at = (msg : String) =>
    "Error([MSG(\{@lib.coq_string("At PC ")}), POS(XO(XH)), MSG(\{@lib.coq_string(msg)})])"
  let run = (shapes : String, after : String) =>
    "allocation_transfer(\{allocation_transfer_fn}, (r : Positive) => Tint, \{shapes}, XO(XH), \{after})"
  let live = "OK([Alloc_Eq(Alloc_Full, XH, R(R10))])"
  let dead = "ptree_set(XO(XH), Alloc_BSopdead(Oneg, [XO(XH)], XH, NIL, XH), ptree_empty)"
  let err = "Error([POS(XI(XH))])"
  allocation_transfer_checks([
    run("ptree_empty", err) + " == " + err,
    run("ptree_empty", live) + " == " + at(": unmatched block"),
    run(dead, live) + " == " + at(": invalid register allocation"),
    run(dead, "OK(NIL)") + " == OK(NIL)",
  ], ["allocation_transfer", "ptree_gempty", "ptree_gss"])
}

///|
test "Allocation follows register moves backwards and checks incoming stack clobbers" {
  let check = allocation_transfer_case
  let live = "[Alloc_Eq(Alloc_Full, XH, R(R10))]"
  let chain = "Alloc_MV(R(R5), R(R6)), Alloc_MV(R(R6), R(R10))"
  let slot = "S(Incoming, int_of_num(0), Tint)"
  let reload = "Alloc_MV(\{slot}, R(R10))"
  let temp = "[Alloc_Eq(Alloc_Full, XH, R(R30))]"
  let before = "[Alloc_MV(R(R5), R(R6))]"
  let after = "[Alloc_MV(R(R7), R(R10))]"
  allocation_transfer_checks([
    check("nop([\{chain}], XH)", live, "SOME([Alloc_Eq(Alloc_Full, XH, R(R5))])"),
    check("op(Oneg, [XO(XH)], XH, \{before}, [R6], R7, \{after}, XH)", live,
      "SOME([Alloc_Eq(Alloc_Full, XO(XH), R(R5))])"),
    check("nop([\{reload}], XH)", temp, "NONE"),
    check("nop([Alloc_MV(\{slot}, R(R30))], XH)", temp, "SOME([Alloc_Eq(Alloc_Full, XH, \{slot})])"),
    check("nop([Alloc_MVmakelong(R5, R6, R10)], XH)", "NIL", "NONE"),
    check("nop([Alloc_MVlowlong(R5, R10)], XH)", "NIL", "NONE"),
    check("nop([Alloc_MVhighlong(R5, R10)], XH)", "NIL", "NONE"),
    check("move(XO(XH), XH, NIL, XH)", live, "SOME([Alloc_Eq(Alloc_Full, XO(XH), R(R10))])"),
  ], [
    "allocation_can_undef_except", "allocation_well_typed_move", "allocation_destroyed_by_move",
    "ltl_destroyed_by_getstack", "temp_for_parent_frame", "destroyed_by_op",
    "allocation_subst_loc", "allocation_subst_loc_map", "loc_diff", "allocation_subst_reg",
  ])
}

///|
test "Allocation checks live definitions and propagates operands across loads, stores and branches" {
  let check = allocation_transfer_case
  let live = "[Alloc_Eq(Alloc_Full, XH, R(R10))]"
  let arg = "SOME([Alloc_Eq(Alloc_Full, XO(XH), R(R5))])"
  let load = "Mint32, Ainstack(integers_zero), NIL, XH, NIL"
  let jump = "jumptable(XO(XH), NIL, R5, [XH])"
  allocation_transfer_checks([
    check("op(Oneg, [XO(XH)], XH, NIL, [R5], R10, NIL, XH)", live, arg),
    check("load(\{load}, NIL, R10, NIL, XH)", live, "SOME(NIL)"),
    check("load(\{load}, NIL, R6, NIL, XH)", live, "NONE"),
    check("loaddead(\{load}, XH)", live, "NONE"),
    check("store(Mint32, Ainstack(integers_zero), NIL, XO(XH), NIL, NIL, R5, XH)", "NIL", arg),
    check("cond(Ccompimm(Ceq, word(0)), [XO(XH)], NIL, [R5], XH, XO(XH))", "NIL", arg),
    check(jump, "NIL", arg),
    check(jump, "[Alloc_Eq(Alloc_Full, XH, R(R6))]", "NONE"),
  ], ["destroyed_by_op", "destroyed_by_load", "destroyed_by_store", "destroyed_by_cond", "destroyed_by_jumptable"])
}

///|
test "Allocation uses little endian word order for both halves of a split transfer" {
  let check = allocation_transfer_case
  let low = "Alloc_Eq(Alloc_Low, XH, R(R5))"
  let high = "Alloc_Eq(Alloc_High, XH, R(R6))"
  let both = "[\{low}, \{high}]"
  let first = "Ainstack(integers_zero)"
  let two = "\{first}, Ainstack(integers_repr(int_of_num(4))), NIL, XH, NIL, NIL, R5, NIL, NIL, R6"
  allocation_transfer_checks([
    check("makelong(XO(XH), XI(XH), XH, NIL, XH)", "[\{high}]", "SOME([Alloc_Eq(Alloc_Full, XO(XH), R(R6))])"),
    check("lowlong(XO(XH), XH, NIL, XH)", "[Alloc_Eq(Alloc_Full, XH, R(R5))]", "SOME([Alloc_Eq(Alloc_Low, XO(XH), R(R5))])"),
    check("highlong(XO(XH), XH, NIL, XH)", "[Alloc_Eq(Alloc_Full, XH, R(R6))]", "SOME([Alloc_Eq(Alloc_High, XO(XH), R(R6))])"),
    check("store2(\{two}, XH)", "NIL", "SOME(\{both})"),
    check("load2(\{two}, NIL, XH)", both, "SOME(NIL)"),
    check("load2_1(\{first}, NIL, XH, NIL, NIL, R5, NIL, XH)", "[\{low}]", "SOME(NIL)"),
    check("load2_2(\{first}, Ainstack(word(4)), NIL, XH, NIL, NIL, R6, NIL, XH)", "[\{high}]", "SOME(NIL)"),
  ], [
    "archi_big_endian", "allocation_kind_first_word", "allocation_kind_second_word",
    "allocation_subst_reg_kind", "destroyed_by_load", "destroyed_by_store",
  ])
}

///|
test "Allocation checks call targets, debug operands and return equations" {
  let check = allocation_transfer_case
  let live = "[Alloc_Eq(Alloc_Full, XH, R(R10))]"
  let call = "signature_main, INR(XH), NIL"
  let debug = "EF_debug(XH, XH, [Tint])"
  let args = "[BA(XH)], BR_none, NIL, NIL, BR_none, NIL, XH"
  allocation_transfer_checks([
    check("call(\{call}, XH, NIL, INR(XH), NIL, XH)", live, "SOME(NIL)"),
    check("call(\{call}, XH, NIL, INR(XO(XH)), NIL, XH)", live, "NONE"),
    check("call(\{call}, XH, NIL, INR(XH), NIL, XH)", "[Alloc_Eq(Alloc_Full, XO(XH), R(R5))]", "NONE"),
    check("tailcall(signature_main, INL(XH), NIL, NIL, INL(R8))", live, "NONE"),
    check("tailcall(\{call}, NIL, INR(XH))", live, "SOME(NIL)"),
    check("builtin(\{debug}, \{args})", "NIL", "SOME(NIL)"),
    check("builtin(EF_vstore(Mint32), \{args})", "NIL", "NONE"),
    check("return(NONE, NIL)", live, "SOME(NIL)"),
    check("return(SOME(XH), NIL)", "NIL", "SOME(\{live})"),
  ], [
    "signature_main", "rtl_fn_sig", "proj_sig_args", "proj_sig_res", "proj_xtype", "sig_args", "sig_res",
    "loc_arguments", "loc_arguments_rec", "loc_result", "regs_of_rpair", "regs_of_rpairs", "tailcall_is_possible",
    "allocation_remove_equations_res", "allocation_add_equations_res", "allocation_no_caller_saves",
    "callee_save_loc", "is_callee_save",
    "allocation_add_equation_ros", "allocation_add_equations_args", "allocation_ros_compatible_tailcall",
    "allocation_remove_equations_builtin_res", "params_of_builtin_res", "destroyed_by_builtin",
    "allocation_add_equations_builtin", "allocation_add_equations_debug_args", "allocation_add_equations_builtin_args",
    "allocation_scan_builtin_args",
  ])
}
