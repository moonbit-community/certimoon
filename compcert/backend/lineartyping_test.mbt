// Closed computations of CompCert v3.18's Linear type checker.
// See lineartyping.mbt for the license.

///|
fn lineartyping_eval(extra : Array[@kernel.Thm]) -> @equal.Conv raise {
  let rules = [
    "lineartyping_wt_function", "lineartyping_wt_code", "lineartyping_wt_instr",
    "lineartyping_slot_valid", "lineartyping_slot_writable", "linear_fn_code", "linear_fn_sig",
    "mreg_type", "archi_ptr64", "subtype", "typealign", "archi_align_int64", "archi_align_float64",
  ].map(@compcert_backend.thm) + [
    @lists.thm("ALL"), @ind_types.distinctness("slot"), @equal.gsym(@int.thm("INT_REM_EQ_0")),
  ] + extra
  @equal.top_depth_conv(@equal.orelsec(
    @int.int_red_conv, @equal.changed_conv(@simp.rewrite_conv(@list.List(rules))),
  ))
}

///|
fn lineartyping_check(
  cases : Array[(String, Bool)], extra? : Array[@kernel.Thm] = [],
) -> Unit raise {
  let eval = lineartyping_eval(extra)
  for (check, ok) in cases {
    let goal = @common.tm(if ok { check } else { "!(\{check})" })
    let proof = @tactics.prove(goal, @tactics.conv_tac(eval)) catch {
      e => raise Failure("Linear typing check " + check + " " + e.to_string())
    }
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
}

///|
fn lineartyping_function_rules() -> Array[@kernel.Thm] raise {
  ["is_move_operation", "type_of_operation", "type_of_chunk"].map(@compcert_backend.thm) +
    [@pair.thm("SND"), @ind_types.distinctness("operation")]
}

///|
test "Lineartyping accepts both compiled functions and RV64 moves between register classes" {
  @compcert_backend.load()
  let clean = compiler_linear_functions(clean=true)
  // Both integer and floating-point machine registers have type Tany64 on RV64.
  lineartyping_check([
    ("lineartyping_wt_function(\{clean[0]})", true),
    ("lineartyping_wt_function(\{clean[1]})", true),
    ("lineartyping_wt_instr(\{clean[0]}, Linear_Lop(Omove, [F10], R10))", true),
  ], extra=lineartyping_function_rules())
}

///|
// The first eight arguments occupy R10 through R17. The ninth
// occupies stack slot zero. Both typing and bounds use this layout.
fn linear_nine_int_arguments() -> (String, @kernel.Thm) raise {
  let th = @compcert_backend.thm
  let sg = "Mksignature([Xint, Xint, Xint, Xint, Xint, Xint, Xint, Xint, Xint], Xint, cc_default)"
  let cs = @compute.basic_compset(())
  @compute.add_thms(@list.List([
    "loc_arguments", "loc_arguments_rec", "fixed_arguments", "int_arg", "int_param_regs",
    "list_length_z", "list_length_z_aux", "list_nth_z", "align", "zdiv", "locations_typesize",
    "archi_ptr64", "proj_sig_args", "proj_xtype", "sig_args", "sig_cc", "cc_default", "cc_vararg",
  ].map(th) + [@pair.thm("LET_DEF"), @lists.thm("MAP")]), cs)
  let eval = @equal.top_depth_conv(@equal.orelsec(@equal.changed_conv(@int.int_red_conv), compute_redex(cs)))
  (sg, eval(@common.tm("loc_arguments(\{sg})")))
}

///|
test "Lineartyping permits reading the ninth argument and rejects incoming writes and stack tail calls" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let (sg, args) = linear_nine_int_arguments()
  let f = "Linear_Mkfunction(\{sg}, int_of_num(0), NIL)"
  let instr = (i : String) => "lineartyping_wt_instr(\{f}, \{i})"
  lineartyping_check([
    (instr("Linear_Lgetstack(Incoming, int_of_num(0), Tint, R10)"), true),
    (instr("Linear_Lgetstack(Incoming, int_of_num(1), Tint, R10)"), false),
    (instr("Linear_Lgetstack(Incoming, int_of_num(0), Tlong, R10)"), false),
    (instr("Linear_Lsetstack(R10, Incoming, int_of_num(0), Tint)"), false),
    (instr("Linear_Ltailcall(\{sg}, INR(XH))"), false),
    (instr("Linear_Ltailcall(signature_main, INR(XH))"), true),
  ], extra=[
    "loc_parameters", "map_rpair", "parameter_of_argument", "regs_of_rpair", "regs_of_rpairs",
    "size_arguments", "fold_left", "max_outgoing_1", "max_outgoing_2", "locations_typesize",
    "loc_arguments_main",
  ].map(th) + [
    args, @lists.thm("MAP"), @lists.thm("APPEND"), @lists.thm("MEM"),
    @ind_types.injectivity("loc"), @ind_types.distinctness("loc"), @ind_types.distinctness("typ"),
  ])
}

///|
test "Lineartyping enforces alignment and checks nested builtin locations" {
  @compcert_backend.load()
  let f = "Linear_Mkfunction(signature_main, int_of_num(0), NIL)"
  let instr = (i : String) => "lineartyping_wt_instr(\{f}, \{i})"
  let builtin = (slot : String) => {
    let ef = "EF_builtin(NIL, Mksignature([Xlong], Xlong, cc_default))"
    let arg = "BA_splitlong(BA(R(R10)), BA(S(\{slot}, int_of_num(0), Tint)))"
    instr("Linear_Lbuiltin(\{ef}, [\{arg}], BR_splitlong(BR(R10), BR(R11)))")
  }
  lineartyping_check([
    (instr("Linear_Lsetstack(R10, Local, int_of_num(2), Tlong)"), true),
    (instr("Linear_Lsetstack(R10, Local, int_of_num(1), Tlong)"), false),
    (instr("Linear_Lsetstack(F8, Local, int_of_num(2), Tfloat)"), true),
    (instr("Linear_Lsetstack(F8, Local, int_of_num(1), Tfloat)"), false),
    (instr("Linear_Lgetstack(Local, -int_of_num(1), Tint, R10)"), false),
    (builtin("Local"), true), (builtin("Outgoing"), false),
  ], extra=[
    "lineartyping_loc_valid", "lineartyping_wt_builtin_res", "params_of_builtin_args", "params_of_builtin_arg",
    "ef_sig", "proj_sig_res", "sig_res", "proj_xtype",
  ].map(@compcert_backend.thm) + [@lists.thm("APPEND")])
}
