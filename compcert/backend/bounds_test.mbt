// Closed computations of CompCert v3.18's stack bounds. See bounds.mbt.

///|
fn bounds_rules() -> Array[@kernel.Thm] raise {
  [
    "bounds_function_bounds_fields", "bounds_max_over_slots_of_funct", "bounds_max_over_slots_of_instr",
    "bounds_max_over_instrs", "bounds_max_over_list", "bounds_slots_of_instr", "bounds_slots_of_locs",
    "bounds_local_slot", "bounds_outgoing_slot", "bounds_outgoing_space", "bounds_record_regs_of_function",
    "bounds_record_regs_of_instr", "bounds_record_reg", "bounds_insert_reg", "is_callee_save", "linear_fn_code",
    "linear_fn_stacksize", "locations_typesize", "size_arguments", "max_outgoing_1", "max_outgoing_2",
    "fold_left", "loc_arguments_main",
  ].map(@compcert_backend.thm) + [@ind_types.distinctness("slot")]
}

///|
fn bounds_check(
  f : String, saves : String, locals : Int, outgoing : Int, data : Int,
  extra? : Array[@kernel.Thm] = [],
) -> Unit raise {
  let th = @compcert_backend.thm
  let tm = @common.tm
  let rules = bounds_rules() + extra
  let eval = @equal.top_depth_conv(@equal.orelsec(
    @int.int_red_conv, @equal.changed_conv(@simp.rewrite_conv(@list.List(rules))),
  ))
  let b = "bounds_function_bounds(\{f})"
  let fields = @tactics.prove(tm((
    $|bounds_used_callee_save(\{b}) == (\{saves} : List[Mreg]) &&
    $|bounds_bound_local(\{b}) == int_of_num(\{locals}) &&
    $|bounds_bound_outgoing(\{b}) == int_of_num(\{outgoing}) &&
    $|bounds_bound_stack_data(\{b}) == int_of_num(\{data})
  )), @tactics.conv_tac(eval))
  let covers = @bool.spec(tm(f), th("bounds_function_is_within_bounds"))
  assert_true(@basics.aconv(@kernel.concl(covers), tm("bounds_function_within_bounds(\{f}, \{b})")))
  for proof in [fields, covers] {
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
}

///|
test "Bounds separates stack data in bytes from spill slots on the compiled functions" {
  @compcert_backend.load()
  let clean = compiler_linear_functions(clean=true)
  bounds_check(clean[0], "NIL", 0, 0, 4)
  bounds_check(clean[1], "NIL", 0, 0, 0)
}

///|
test "Bounds reserves the larger of the argument area and explicit outgoing slots" {
  @compcert_backend.load()
  let (sg, args) = linear_nine_int_arguments()
  let call = "Linear_Lcall(\{sg}, INR(XH))"
  // The call alone needs one word. The incoming slot belongs to the
  // caller. Neither a negative data size nor an empty area uses space.
  let code = "Linear_Lgetstack(Incoming, int_of_num(0), Tint, R10), \{call}, Linear_Lreturn"
  bounds_check("Linear_Mkfunction(\{sg}, -int_of_num(2), [\{code}])", "NIL", 0, 1, 0, extra=[args])
  // Each long occupies two words. The local ends at 4, the explicit
  // outgoing argument at 6. Only R18 needs to be saved.
  let spill = "Linear_Lsetstack(R18, Local, int_of_num(2), Tlong)"
  let out = "Linear_Lsetstack(R10, Outgoing, int_of_num(4), Tlong)"
  let body = "[\{spill}, \{out}, \{call}, Linear_Lreturn]"
  bounds_check("Linear_Mkfunction(signature_main, int_of_num(13), \{body})", "[R18]", 4, 6, 13, extra=[args])
}

///|
test "Bounds sees a local slot inside a typed split-long builtin argument" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let ef = "EF_builtin(NIL, Mksignature([Xlong], Xvoid, cc_default))"
  let arg = "BA_splitlong(BA(R(R10)), BA(S(Local, int_of_num(5), Tint)))"
  let builtin = "Linear_Lbuiltin(\{ef}, [\{arg}], BR_none)"
  let f = "Linear_Mkfunction(signature_main, int_of_num(0), [\{builtin}, Linear_Lreturn])"
  let operands = ["params_of_builtin_args", "params_of_builtin_arg"].map(th) + [@lists.thm("APPEND")]
  lineartyping_check([("lineartyping_wt_function(\{f})", true)],
    extra=operands + ["lineartyping_loc_valid", "lineartyping_wt_builtin_res"].map(th))
  bounds_check(f, "NIL", 6, 0, 0, extra=operands +
    ["bounds_record_regs", "params_of_builtin_res", "destroyed_by_builtin"].map(th) +
    [@ind_types.distinctness("list")])
}
