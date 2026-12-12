///|
test "backend theory listing" (t : @test.Test) {
  t.write(@compcert_backend.listing())
  t.snapshot(filename="theory.txt")
}

///|
test "backend theorems are closed and use the approved axioms" {
  let _ = @compcert_backend.audit()
}

///|
test "RISC-V operations check arity and pass only the condition operands to select" {
  @compcert_backend.load()
  let goal = @common.tm(
    (
      #|∀ ge : Genv[F, V], ∀ sp : Val, ∀ m : Mem, ∀ x : Val, ∀ y : Val, ∀ a : Val, ∀ b : Val,
      #|eval_operation(ge, sp, Omove, [x], m) == SOME(x) &&
      #|eval_operation(ge, sp, Omove, [x, y], m) == NONE &&
      #|eval_operation(ge, sp, Oadd, [x, y], m) == SOME(val_add(x, y)) &&
      #|eval_operation(ge, sp, Osel(Ccomp(Ceq), Tint), [x, y, a, b], m) == SOME(val_select(val_cmp_bool(Ceq, a, b), x, y, Tint))
    ),
  )
  let _ = @tactics.prove(
    goal,
    @simp.rewrite_tac(
      @list.List([
        @compcert_backend.thm("eval_operation"),
        @compcert_backend.thm("eval_operation_with_symbols"),
        @compcert_backend.thm("eval_condition"),
      ]),
    ),
  )
}

///|
test "RISC-V machine register types, builtin clobbers and indices compute" {
  @compcert_backend.load()
  let t = @common.tm
  let th = @compcert_backend.thm
  let unfold = @simp.rewrite_conv(@list.List([
    th("mreg_type"),
    th("archi_ptr64"),
    th("destroyed_by_builtin"),
    th("indexedmreg_index"),
  ]))
  let cs = @compute.bool_compset(())
  let (string_eq, _) = @basics.strip_comb(t("((s : List[Char]) == u)"))
  @compute.add_conv((string_eq, 2L, @lists.string_eq_conv), cs)
  @compute.set_skip(cs, t("(COND : (Bool, A, A) -> A)"), Some(1L))
  let eval = @equal.thenc(unfold, @compute.weak_cbv_conv(cs))
  let clz = @lib.coq_string("__builtin_clz")
  for (call, expected) in [
    ("mreg_type(R5)", "Tany64"),
    ("mreg_type(F0)", "Tany64"),
    ("destroyed_by_builtin(EF_memcpy(int_of_num(16), int_of_num(8)))", "[R5, R6, R7, F0]"),
    ("destroyed_by_builtin(EF_builtin(\{clz}, signature_main))", "[R5, R8, R9]"),
    ("indexedmreg_index(R5)", "XH"),
    ("indexedmreg_index(F0)", "XO(XO(XI(XI(XH))))"),
  ] {
    let result = eval(t(call))
    let (lhs, rhs) = @kernel.dest_eq(@kernel.concl(result))
    assert_true(@basics.aconv(lhs, t(call)))
    if !@basics.aconv(rhs, t(expected)) {
      raise Failure(call + " computed " + @common.show(rhs) + ", expected " + expected)
    }
    assert_true(@kernel.hyp(result).is_empty())
  }
}

///|
test "stack slot sizes, alignments, overlap and location map updates compute" {
  @compcert_backend.load()
  let t = @common.tm
  let th = @compcert_backend.thm
  let unfold = @simp.rewrite_conv(@list.List([
    th("locations_typesize"),
    th("typealign"),
    th("archi_align_int64"),
    th("archi_align_float64"),
    th("loc_diff"),
    th("locmap_init"),
    th("locmap_get"),
    th("locmap_set"),
    @ind_types.distinctness("loc"),
    @ind_types.distinctness("mreg"),
  ]))
  let eval = @equal.thenc(unfold, @int.int_compute_conv)
  let value = "Vint(integers_repr(int_of_num(42)))"
  for (call, expected) in [
    ("locations_typesize(Tlong)", "int_of_num(2)"),
    ("typealign(Tany64)", "int_of_num(2)"),
    ("loc_diff(S(Local, int_of_num(0), Tlong), S(Local, int_of_num(1), Tint))", "F"),
    ("loc_diff(S(Local, int_of_num(0), Tlong), S(Local, int_of_num(2), Tint))", "T"),
    ("loc_diff(R(R5), R(R6))", "T"),
    ("locmap_get(R(R5), locmap_set(S(Local, int_of_num(0), Tint), Vundef, locmap_init(\{value})))", value),
  ] {
    let result = eval(t(call))
    let (lhs, rhs) = @kernel.dest_eq(@kernel.concl(result))
    assert_true(@basics.aconv(lhs, t(call)))
    if !@basics.aconv(rhs, t(expected)) {
      raise Failure(call + " computed " + @common.show(rhs) + ", expected " + expected)
    }
    assert_true(@kernel.hyp(result).is_empty())
  }
}

///|
test "RISC-V argument and result locations and tail-call eligibility compute" {
  @compcert_backend.load()
  let t = @common.tm
  let th = @compcert_backend.thm
  let cs = @compute.basic_compset(())
  @compute.add_thms(@list.List([
    th("loc_arguments"),
    th("loc_arguments_rec"),
    th("fixed_arguments"),
    th("int_arg"),
    th("float_arg"),
    th("int_param_regs"),
    th("float_param_regs"),
    th("list_length_z"),
    th("list_length_z_aux"),
    th("list_nth_z"),
    th("align"),
    th("zdiv"),
    th("locations_typesize"),
    th("archi_ptr64"),
    th("proj_sig_args"),
    th("proj_sig_res"),
    th("proj_xtype"),
    th("sig_args"),
    th("sig_res"),
    th("sig_cc"),
    th("cc_default"),
    th("cc_vararg"),
    th("tailcall_is_possible"),
    th("regs_of_rpair"),
    th("regs_of_rpairs"),
    th("loc_result"),
    @pair.thm("LET_DEF"),
    @lists.thm("MAP"),
    @lists.thm("APPEND"),
    @lists.thm("ALL"),
  ]), cs)
  let eval = @equal.top_depth_conv(
    @equal.orelsec(@equal.changed_conv(@int.int_red_conv), compute_redex(cs)),
  )
  let two_ints = "Mksignature([Xint, Xint], Xvoid, cc_default)"
  let one_float = "Mksignature([Xfloat], Xvoid, cc_default)"
  let nine_ints = "Mksignature([Xint, Xint, Xint, Xint, Xint, Xint, Xint, Xint, Xint], Xvoid, cc_default)"
  let int_result = "Mksignature(NIL, Xint, cc_default)"
  // In Coq's RV64 convention the ninth integer has no register left.
  // Its stack offset is align 0 1, and an outgoing slot precludes a tail call.
  for (call, expected) in [
    ("loc_arguments(\{two_ints})", "[One(R(R10)), One(R(R11))]"),
    ("loc_arguments(\{one_float})", "[One(R(F10))]"),
    (
      "loc_arguments(\{nine_ints})",
      "[One(R(R10)), One(R(R11)), One(R(R12)), One(R(R13)), One(R(R14)), One(R(R15)), One(R(R16)), One(R(R17)), One(S(Outgoing, int_of_num(0), Tint))]",
    ),
    ("tailcall_is_possible(\{two_ints})", "T"),
    ("tailcall_is_possible(\{nine_ints})", "F"),
    ("loc_result(\{int_result})", "One(R10)"),
  ] {
    let result = eval(t(call))
    let (lhs, rhs) = @kernel.dest_eq(@kernel.concl(result))
    assert_true(@basics.aconv(lhs, t(call)))
    if !@basics.aconv(rhs, t(expected)) {
      raise Failure(call + " computed " + @common.show(rhs) + ", expected " + expected)
    }
    assert_true(@kernel.hyp(result).is_empty())
  }
}
