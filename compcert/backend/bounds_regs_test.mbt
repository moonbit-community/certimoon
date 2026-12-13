// Closed computations for the callee-save scan. See bounds_regs.mbt.

///|
test "Bounds collects builtin clobbers and saves each register once in index order" {
  @compcert_backend.load()
  let tm = @common.tm
  let th = @compcert_backend.thm
  let clz = "EF_builtin(\{@lib.coq_string("__builtin_clz")}, Mksignature([Xint], Xint, cc_default))"
  let builtin = "Linear_Lbuiltin(\{clz}, [BA(R(R10))], BR(R19))"
  let save = "Linear_Lsetstack(F8, Local, int_of_num(2), Tfloat)"
  let op = "Linear_Lop(Ointconst(word(7)), NIL, R18)"
  let temp = "Linear_Lgetstack(Local, int_of_num(1), Tint, R10)"
  let code = "[\{save}, \{op}, \{builtin}, \{temp}, \{op}, Linear_Lreturn]"
  let f = "Linear_Mkfunction(signature_main, int_of_num(0), \{code})"
  let used = "bounds_record_regs_of_function(\{f})"
  let rules = [
    "bounds_record_regs_of_function", "bounds_record_regs_of_instr", "bounds_record_regs", "bounds_record_reg",
    "bounds_insert_reg", "bounds_defined_by_instr", "linear_fn_code", "fold_left", "params_of_builtin_res",
    "destroyed_by_builtin", "is_callee_save", "indexedmreg_index", "plt", "pos_to_num",
  ].map(th) + [@ind_types.distinctness("mreg"), @lists.thm("MEM")]
  let reduce = @equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(@simp.rewrite_conv(@list.List(rules))), @calc_num.num_red_conv,
  ])))
  // __builtin_clz destroys R5, R8 and R9. R5 and the temporary R10 are
  // caller-saved. The scan includes the source of Lsetstack.
  let scan = @tactics.prove(tm("\{used} == [R8, R9, R18, R19, F8]"), @tactics.conv_tac(reduce))
  let defined = @tactics.prove(tm((
    $|!bounds_defined_by_instr(F8, \{save}) && bounds_defined_by_instr(R5, \{builtin}) &&
    $|bounds_defined_by_instr(R8, \{builtin}) && bounds_defined_by_instr(R19, \{builtin})
  )), @tactics.conv_tac(reduce))
  // The first slot starts at 8 after alignment. Five 8-byte saves end at 48.
  let layout = [scan] + ["bounds_size_callee_save_area_rec", "align", "zdiv", "typesize", "mreg_type", "archi_ptr64"].map(th)
  let size = @equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(@simp.rewrite_conv(@list.List(layout))), @int.int_red_conv, @calc_num.num_red_conv,
  ])))
  let area = @tactics.prove(tm("bounds_size_callee_save_area_rec(\{used}, int_of_num(3)) == int_of_num(48)"),
    @tactics.conv_tac(size))
  for proof in [scan, defined, area] {
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
}
