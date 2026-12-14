// Closed RV64 layout checks for CompCert v3.18. See stacklayout.mbt.

///|
fn stacklayout_rules() -> Array[@kernel.Thm] raise {
  bounds_rules() + [
    "stacklayout_make_env", "fe_size", "fe_ofs_link", "fe_ofs_retaddr", "fe_ofs_callee_save",
    "fe_ofs_local", "fe_stack_data", "fe_used_callee_save", "fe_ofs_arg", "bounds_size_callee_save_area",
    "bounds_size_callee_save_area_rec", "align", "zdiv", "archi_ptr64", "typesize", "mreg_type",
    "indexedmreg_index", "plt", "pos_to_num",
  ].map(@compcert_backend.thm) + [@ind_types.distinctness("mreg"), @lists.thm("MEM")]
}

///|
fn stacklayout_check(
  f : String, frame : String, before : Array[(Int, Int)], after : Array[(Int, Int)],
) -> Unit raise {
  let tm = @common.tm
  let th = @compcert_backend.thm
  let b = tm("bounds_function_bounds(\{f})")
  let reduce = @equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(@simp.rewrite_conv(@list.List(stacklayout_rules() + [th("size_chunk_Mptr")]))),
    @int.int_red_conv, @calc_num.num_red_conv,
  ])))
  let computed = @tactics.prove(tm("stacklayout_make_env(bounds_function_bounds(\{f})) == \{frame}"),
    @tactics.conv_tac(reduce))
  let split = @bool.spec(b, th("stacklayout_frame_env_separated"))
  let concrete = @equal.conv_rule(reduce, @simp.rewrite_rule(@list.List([computed]))(split))
  let pred = (ranges : Array[(Int, Int)]) => {
    let mut p = "p"
    for i = ranges.length() - 1; i >= 0; i = i - 1 {
      let (start, end_) = ranges[i]
      p = "sepconj(sep_range(sp, int_of_num(\{start}), int_of_num(\{end_})), \{p})"
    }
    "m_pred(\{p}, m)"
  }
  let expected = tm("∀ sp : Positive, ∀ m : Mem, ∀ p : Massert, \{pred(before)} → \{pred(after)}")
  assert_true(@basics.aconv(@kernel.concl(concrete), expected))
  for result in [computed, concrete] {
    assert_true(@kernel.hyp(result).is_empty())
    assert_true(@kernel.frees(@kernel.concl(result)).is_empty())
  }
}

///|
test "Stacklayout pads outgoing words and mixed local slots around integer and float saves" {
  @compcert_backend.load()
  let code = (
    #|[Linear_Lsetstack(F8, Local, int_of_num(2), Tfloat),
    #| Linear_Lgetstack(Local, int_of_num(4), Tint, R10),
    #| Linear_Lsetstack(R18, Outgoing, int_of_num(2), Tint),
    #| Linear_Lreturn]
  )
  // 12 outgoing bytes round up to 16. Link and return address take
  // 16 bytes. Two saved registers take 16 more. Locals end at 68,
  // data starts at 72, and the last of the 13 bytes is at offset 84.
  stacklayout_check("Linear_Mkfunction(signature_main, int_of_num(13), \{code})", (
    #|Mk_frame_env(int_of_num(96), int_of_num(16), int_of_num(24), int_of_num(48),
    #|  int_of_num(32), int_of_num(72), [R18, F8])
  ), [(0, 72), (85, 96)], [(48, 68), (0, 12), (16, 24), (24, 32), (32, 48)])
}

///|
test "Stacklayout reserves just the link and return address when all variable regions are empty" {
  @compcert_backend.load()
  stacklayout_check("Linear_Mkfunction(signature_main, int_of_num(0), [Linear_Lreturn])", (
    #|Mk_frame_env(int_of_num(16), int_of_num(0), int_of_num(8), int_of_num(16),
    #|  int_of_num(16), int_of_num(16), NIL)
  ), [(0, 16), (16, 16)], [(16, 16), (0, 0), (0, 8), (8, 16), (16, 16)])
}
