///|
test "the theory listing" (t : @test.Test) {
  t.write(listing())
  t.snapshot(filename="theory.md")
}

///|
test "the theory as data" (t : @test.Test) {
  t.write(listing_json())
  t.snapshot(filename="theory.json")
}

///|
test "what each theorem depends on" (t : @test.Test) {
  t.write(dependencies())
  t.snapshot(filename="dependencies.md")
}

///|
test "independently stated source roots and axiom check" {
  load()
  let roots = release_roots()
  assert_eq(roots.length(), 46)
  for name, want in roots {
    assert_true(names().contains(name), msg="missing release theorem " + name)
    let actual = thm(name)
    assert_true(@kernel.hyp(actual).is_empty(), msg="open hyp " + name)
    assert_true(@kernel.frees(@kernel.concl(actual)).is_empty(), msg=name)
    assert_true(@basics.aconv(@kernel.concl(actual), want), msg="mismatch " + name)
  }
  for
    (name, func) in [
      ("source_ptr", source_ptr_func),
      ("output_ptr", output_ptr_func),
      ("end_view", end_view_func),
      ("block_size", block_size_func),
      ("history_size", history_size_func),
      ("history_ptr", history_ptr_func),
      ("add_cl_leaf", add_cl_leaf_func),
      ("end_zlib", end_zlib_func),
      ("end_gzip", end_gzip_func),
      ("begin_frame", begin_frame_func),
      ("trim_lengths", trim_lengths_func),
      ("cl_order_size", cl_order_size_func),
      ("count_symbols", count_symbols_func),
      ("sort_leaves", sort_leaves_func),
      ("rle_encode_lengths", rle_encode_lengths_func),
      ("merge_queues", merge_queues_func),
      ("prepare_header", prepare_header_func),
      ("price_dynamic", price_dynamic_func),
      ("validate_runs", validate_runs_func),
      ("validate_and_assign_codes", validate_and_assign_codes_func),
      ("emit_dynamic_block", emit_dynamic_block_func),
      ("standard_scan", standard_scan_func),
      ("basic_block", basic_block_func),
    ] {
    let code_th = thm("deflate_" + name + "_source_code")
    assert_true(@kernel.hyp(code_th).is_empty(), msg=name + "_code")
    assert_true(
      @basics.aconv(@equal.rhs(@kernel.concl(code_th)), func.code_term()),
      msg=name + "_code_rhs",
    )
    let total_th = thm("deflate_" + name + "_source_total")
    assert_true(@kernel.hyp(total_th).is_empty(), msg=name + "_total")
    assert_true(
      @kernel.frees(@kernel.concl(total_th)).is_empty(),
      msg=name + "_total_frees",
    )
    let clauses = if name == "basic_block" {
      let modes = @basics.conjuncts(@kernel.concl(total_th)).to_array()
      assert_eq(modes.length(), 3, msg="basic_block_modes")
      modes
    } else {
      [@kernel.concl(total_th)]
    }
    for clause in clauses {
      let body = @basics.strip_forall(clause).1
      let conjs = @basics.conjuncts(body).to_array()
      assert_eq(conjs.length(), 3, msg=name + "_conjs")
      assert_eq(
        @logic.head_name(conjs[2]),
        "sl_total_g",
        msg=name + "_sl_total_g",
      )
    }
  }
  for mode in ["store", "fast", "standard"] {
    let t = thm("deflate_basic_block_" + mode + "_source_total")
    assert_true(@kernel.hyp(t).is_empty(), msg="basic_block_" + mode + " hyp")
  }
  @testkit.check_axioms()
}
