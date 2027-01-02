///|
test "instruction and theorem listing" (t : @test.Test) {
  t.write(listing())
  t.snapshot(filename="theory.md")
}

///|
test "machine-readable theory" (t : @test.Test) {
  t.write(listing_json())
  t.snapshot(filename="theory.json")
}

///|
test "proof dependencies" (t : @test.Test) {
  t.write(dependencies())
  t.snapshot(filename="dependencies.md")
}

///|
test "independent release interface for all 28 source inline-WAT roots" {
  load()
  let seen = names()
  let targets = release_roots()
  assert_eq(targets.length(), 28)
  for name, term in targets {
    assert_true(seen.contains(name), msg=name)
    let proof = thm(name)
    assert_true(@kernel.hyp(proof).is_empty(), msg=name)
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty(), msg=name)
    assert_true(@basics.aconv(@kernel.concl(proof), term), msg=name)
  }
  @testkit.check_axioms()
}

///|
test "ring-buffer, bit-field, Huffman, and fast-table specs and lemmas are closed" {
  load()
  for
    key in [
      "sd_history_exact", "sd_history_read", "sd_write_view",
      "sd_emit_match", "sd_emit_literal", "sd_field_correct",
      "sd_table_load16", "sd_table_store16", "sd_table_load32",
      "sd_table_store32", "sd_lookup_correct", "sd_search_correct",
      "sd_symbol_correct", "sd_search_invalid", "sd_search_success",
      "sd_accept_decision", "sd_scatter_end", "sd_scan_nul_bound",
      "sd_root_zero", "sd_root_write", "sd_fast_trace_progress",
      "sd_fast_step_command",
    ] {
    let proof = thm(key)
    assert_true(@kernel.hyp(proof).is_empty(), msg=key)
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty(), msg=key)
  }
  @testkit.check_axioms()
}

///|
test "all 14 source inline-WAT kernels have closed total-correctness theorems" {
  load()
  for
    (name, func) in [
      ("inflate_init", inflate_init_func),
      ("read", read_func),
      ("put", put_func),
      ("width", width_func),
      ("byte_at", byte_at_func),
      ("scan_nul", scan_nul_func),
      ("fill", fill_func),
      ("copy", copy_func),
      ("emit", emit_func),
      ("field", field_func),
      ("build", build_func),
      ("symbol", symbol_func),
      ("fast_root", fast_root_func),
      ("fast_loop", fast_loop_func),
    ] {
    let code_th = thm("sd_" + name + "_source_code")
    assert_true(@kernel.hyp(code_th).is_empty(), msg=name + "_code")
    assert_true(
      @basics.aconv(@equal.rhs(@kernel.concl(code_th)), func.code_term()),
      msg=name + "_code_rhs",
    )
    let total_th = thm("sd_" + name + "_source_total")
    assert_true(@kernel.hyp(total_th).is_empty(), msg=name + "_total")
    assert_true(
      @kernel.frees(@kernel.concl(total_th)).is_empty(),
      msg=name + "_total_frees",
    )
    let body = @basics.strip_forall(@kernel.concl(total_th)).1
    let conjs = @basics.conjuncts(body).to_array()
    assert_eq(conjs.length(), 3, msg=name + "_conjs")
    assert_eq(@logic.head_name(conjs[2]), "sl_total_g", msg=name + "_sl_total_g")
  }
  @testkit.check_axioms()
}
