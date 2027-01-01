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
test "closed component conclusions match the independent statements" {
  load()
  let proved = names()
  let roots = component_roots()
  assert_eq(roots.length(), 23)
  for name, expected in roots {
    assert_true(proved.contains(name), msg=name)
    let actual = thm(name)
    assert_true(@kernel.hyp(actual).is_empty(), msg=name)
    assert_true(@basics.aconv(@kernel.concl(actual), expected), msg=name)
  }
  @testkit.check_axioms()
}

///|
test "borrowed memory, wrappers and local block traces have closed proofs" {
  load()
  for role in ["read", "write", "copy", "clear", "write16", "write_be"] {
    for ending in ["_body", "_bound"] {
      let name = "se_" + role + ending
      assert_true(@kernel.hyp(thm(name)).is_empty(), msg=name)
    }
  }
  for
    name in [
      "se_init_forward", "se_step_forward", "se_block_raw_forward", "se_std_encode_block_body",
      "se_fast_encode_block_body", "se_encode_block_body", "se_std_plan_append",
      "se_plan_append", "se_slide", "se_run_total", "se_done_idempotent", "se_fast_blocks_payload",
      "se_std_blocks_payload", "se_prefix_init", "se_prefix_slide", "se_prefix_finish",
      "se_buffered_init", "se_buffered_fill", "se_buffered_slide", "se_buffered_sync_empty",
      "se_buffered_sync_block", "se_flushing_finish", "se_buffered_finish",
      "se_buffered_drain", "se_flushing_drain", "se_sealed_drain", "se_live_initial",
      "se_live_observe", "se_validated", "se_step_loop_total", "se_forward_total",
      "se_step_into_run", "se_step_from_entry", "se_roundtrip_from_step",
      "se_sync_roundtrip_from_step", "se_check_layout", "se_step_admitted",
      "se_total_local", "se_packet_final", "se_packet_slide", "se_packet_sync",
      "se_state_open", "se_state_close", "se_reply_ready", "se_branch_slide",
      "se_branch_final", "se_branch_sync", "se_traverse_0", "se_traverse_1",
      "se_traverse_2", "se_traverse_3", "se_traverse_4", "se_traverse_5",
      "se_traverse_6", "se_iteration", "se_step_entry_total",
      "se_step_prologue", "se_resume", "se_begin_cursor", "se_entry_from_iteration",
    ] {
    assert_true(@kernel.hyp(thm(name)).is_empty(), msg=name)
  }
  @testkit.check_axioms()
}

///|
test "streaming call costs are closed over the checked native table" {
  load()
  for
    name in [
      "length", "write16", "copy", "clear", "write_be", "be_cell", "write", "read",
      "report", "crc_slice", "block_raw", "fast_block_raw", "std_block_raw", "init_short",
      "init_reject", "init_raw", "init_raw_dict", "init_zlib", "init_zlib_dict",
      "init_gzip", "step_short", "step_reject", "step_need_input", "step_drained",
      "step_done", "step_need_output", "step_flush_continue", "step_flush_finish",
      "step_fill_raw", "step_fill_zlib", "step_fill_gzip", "emit_store_slide", "emit_store_raw",
      "emit_fast_slide", "emit_fast_raw", "emit_fast_zlib", "emit_fast_gzip", "emit_std_slide",
      "emit_std_raw", "emit_std_zlib", "emit_std_gzip", "emit_store_zlib", "emit_store_gzip",
    ] {
    let t = thm("se_" + name + "_call_term")
    assert_true(@kernel.hyp(t).is_empty(), msg=name)
    let (_, claim) = @basics.strip_forall(@kernel.concl(t))
    let (table, cost) = @basics.dest_imp(claim)
    assert_eq(@logic.head_name(table), "se_natives", msg=name)
    assert_eq(@logic.head_name(cost), "sl_term", msg=name)
  }
  @testkit.check_axioms()
}

///|
test "each release theorem is closed and matches its independent statement" {
  load()
  let goals = release_roots()
  let (tick, native) = @basics.dest_imp(
    @kernel.concl(thm("se_entry_from_iteration")),
  )
  assert_true(@kernel.frees(tick).is_empty())
  assert_true(@basics.aconv(tick, se_tick_obligation()))
  assert_true(@basics.aconv(tick, @kernel.concl(thm("se_iteration"))))
  assert_true(@basics.aconv(native, @kernel.concl(thm("se_step_entry_total"))))
  let (entry, step) = @basics.dest_imp(@kernel.concl(thm("se_step_from_entry")))
  assert_true(@basics.aconv(native, entry))
  assert_true(@kernel.frees(entry).is_empty())
  assert_true(@basics.aconv(entry, se_entry_obligation()))
  assert_true(@basics.aconv(step, goals["deflate_step_total"]))
  let (requires, result) = @basics.dest_imp(
    @kernel.concl(thm("se_roundtrip_from_step")),
  )
  assert_true(@basics.aconv(requires, step))
  assert_true(@basics.aconv(result, goals["stream_encode_roundtrip"]))
  let (sync_req, sync_res) = @basics.dest_imp(
    @kernel.concl(thm("se_sync_roundtrip_from_step")),
  )
  assert_true(@basics.aconv(sync_req, step))
  assert_true(@basics.aconv(sync_res, goals["stream_encode_sync_roundtrip"]))
  assert_eq(goals.length(), 18)
  for
    name in [
      "deflate_init_total", "deflate_step_total", "stream_encode_roundtrip",
      "stream_encode_sync_roundtrip", "se_address_source_code", "se_address_source_total",
      "se_read_source_code", "se_read_source_total", "se_write_source_code",
      "se_write_source_total", "se_write_be_source_code", "se_write_be_source_total",
      "se_clear_source_code", "se_clear_source_total", "se_copy_source_code",
      "se_copy_source_total", "se_write16_source_code", "se_write16_source_total",
    ] {
    assert_true(goals.contains(name), msg=name)
    let proof = thm(name)
    assert_true(@kernel.hyp(proof).is_empty(), msg=name)
    assert_true(@basics.aconv(goals[name], @kernel.concl(proof)), msg=name)
    assert_true(@kernel.frees(goals[name]).is_empty(), msg=name)
    assert_eq(
      @kernel.type_of(goals[name]),
      @kernel.type_of(tm("true")),
      msg=name,
    )
  }
  @testkit.check_axioms()
}

///|
test "all 7 source inline-WAT memory kernels have closed total-correctness theorems" {
  load()
  for
    (name, func) in [
      ("address", address_func),
      ("read", read_func),
      ("write", write_func),
      ("write_be", write_be_func),
      ("clear", clear_func),
      ("copy", copy_func),
      ("write16", write16_func),
    ] {
    let code_th = thm("se_" + name + "_source_code")
    assert_true(@kernel.hyp(code_th).is_empty(), msg=name + "_code")
    assert_true(
      @basics.aconv(@equal.rhs(@kernel.concl(code_th)), func.code_term()),
      msg=name + "_code_rhs",
    )
    let total_th = thm("se_" + name + "_source_total")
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
