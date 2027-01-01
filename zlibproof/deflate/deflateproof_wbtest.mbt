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
test "release closure and independently stated roots" {
  load()
  check_closure()
  let roots = release_roots()
  assert_eq(roots.length(),51)
  for name,want in roots {
    assert_true(names().contains(name),msg="missing release theorem "+name)
    let actual = thm(name)
    assert_true(@kernel.hyp(actual).is_empty(),msg="open hyp "+name)
    assert_true(@basics.aconv(@kernel.concl(actual),want),msg="mismatch "+name)
  }
  @testkit.check_axioms()
}

///|
test "Standard lifting rules agree with the independent release contracts" {
  load()
  let roots = release_roots()
  assert_true(@basics.aconv(@kernel.concl(thm("deflate_fast_total")),roots["deflate_fast_total"]))
  let std = @basics.conjuncts(roots["deflate_standard_total"]).to_array()
  for i,entry in ["deflate_raw","zlib_deflate","gzip_deflate"] {
    let lift = thm(entry+"_standard_lift")
    assert_true(@kernel.hyp(lift).is_empty())
    let (needed,total) = @basics.dest_imp(@kernel.concl(lift))
    assert_true(@basics.aconv(needed,std[i]),msg=entry+" Standard branch")
    assert_true(@basics.aconv(total,roots[entry+"_total"]),msg=entry+" all modes")
  }
}

///|
test "Standard instruction proofs include their reduction bounds" {
  load()
  for name in [
    "chain_seed", "chain_extend", "chain_probe", "chain_lazy", "chain_token_step", "chain_tokenize",
    "std_insert", "std_rescale", "std_sizes", "std_ncl", "std_nr",
    "std_cl_order", "std_header_counts", "std_kraft", "std_histogram", "std_slots", "std_packing", "std_slot", "std_reverse",
    "std_btype", "std_append", "std_reservoir", "std_field_drain", "std_output_loop", "std_finish",
    "std_assign", "std_choose", "std_preflight", "std_commit",
  ] {
    for suffix in ["", "_bound"] {
      let key = "enc_" + name + suffix
      assert_true(@kernel.hyp(thm(key)).is_empty(), msg=key)
    }
  }
  @testkit.check_axioms()
}

///|
test "Standard links all native calls and their termination proofs" {
  load()
  for name in ["enc_standard_scan_body","enc_standard_scan_call_term",
    "enc_std_basic_block_body","enc_std_basic_block_call_term","enc_emit_dynamic_block_body","enc_emit_dynamic_block_call_term","enc_codes_body_ok",
    "enc_packet_fields","enc_emission_target","enc_try_send","enc_try_send_bound",
    "dyn_std_try_dynamic_call_term","dyn_std_encode_block_call_term","dyn_std_blocks_call_term",
    "dyn_std_raw_call_term","dyn_std_zlib_call_term","dyn_std_gzip_call_term",
    "enc_std_dynamic_inverse","enc_std_accept","enc_prepare_rfc","enc_cl_order_size_call_term","enc_count_symbols_call_term","enc_sort_leaves_call_term","enc_validate_and_assign_codes_call_term","enc_std_token_prices","enc_std_token_prices_bound","enc_price_dynamic_call_term","enc_prepare_header_call_term","enc_rle_encode_lengths_call_term","enc_merge_queues_call_term",
    "enc_build_huffman_lengths_call_term","enc_std_add_cl_leaf_call_term",
    "enc_std_repeat","enc_std_repeat_bound","enc_run_complete","enc_std_run_loop","enc_std_run_loop_bound",
    "enc_validate_runs_call_term","enc_try_proposal","enc_try_proposal_bound","enc_field_access","enc_alphabets_accepted","enc_try_alphabets","enc_try_alphabets_bound","enc_try_candidate","enc_try_candidate_bound","enc_try_dynamic_link",
    "enc_quote_start","enc_try_quote","enc_try_quote_bound","enc_try_priced","enc_try_priced_bound",
    "enc_std_encode_block_body","enc_std_blocks_body","dyn_module_specs"] {
    assert_true(@kernel.hyp(thm(name)).is_empty(),msg=name)
  }
  @testkit.check_axioms()
}

///|
test "Inline WAT source kernel total-correctness proofs" {
  load()
  let fns = [
    "source_ptr", "output_ptr", "end_view", "block_size", "history_size",
    "history_ptr", "add_cl_leaf", "end_zlib", "end_gzip", "begin_frame",
    "trim_lengths", "cl_order_size", "count_symbols", "sort_leaves",
    "rle_encode_lengths", "merge_queues", "prepare_header", "price_dynamic",
    "validate_runs", "validate_and_assign_codes", "emit_dynamic_block",
    "standard_scan", "basic_block",
  ]
  for fn_name in fns {
    let code_t = thm("deflate_" + fn_name + "_source_code")
    let total_t = thm("deflate_" + fn_name + "_source_total")
    assert_true(@kernel.hyp(code_t).is_empty(), msg=fn_name + " code hyp")
    assert_true(@kernel.hyp(total_t).is_empty(), msg=fn_name + " total hyp")
  }
  for mode in ["store", "fast", "standard"] {
    let t = thm("deflate_basic_block_" + mode + "_source_total")
    assert_true(@kernel.hyp(t).is_empty(), msg="basic_block_" + mode + " hyp")
  }
  @testkit.check_axioms()
}
