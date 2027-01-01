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
test "independent component statements and the release interface" {
  load()
  let seen = names()
  let roots = component_roots()
  assert_eq(roots.length(), 4)
  let targets = release_roots()
  assert_eq(targets.length(), 33)
  for statements in [roots, targets] {
    for name, term in statements {
      assert_true(seen.contains(name), msg=name)
      let proof = thm(name)
      assert_true(@kernel.hyp(proof).is_empty(), msg=name)
      assert_true(@kernel.frees(@kernel.concl(proof)).is_empty(), msg=name)
      assert_true(@basics.aconv(@kernel.concl(proof), term), msg=name)
    }
  }
  let (step, composition) = @basics.dest_imp(
    @kernel.concl(thm("sd_chunk_from_step")),
  )
  assert_true(@basics.aconv(targets["inflate_step_total"], step))
  assert_true(
    @basics.aconv(targets["stream_decode_chunk_invariance"], composition),
  )
  assert_true(
    @basics.aconv(targets["inflate_init_total"], roots["inflate_init_total"]),
  )
  let (need, raw_total) = @basics.dest_imp(
    @kernel.concl(thm("sd_active_from_passes")),
  )
  assert_true(
    @basics.aconv(raw_total, @kernel.concl(thm("sd_raw_body_total"))),
  )
  let (ctx, outer) = @basics.strip_forall(need)
  let (ready, pass) = @basics.dest_imp(outer)
  let (locals, body) = @basics.strip_forall(pass)
  let (point, guard_) = @basics.dest_imp(body)
  let paths = @basics.conjuncts(guard_).to_array()
  assert_eq(paths.length(), 5)
  let parse = @bool.list_mk_forall(
    locals,
    @bool.mk_imp(point, @bool.mk_conj(paths[3], paths[4])),
  )
  let premise = @bool.list_mk_forall(ctx, @bool.mk_imp(ready, parse))
  let parsing = thm("sd_active_from_parsing")
  assert_true(@kernel.hyp(parsing).is_empty())
  assert_true(
    @basics.aconv(@kernel.concl(parsing), @bool.mk_imp(premise, raw_total)),
  )
  let header = @bool.list_mk_forall(locals, @bool.mk_imp(point, paths[4]))
  let remaining = @bool.list_mk_forall(ctx, @bool.mk_imp(ready, header))
  let reduced = thm("sd_active_from_header")
  assert_true(@kernel.hyp(reduced).is_empty())
  assert_true(
    @basics.aconv(@kernel.concl(reduced), @bool.mk_imp(remaining, raw_total)),
  )
  for
    (name, target) in [
      ("sd_header_total", remaining),
      ("sd_raw_body_total", raw_total),
      ("sd_active_raw", tm("sd_active(sd_raw_rep)")),
    ] {
    let proof = thm(name)
    assert_true(@kernel.hyp(proof).is_empty(), msg=name)
    assert_true(@basics.aconv(@kernel.concl(proof), target), msg=name)
  }
  @testkit.check_axioms()
}


///|
test "the extracted bodies and composition rules are closed" {
  load()
  for name in ["length", "read", "put", "width", "copy", "fill"] {
    for suffix in ["_body", "_bound"] {
      let key = "sd_" + name + suffix
      assert_true(@kernel.hyp(thm(key)).is_empty(), msg=key)
    }
  }
  for
    name in [
      "sd_step_forward_total", "sd_init_forward_total", "sd_invoke_total", "sd_call_adequacy",
      "sd_init_native", "sd_init_live", "sd_step_from_native", "sd_step_short_native",
      "sd_schedule_event", "sd_driver_induction", "ring_history_exact", "ring_dictionary",
      "ring_copy_seeded", "dec_field_resume", "dec_huffman_resume", "dec_chunk_invariance",
      "dec_driver_termination", "dec_trace_complete", "dec_trace_reject",
    ] {
    assert_true(@kernel.hyp(thm(name)).is_empty(), msg=name)
  }
  @testkit.check_axioms()
}


///|
test "both step obligations require five non-wrapping payloads and their length cells" {
  load()
  let (lhs, rhs) = @kernel.dest_eq(
    @kernel.concl(@bool.spec_all(thm("sd_call"))),
  )
  let state = parts(lhs)[0]
  assert_true(
    @kernel.vfree_in(state, rhs),
    msg="sd_call must use its supplied live state",
  )
  let (pre, payload) = @basics.dest_imp(@basics.strip_forall(rhs).1)
  let image = @basics.conjuncts(pre)
    .to_array()
    .filter(t => @logic.head_name(t) == "region_image")[0]
  assert_true(
    @kernel.vfree_in(state, parts(image)[0]),
    msg="live state in the initial memory image",
  )
  assert_true(
    @kernel.vfree_in(state, payload),
    msg="live state in the result relation",
  )
  for name in ["sd_controls", "sd_call", "sd_zcall", "sd_gcall"] {
    let body = @basics.strip_forall(@equal.rhs(@kernel.concl(thm(name)))).1
    let guard_ = @basics.conjuncts(@basics.dest_imp(body).0).to_array()
    for
      (ptr, buf) in [
        ("p", "state"),
        ("src", "input"),
        ("dst", "dst0"),
        ("dict", "data"),
        ("table", "crc"),
      ] {
      let p = "val((\{ptr} : Word[32]))"
      let length = "LENGTH((\{buf} : List[Word[8]]))"
      for
        condition in [
          "4 <= \{p}",
          "\{length} < 2147483648",
          "\{p}+\{length} <= 4294967296",
        ] {
        let expected = tm(condition)
        assert_true(
          guard_.iter().any(t => @basics.aconv(t, expected)),
          msg="\{name} requires \{condition}",
        )
      }
    }
  }
}

///|
test "decoder helper calls have closed native proofs and finite bounds" {
  load()
  for
    name in [
      "length", "copy", "fill", "width", "put", "read", "read_at", "put_at", "header_read",
      "cl_order", "copy_entry", "fill_entry", "put_entry", "write_at", "report",
      "publish", "end_block", "advance", "valid", "emit", "emit_entry", "field",
      "symbol", "build", "read_eob", "copy_slice", "copy_slice_entry", "tables",
      "last_width", "expand", "token", "header_tag", "header_stored", "header_counts",
      "header_widths", "header_symbol", "header_repeat",
    ] {
    for suffix in ["_native", "_call_term"] {
      let key = "sd_" + name + suffix
      let proof = thm(key)
      assert_true(@kernel.hyp(proof).is_empty(), msg=key)
      assert_true(@kernel.frees(@kernel.concl(proof)).is_empty(), msg=key)
    }
  }
  for
    key in [
      "sd_command_commit", "sd_command_invalid", "sd_boundary_extend", "sd_boundary_eof",
      "sd_seed_success", "sd_walk_split", "sd_command_credit", "sd_checkpoint_update",
      "sd_checkpoint_residual", "sd_step_rank_bound", "sd_step_rank_decreases", "sd_priority_zero",
      "sd_hcursor_progress", "sd_fcursor_progress", "sd_seeded_start", "sd_absent_dictionary",
      "sd_dict_bounds", "sd_seed_mask", "sd_bulk_copy", "sd_dictionary_residual",
      "sd_resumed_entry", "sd_raw_entry_total", "sd_controls_total", "sd_verdict_correct",
      "sd_screen_correct", "sd_initial_valid", "sd_live_header", "sd_active_gate",
      "sd_module_specs", "sd_rep_live", "sd_history_exact", "sd_history_read", "sd_field_extension",
      "sd_code_extension", "sd_write_view", "sd_state_ranges", "sd_permute_correct",
      "sd_emit_match", "sd_emit_literal", "sd_field_correct", "sd_table_load16",
      "sd_table_store16", "sd_table_load32", "sd_table_store32", "sd_lookup_correct",
      "sd_search_correct", "sd_symbol_correct", "sd_search_invalid", "sd_search_success",
      "sd_accept_decision", "sd_scatter_end", "sd_tables_correct", "sd_join_widths",
      "sd_repeat_correct", "sd_token_length_correct", "sd_token_distance_correct",
      "sd_fixed_sizes", "sd_fixed_widths", "sd_borrowed_inside", "sd_borrowed_ranges",
      "sd_reader_start", "sd_field_entry", "sd_symbol_entry", "sd_symbol_consumed",
      "sd_field_consumed", "sd_publish_image", "sd_publish_residual", "sd_publish_answer",
      "sd_loop_active_total", "sd_pending_choice", "sd_pending_choice_total", "sd_starved_total",
      "sd_literal_decreases", "sd_match_decreases", "sd_stored_decreases", "sd_advance_view",
      "sd_symbol_progress", "sd_symbol_extension", "sd_symbol_decreases", "sd_field_decreases",
      "sd_update_compose", "sd_account_extend", "sd_account_seeded", "sd_account_empty",
      "sd_account_resume", "sd_entry_cases_total", "sd_dispatch_cases_total", "sd_suffix_cases_total",
      "sd_ranked_body_total", "sd_active_from_invariant", "sd_entry_cover", "sd_entry_rank",
      "sd_started_point", "sd_started_resume", "sd_started_fresh", "sd_running_report",
      "sd_running_resume", "sd_running_seed", "sd_stored_history", "sd_stored_command",
      "sd_stored_partial", "sd_stored_commit", "sd_stored_eof", "sd_literal_commit",
      "sd_match_move", "sd_match_command", "sd_match_partial", "sd_match_commit",
      "sd_partial_checkpoint", "sd_account_answer", "sd_account_literal", "sd_account_match",
      "sd_account_match_part", "sd_account_stored_part", "sd_account_stored_block",
      "sd_dispatch_modes", "sd_cover_loop_done", "sd_cover_loop_failed", "sd_cover_stored_full",
      "sd_cover_pending_full", "sd_cover_stored_exhausted", "sd_dispatch_from_passes",
      "sd_cover_suffix", "sd_return_truncated", "sd_point_truncated", "sd_return_wait",
      "sd_return_terminal", "sd_point_decreases", "sd_point_backedge", "sd_stored_rejection",
      "sd_cover_stored_copy_pass", "sd_cover_match_emit_pass", "sd_cover_literal_emit_pass",
      "sd_point_read_header", "sd_point_read_token", "sd_read_checkpoint", "sd_read_account",
      "sd_point_read_saved", "sd_point_read_commit", "sd_point_read_reject", "sd_point_read_done",
      "sd_token_ahead", "sd_token_needs_bit", "sd_read_eof", "sd_search_depth", "sd_eof_header",
      "sd_active_from_passes", "sd_active_from_dispatch", "sd_point_wait", "sd_point_terminal",
      "sd_return_frame", "sd_account_stored_done", "sd_account_output", "sd_account_last",
      "sd_zlib_trailer_step_total", "sd_gzip_trailer_step_total",
      "sd_zlib_body_step_total", "sd_gzip_body_step_total",
      "sd_zlib_header_step_total", "sd_gzip_header_step_total",
      "sd_zlib_from_steps", "sd_gzip_from_steps",
    ] {
    assert_true(@kernel.hyp(thm(key)).is_empty(), msg=key)
    assert_true(@kernel.frees(@kernel.concl(thm(key))).is_empty(), msg=key)
  }
  @testkit.check_axioms()
}


///|
test "active entry, loop passes and exits cover the extracted step instructions" {
  load()
  let body = @basics.dest_list(
    @wasm.code_of_wat(decoder_manifest.functions[19].wat),
  ).to_array()
  let cut = body.search_by(op => @logic.head_name(op) == "Loop").unwrap()
  let entry = @lists.mk_list(
    @list.List(body[:cut].to_owned()),
    @kernel.type_of(tm("Drop")),
  )
  let exit = @lists.mk_list(
    @list.List(body[cut:].to_owned()),
    @kernel.type_of(tm("Drop")),
  )
  let check = (key : String, code : @kernel.Term) => {
    let proof = thm(key)
    assert_true(@kernel.hyp(proof).is_empty(), msg=key)
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty(), msg=key)
    let (module_, triple) = @basics.dest_imp(
      @basics.strip_forall(@kernel.concl(proof)).1,
    )
    assert_eq(@logic.head_name(module_), "sd_natives", msg=key)
    assert_eq(@logic.head_name(triple), "sl_total_g", msg=key)
    assert_true(@basics.aconv(parts(triple)[6], code), msg=key)
    parts(triple)
  }
  ignore(check("sd_raw_entry_total", entry))
  for
    path in [
      "loop_done", "loop_failed", "pending_full", "stored_full", "stored_exhausted",
    ] {
    ignore(check("sd_" + path + "_exit_total", exit))
  }
  let block = parts(body[cut])[1]
  ignore(check("sd_entry_cases_total", entry))
  ignore(check("sd_dispatch_cases_total", block))
  let whole = @basics.strip_forall(@kernel.concl(thm("sd_ranked_body_total"))).1
  let (inv, closed) = @basics.dest_imp(@basics.dest_imp(whole).1)
  assert_eq(@logic.head_name(inv), "sd_pass_invariant")
  assert_eq(@logic.head_name(closed), "sl_total_g")
  assert_true(@basics.aconv(parts(closed)[6], tm("sd_raw_body_code")))
  let goal = @basics.dest_imp(@kernel.concl(thm("sd_active_from_invariant"))).1
  assert_true(@basics.aconv(goal, @kernel.concl(thm("sd_raw_body_total"))))
  let parsers = ["parse_token"] +
    sd_hdr_phases.map(ph => "parse_" + sd_hdr_name(ph))
  let fuel = tm(sd_pass_fuel)
  let dead = tm(@logic.sa_false)
  for path in ["stored_copy", "match_emit", "literal_emit"] + parsers {
    let key = "sd_" + path + "_pass_total"
    let args = check(key, block)
    if path != "parse_token" {
      assert_true(@basics.aconv(args[7], dead), msg=key)
      assert_eq(@logic.head_name(parts(args[8])[0]), "st", msg=key)
    }
    assert_eq(@logic.head_name(args[8]), "CONS", msg=key)
    assert_true(@basics.aconv(args[9], fuel), msg=key)
  }
  for path in parsers {
    let key = "sd_" + path + "_starved_total"
    let args = check(key, block)
    if path != "parse_token" {
      assert_eq(@logic.head_name(args[7]), "st", msg=key)
      assert_true(@kernel.is_var(args[8]), msg=key)
    }
    assert_true(@basics.aconv(args[9], fuel), msg=key)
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


