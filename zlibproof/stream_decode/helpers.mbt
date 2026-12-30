// The leaf contracts retain arbitrary frames. Bulk copy has a separate
// memory-size premise so that a zero-byte seed at the end of memory is
// covered as well.

///|
fn sd_select_rule() -> Unit raise {
  let push = lemma(
    "sd_push",
    "∀ v : List[Value], ∀ l : List[Value], ∀ R : \{rty}, ∀ ys : List[Value], " +
    "∀ vs : List[Value], ∀ lc : List[Value], ∀ gs : List[Value], ∀ ms : Num, ∀ h : \{heap}, " +
    "(∃ xs : List[Value], vs == APPEND(xs,ys) && st(v,l,R,xs,lc,gs,ms,h)) == st(APPEND(v,ys),l,R,vs,lc,gs,ms,h)",
    seq([rw([thm("st")]), @meson.meson_tac(ths([]))]),
  )
  let val_ = (x : String) => "V_num(ConstInt32(\{word(x)}))"
  let select = at("sl_select", [
    "st((v : List[Value]),(l : List[Value]),(R : \{rty}))",
    "(NONE : Option[Valtype])",
    val_("x"),
    val_("y"),
    word("c"),
  ])
  let pick = lemma(
    "sd_pick",
    "∀ x : Word[32], ∀ y : Word[32], ∀ c : Word[32], " +
    "(if c == word(0) { \{val_("y")} } else { \{val_("x")} }) == \{val_("if c == word(0) { y } else { x }")}",
    seq([gen, @class.bool_cases_tac(tm("(c : Word[32]) == word(0)")), rw([])]),
  )
  @logic.record(
    "sd_select",
    @bool.gen_all(@simp.rewrite_rule(ths([push, pick]))(select)),
  )
}

///|
fn cl_order_rules() -> Unit raise {
  let half = "word_jshr(i,word(1))"
  let choice = "if word_and(i,word(1)) == word(0) { word_add(\{half},word(6)) } else { word_sub(word(9),\{half}) }"
  def(
    "sd_permute",
    "sd_permute((i : Word[32])) == (if word_ilt(i,word(3)) { word_add(i,word(16)) } " +
    "else if i == word(3) { word(0) } else { \{choice} })",
  )
  let _ = lemma(
    "sd_permute_correct",
    "∀ k : Num, k < 19 → sd_permute(word(k)) == word(EL(k,cl_order))",
    seq([
      gen,
      @tactics.disch_tac,
      @simp.asm_simp_tac(ths([@equal.gsym(thm("cl_formula_correct"))])),
      @tactics.undisch_tac(tm("(k : Num) < 19")),
      @tactics.spec_tac(tm("(k : Num)"), tm("(k : Num)")),
      @tactics.conv_tac(@calc_num.expand_cases_conv),
      rw([thm("sd_permute"), thm("cl_formula")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
    kind="theorem",
  )
}

///|
fn io_contracts() -> Array[Contract] {
  let addr = "val(word_add((p : Word[32]),(j : Word[32])))"
  let other = "val(word_add((src : Word[32]),(i : Word[32])))"
  let mem = (x : String) => region(["pts(\{addr},\{x})"])
  let old = "(old : \{bs})"
  let data = "(data : \{bs})"
  let k = "val((k : Word[32]))"
  let pair = (s : String) => {
    region(["pts(\{addr},\{s})", "pts(\{other},\{data})"])
  }
  let guarded = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "(\{addr}+\{k} <= ms && \{other}+\{k} <= ms) && (\{pair(old)})(gs,ms,h)"
  let cp = ["p", "j", "src", "i", "k"]
  let fill = ["p", "j", "x", "k"]
  let head = region([sd_len])
  let buf = region(["pts(val((p : Word[32])),(xs : \{bs}))"])
  let fits = "val(p)+LENGTH(xs) <= 4294967296 && val(j)+4 <= LENGTH(xs)"
  let widths = region(["pts(val((p : Word[32])),\{data})"])
  let cell = mem("serialise_i32((old : Word[32]))")
  [
    exact_contract(0, ["p", "len"], [], ["p"], ["len"], head, head),
    exact_contract(
      7,
      cp,
      ["old : " + bs, "data : " + bs],
      cp,
      [],
      guarded,
      pair(data),
      req="LENGTH(old) == \{k} && LENGTH(data) == \{k} && \{addr}+\{k} <= 4294967296 && \{other}+\{k} <= 4294967296",
    ),
    exact_contract(
      8,
      fill,
      ["old : " + bs],
      fill,
      [],
      mem(old),
      mem("REPLICATE(\{k},(word_zx((x : Word[32])) : Word[8]))"),
      req="0 < \{k} && LENGTH(old) == \{k} && \{addr}+\{k} <= 4294967296",
    ),
    exact_contract(
      10,
      ["p", "j"],
      ["data : " + bs],
      ["p", "j"],
      ["word_zx(EL(val(j),data))"],
      widths,
      widths,
      req="val(p)+LENGTH(data) <= 4294967296 && val(j) < LENGTH(data)",
    ),
    exact_contract(
      11,
      ["p", "j", "x", "old"],
      [],
      ["p", "j", "x"],
      [],
      cell,
      mem("serialise_i32((x : Word[32]))"),
    ),
    exact_contract(12, ["p", "j", "old"], [], ["p", "j"], ["old"], cell, cell),
    exact_contract(
      12,
      ["p", "j"],
      ["xs : " + bs],
      ["p", "j"],
      ["word(sd_at(xs,val(j)))"],
      buf,
      buf,
      req=fits,
      name="read_at",
    ),
    exact_contract(
      11,
      ["p", "j", "x"],
      ["xs : " + bs],
      ["p", "j", "x"],
      [],
      buf,
      region([
        "pts(val((p : Word[32])),sd_write((xs : \{bs}),val((j : Word[32])),(x : Word[32])))",
      ]),
      req=fits,
      name="put_at",
    ),
    exact_contract(
      12,
      ["p", "j"],
      ["xs : " + bs],
      ["p", "j"],
      ["word(sd_at(xs,val(j)))"],
      buf,
      buf,
      req="sd_room(p,xs) && val(j)+4 <= 140",
      ensures="sd_room(p,xs)",
      name="header_read",
    ),
    exact_contract(24, ["i"], [], ["i"], ["sd_permute(i)"], "fp", "fp"),
  ]
}

///|
fn io_body(f : Contract) -> @kernel.Thm raise {
  let assoc = @class.taut(tm("((a && b) && c) == (a && b && c)"))
  if f.name == "copy" {
    @logic.record(
      "sd_copy_range",
      @simp.pure_rewrite_rule(ths([assoc]))(thm("st_memory_copy")),
    )
  }
  let cells = if f.name == "header_read" ||
    f.name == "read_at" ||
    f.name == "put_at" {
    ["sd_cell_load", "sd_cell_store"]
  } else {
    []
  }
  let rules = (if f.name == "copy_slice" { ["sd_bulk_copy"] } else { [] }) +
    cells +
    ["sd_select"] +
    @logic.step_rules +
    (if f.index == 7 { ["sd_copy_range"] } else { [] })
  @logic.sym_prove(
    "sd_" + f.name + "_native",
    f.goal(),
    [],
    if f.name == "header_read" {
      [
        seq([
          @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_room")]))),
          @int.asm_arith_tac,
        ]),
      ]
    } else {
      []
    },
    rules~,
    rws=[thm("sd_permute"), thm("wasm_bool_zero")],
    kind="theorem",
  )
}

///|
fn wrapper_body(
  ctx : Calls,
  f : Contract,
  inner : Contract,
) -> @kernel.Thm raise {
  let body = tm(f.goal())
  let a = parts(@basics.strip_forall(body).1)
  let n = decoder_manifest.functions[f.index].params.length()
  let params = f.terms()[:n].to_owned()
  let call = ctx.call(body, inner.name, inner.terms(), params)
  let start = scalar_piece(
    f.name + "_args",
    body,
    a[5],
    ops(f)[:n].to_owned(),
    call.entry(),
  )
  let end_ = scalar_piece(f.name + "_return", body, call.exit_(), [], a[7])
  ctx.finish(f, start.then_(call).then_(end_))
}

///|
fn link_decoder() -> Calls raise {
  def(
    "sd_room",
    "sd_room((p : Word[32]),(xs : \{bs})) == (140 <= LENGTH(xs) && val(p)+LENGTH(xs) <= 4294967296)",
  )
  sd_select_rule()
  cl_order_rules()
  sd_emit_rules()
  sd_ring_machine()
  sd_stored_history()
  sd_match_output()
  sd_literal_output()
  sd_field_rules()
  let field = sd_field_contract()
  let emit_body = sd_emit_contract()
  let emit_entry = { ..emit_body, index: 36, name: roles[36], }
  sd_bulk_rule()
  let bulk = sd_bulk_contract()
  let leaves = io_contracts() + [bulk]
  let targets = [leaves[1], leaves[2], leaves[4]]
  let wrappers = targets.mapi((i, f) => {
    ..f,
    index: 37 + i,
    name: roles[37 + i],
  })
  wrappers.push({ ..bulk, index: 37, name: "copy_slice_entry", })
  targets.push(bulk)
  let report = report_contract()
  let publish = sd_publish_contract()
  let end_ = end_contract()
  let advance = advance_contract()
  let write = { ..leaves[7], index: 39, name: "write_at", }
  let tree = sd_check_tree()
  sd_guard_rules()
  sd_field_bits()
  sd_field_cursor()
  sd_field_result()
  sd_half_rules()
  sd_table_access()
  sd_symbol_rules()
  sd_code_rows()
  sd_lookup_correct()
  sd_huffman_bits()
  sd_search_rows()
  sd_search_induction()
  sd_depth_rules()
  sd_search_observations()
  sd_symbol_result()
  sd_patch_rules()
  sd_frequency()
  sd_tree_prefix()
  sd_initial_state()
  sd_restart_rules()
  sd_seed_store_rules()
  sd_empty_seed()
  sd_dict_rules()
  sd_dict_image()
  sd_step_rank_rules()
  sd_reader_progress()
  sd_reader_entry()
  sd_reader_cut()
  sd_borrowed_ranges()
  sd_tally_rules()
  sd_range_rules()
  sd_range_words()
  sd_place_rules()
  sd_scatter_rules()
  sd_scatter_step()
  sd_scatter_words()
  sd_build_views()
  sd_build_acceptance()
  sd_one_code()
  sd_tables_rule()
  sd_expand_rules()
  sd_repeat_rules()
  let prev = sd_last_contract()
  let expand = sd_expand_contract()
  let builder = sd_build_contract()
  let eob = sd_eob_contract()
  let tables = sd_tables_contract()
  let symbol = sd_symbol_contract()
  sd_guard_check(tree)
  sd_term_pure()
  let valid = sd_valid_contract(tree)
  sd_check_phases(tree)
  sd_gate_rules()
  sd_clear_rules()
  sd_scratch_rules()
  sd_preserve_residual()
  sd_running_rules()
  sd_loop_account()
  sd_output_account()
  sd_emit_account()
  sd_stored_account()
  sd_publish_rules()
  sd_publish_answer()
  sd_account_exit()
  sd_entry_state()
  sd_point_rules()
  sd_stored_rejection()
  sd_eof_header()
  sd_point_exit()
  let (token, path) = sd_token_contract()
  sd_fx_rules()
  def(
    "sd_cl_width_guard",
    "\{sd_cl_limits()} == (\{sd_cl_success()} → (\{sd_cl_ready()}))",
  )
  sd_rle_defs()
  sd_adler_machine_rules()
  sd_frame_word_rules()
  sd_scan_nul_rules()
  sd_gzip_next_rules()
  sd_trailer_math_rules()
  sd_trailer_defs()
  sd_zlib_hdr_defs()
  sd_gzip_hdr_defs()
  let scan_nul = sd_scan_nul_contract()
  let crc_raw = sd_crc32_raw_contract()
  let crc_upd = sd_crc32_contract()
  let adler_upd = sd_adler32_contract()
  let gzip_next = sd_gzip_next_contract()
  let seed_ring = sd_seed_ring_contract()
  let trailer_z = sd_trailer_contract(true)
  let trailer_g = sd_trailer_contract(false)
  let zlib_hdr = sd_zlib_hdr_contract()
  let gzip_hdr = sd_gzip_hdr_contract()
  sd_pass_rules()
  sd_fast_root_rules()
  sd_fast_math_rules()
  let fast_root = sd_fast_root_contract()
  let fast_root_entry = { ..fast_root, index: 26, name: roles[26], }
  let fast_loop = sd_fast_loop_contract()
  let fast_tokens = sd_fast_tokens_contract()
  let headers = sd_hdr_phases.map(sd_header_contract)
  let fs = leaves +
    [
      field, fast_root, fast_root_entry, fast_loop, fast_tokens,
      symbol, builder, eob, tables, emit_body, emit_entry,
    ] +
    wrappers +
    [prev, expand, write, report, publish, end_, advance, token, valid] +
    headers.map(pair => pair.0) +
    [
      scan_nul, crc_raw, crc_upd, adler_upd, gzip_next, seed_ring,
      trailer_z, trailer_g, zlib_hdr, gzip_hdr,
    ]
  let ctx : Calls = { specs: define_table(fs), bounds: {}, }
  let bodies = leaves.map(io_body)
  for i, f in leaves {
    ctx.add(
      f,
      bodies[i],
      @logic.term_of_bound(module_ok(), @bool.spec_all(bodies[i])),
    )
  }
  bodies.push(sd_field_body(ctx, field))
  bodies.push(sd_fast_root_body(ctx, fast_root))
  bodies.push(sd_fast_root_entry_body(ctx, fast_root_entry, fast_root))
  bodies.push(sd_fast_loop_body(ctx, fast_loop))
  bodies.push(sd_fast_tokens_body(ctx, fast_tokens, fast_loop))
  bodies.push(sd_symbol_body(ctx, symbol))
  bodies.push(sd_build_body(ctx, builder))
  let eob_proof = sd_eob_body(eob)
  ctx.add(
    eob,
    eob_proof,
    @logic.term_of_bound(module_ok(), @bool.spec_all(eob_proof)),
  )
  bodies.push(eob_proof)
  bodies.push(sd_tables_body(ctx, tables))
  bodies.push(sd_emit_body(ctx, emit_body))
  bodies.push(wrapper_body(ctx, emit_entry, emit_body))
  for i, f in wrappers {
    bodies.push(wrapper_body(ctx, f, targets[i]))
  }
  let prev_proof = sd_last_body(prev)
  ctx.add(
    prev,
    prev_proof,
    @logic.term_of_bound(module_ok(), @bool.spec_all(prev_proof)),
  )
  bodies.push(prev_proof)
  bodies.push(sd_expand_body(ctx, expand))
  bodies.push(wrapper_body(ctx, write, leaves[7]))
  bodies.push(report_body(ctx, report))
  bodies.push(sd_publish_body(ctx, publish))
  bodies.push(end_body(ctx, end_))
  bodies.push(advance_body(ctx, advance))
  bodies.push(sd_token_body(ctx, token, path))
  bodies.push(valid_body(ctx, valid, tree))
  for i, pair in headers {
    bodies.push(sd_header_body(ctx, pair.0, pair.1, sd_hdr_phases[i]))
  }
  bodies.push(sd_scan_nul_body(ctx, scan_nul))
  bodies.push(sd_crc32_raw_body(ctx, crc_raw))
  bodies.push(sd_crc32_wrapper_body(ctx, crc_upd))
  bodies.push(sd_adler32_body(ctx, adler_upd))
  bodies.push(sd_gzip_next_body(ctx, gzip_next))
  bodies.push(sd_seed_ring_body(ctx, seed_ring))
  bodies.push(sd_trailer_body(ctx, trailer_z, true))
  bodies.push(sd_trailer_body(ctx, trailer_g, false))
  bodies.push(sd_zlib_hdr_body(ctx, zlib_hdr))
  bodies.push(sd_gzip_hdr_body(ctx, gzip_hdr))
  ctx.close(link_table(fs, bodies))
  section("Raw body entry and loop passes")
  sd_raw_entry(ctx)
  let suffix = sd_starved_total(ctx)
  sd_terminal_pass(ctx, true)
  sd_terminal_pass(ctx, false)
  let pass = sd_pass_active(ctx)
  let choice = sd_copy_choice(ctx)
  sd_back_pressure(ctx, pass, choice, false)
  sd_back_pressure(ctx, pass, choice, true)
  sd_stored_exhausted(pass, suffix)
  section("Continuing passes")
  sd_parse_rank_rules()
  sd_min_rules()
  sd_pass_bound_rules()
  sd_output_rank()
  sd_advance_rules()
  sd_output_path(ctx, false, true)
  sd_output_path(ctx, false, false)
  sd_output_path(ctx, true, false)
  sd_token_fast_pass(ctx, fast_tokens, token)
  for i, pair in headers {
    sd_parse_pass(ctx, pair.0, sd_hdr_phases[i])
  }
  sd_join_passes()
  sd_active_loop()
  sd_family_rules()
  sd_point_backedge()
  sd_ranked_call()
  sd_cover_entries()
  sd_ranked_entry()
  sd_return_frame()
  sd_dispatch_bounds()
  sd_dispatch_modes()
  sd_exit_return()
  sd_cover_stop("loop_done", "word(10)", "word(0)")
  sd_cover_stop("loop_failed", "word(11)", "word(4294967295)")
  sd_cover_stop("pending_full", "r10", "word(2)")
  sd_cover_stop("stored_full", "r10", "word(2)")
  sd_cover_suffix()
  sd_cover_stop("stored_exhausted", "r10", "word(1)")
  sd_select_passes()
  sd_active_from_passes()
  ctx
}
