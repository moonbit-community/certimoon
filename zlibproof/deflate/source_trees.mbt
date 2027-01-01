// Total-correctness proofs for the `#hol.wat` kernels in
// `zlib.wasm/raw/deflate/trees.wasm.mbt` (`trim_lengths`, `cl_order_size`,
// `count_symbols`, `sort_leaves`, `rle_encode_lengths`, `merge_queues`).

///|
fn src_block_loop_ops(blk_op : @kernel.Term) -> Array[@kernel.Term] raise {
  let blk_body = @basics.dest_list(@kernel.rand(blk_op)).to_array()
  @basics.dest_list(@kernel.rand(blk_body[0])).to_array()
}

///|
fn src_if_then_ops(if_op : @kernel.Term) -> Array[@kernel.Term] raise {
  @basics.dest_list(@basics.strip_comb(if_op).1.to_array()[1]).to_array()
}

///|
fn prove_trim_lengths_source() -> Unit raise {
  let s = src_state_vars()
  let lens = src_word_var("lens")
  let slots = src_words_var("slots")
  let lower = src_num_var("lower")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let rp = src_assertion("rp")
  let i = src_num_var("i")
  let r = src_num_var("r")
  let domain_vars = [lens, slots, lower, fp]
  let zeros = src_zeros_term(0)
  let ctx = s.args() + domain_vars + [args, i, r]
  let req = @quote.elab_term(
    @quote.q(
      "LENGTH(slots) <= 286 && lower <= LENGTH(slots) && val(lens)+4*LENGTH(slots) <= 4294967296",
    ),
    ctx~,
  )
  let mem = @quote.elab_term(
    @quote.q("star(arr(val(lens),slots),fp(gs,ms),h)"),
    ctx~,
  )
  let pre = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @basics.mk_eq(s.lc, @proofutil.app("APPEND", [args, zeros])),
      @quote.elab_term(
        @quote.q(
          "args == [V_num(ConstInt32(lens)),V_num(ConstInt32(word(LENGTH(slots)))),V_num(ConstInt32(word(lower)))]",
        ),
        ctx~,
      ),
      req,
      mem,
    ]),
  )
  let post = s.bind(
    @bool.mk_exists(
      i,
      src_conjs([
        @quote.elab_term(@quote.q("vs == [V_num(ConstInt32(word(i)))]"), ctx~),
        @quote.elab_term(@quote.q("lower <= i && i <= LENGTH(slots)"), ctx~),
        mem,
      ]),
    ),
  )
  let lc_i = [
    lens,
    @quote.elab_term(@quote.q("(word(i) : Word[32])"), ctx~),
    @quote.elab_term(@quote.q("(word(lower) : Word[32])"), ctx~),
  ]
  let state = (extra : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        @bool.mk_exists(
          i,
          src_conjs([
            req,
            @quote.elab_term(
              @quote.q("lower <= i && i <= LENGTH(slots)"),
              ctx~,
            ),
            extra,
            @basics.mk_eq(s.lc, @proofutil.values_term(lc_i)),
            mem,
          ]),
        ),
      ]),
    )
  }
  let ready = state(@quote.elab_term(@quote.q("true")))
  let at_r = state(@quote.elab_term(@quote.q("i == r"), ctx~))
  let dec = state(@quote.elab_term(@quote.q("i < r"), ctx~))
  let test_tac = seq([
    both([thm("wasm_bool_zero"), thm("val_ule")]),
    val_words_tac(),
  ])
  let down = seq([
    test_tac,
    src_get_fact_tm("enc_sub", [r, @proofutil.nat(1)]),
    @tactics.pop_assum(t => both([t])),
    val_words_tac(),
  ])
  let bail = seq([src_exs_term([r]), arw([])])
  let read = seq([down, calc(), arw([]), @int.asm_arith_tac])
  let step = seq([
    down,
    src_exs_term([@quote.elab_term(@quote.q("r - 1"), ctx~)]),
    arw([]),
    @int.asm_arith_tac,
  ])
  let ops = @basics.dest_list(trim_lengths_func.code_term()).to_array()
  let body = src_block_loop_ops(ops[0])
  let iter = src_fragment(
    "src_trim_body",
    domain_vars + [rp, r],
    rp,
    at_r,
    body,
    ready,
    [dec, ready, rp],
    [
      bail,
      read,
      bail,
      step,
    ],
  )
  let project = seq([
    strip(),
    arw([]),
    src_exs_term([i]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([@int.asm_arith_tac, seq([src_exs_term([i]), arw([])])]),
    ),
  ])
  let blk = iter
    .src_ranked("src_trim_loop", r, @proofutil.nat(286), ready, project, project)
    .src_block()
  let end_ = src_fragment(
    "src_trim_result",
    domain_vars + [rp],
    rp,
    ready,
    ops[1:].to_owned(),
    post,
    [rp],
    [seq([src_exs_term([i]), arw([])])],
  )
  let frag = blk
    .src_then(end_)
    .src_pre(
      pre,
      seq([
        strip(),
        arw([@lists.thm("APPEND_NIL")]),
        src_exs_term([
          @quote.elab_term(@quote.q("LENGTH(slots)"), ctx~),
        ]),
        arw([@arith.thm("LE_REFL")]),
      ]),
    )
  close_source_total(
    "deflate_trim_lengths_source",
    trim_lengths_func,
    zeros,
    pre,
    post,
    domain_vars,
    args,
    frag,
    code_doc="Inline trim_lengths from zlib.wasm/raw/deflate/trees.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="trim_lengths scans backward from LENGTH(slots) down to lower, returning an active alphabet prefix count in [lower, LENGTH(slots)] without mutating memory.",
  )
}

///|
fn prove_cl_order_size_source() -> Unit raise {
  let s = src_state_vars()
  let base = src_word_var("base")
  let scratch0 = src_words_var("scratch0")
  let scratch = src_words_var("scratch")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let rp = src_assertion("rp")
  let i = src_num_var("i")
  let r = src_num_var("r")
  let sv = src_word_var("sv")
  let domain_vars = [base, scratch0, fp]
  let zeros = src_zeros_term(2)
  let ctx = s.args() + domain_vars + [args, scratch, i, r, sv]
  let req = @quote.elab_term(
    @quote.q("val(base)+32768 <= 4294967296 && LENGTH(scratch0) == 8192"),
    ctx~,
  )
  let mem0 = @quote.elab_term(
    @quote.q("star(arr(val(base),scratch0),fp(gs,ms),h)"),
    ctx~,
  )
  let mem = @quote.elab_term(
    @quote.q("star(arr(val(base),scratch),fp(gs,ms),h)"),
    ctx~,
  )
  let pre = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @basics.mk_eq(s.lc, @proofutil.app("APPEND", [args, zeros])),
      @quote.elab_term(@quote.q("args == [V_num(ConstInt32(base))]"), ctx~),
      req,
      mem0,
    ]),
  )
  let inv_facts = @quote.elab_term(
    @quote.q(
      "LENGTH(scratch) == 8192 && HD(scratch) == HD(scratch0) && enc_cl_ordered(scratch)",
    ),
    ctx~,
  )
  let post = s.bind(
    src_exs(
      [i, scratch],
      src_conjs([
        @quote.elab_term(@quote.q("vs == [V_num(ConstInt32(word(i)))]"), ctx~),
        @quote.elab_term(@quote.q("4 <= i && i <= 19"), ctx~),
        inv_facts,
        mem,
      ]),
    ),
  )
  let state = (extra : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [i, scratch, sv],
          src_conjs([
            req,
            @quote.elab_term(@quote.q("4 <= i && i <= 19"), ctx~),
            extra,
            @basics.mk_eq(
              s.lc,
              @proofutil.values_term([
                base,
                @quote.elab_term(@quote.q("(word(i) : Word[32])"), ctx~),
                sv,
              ]),
            ),
            inv_facts,
            mem,
          ]),
        ),
      ]),
    )
  }
  let ready = state(@quote.elab_term(@quote.q("true")))
  let at_r = state(@quote.elab_term(@quote.q("i == r"), ctx~))
  let dec = state(@quote.elab_term(@quote.q("i < r"), ctx~))
  let test_tac = seq([
    both([thm("wasm_bool_zero"), thm("val_ule")]),
    val_words_tac(),
  ])
  let bail = seq([src_exs_term([r, scratch]), arw([])])
  let byte_vc = seq([test_tac, calc(), arw([]), @int.asm_arith_tac])
  let lookup_vc = seq([
    test_tac,
    calc(),
    arw([]),
    @tactics.assume_tac(
      @proofutil.at_q(
        "enc_byte_index",
        [@quote.q("EL(r+15,words_bytes(scratch))")],
        ctx~,
      ),
    ),
    @int.asm_arith_tac,
  ])
  let step_vc = seq([
    test_tac,
    src_get_fact_tm("enc_sub", [r, @proofutil.nat(1)]),
    src_exs_term([
      @quote.elab_term(@quote.q("r - 1"), ctx~),
      scratch,
    ]),
    arw([]),
    @int.asm_arith_tac,
  ])
  let ops = @basics.dest_list(cl_order_size_func.code_term()).to_array()
  let body = src_block_loop_ops(ops[17])
  let iter = src_fragment(
    "src_order_body",
    domain_vars + [rp, r],
    rp,
    at_r,
    body,
    ready,
    [dec, ready, rp],
    [
      bail,
      byte_vc,
      lookup_vc,
      bail,
      step_vc,
    ],
    rules=["enc_order_byte"] + @logic.step_rules,
  )
  let project = seq([
    strip(),
    arw([]),
    src_exs_term([i]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([src_exs_term([i, scratch, sv]), arw([])]),
      ]),
    ),
  ])
  let blk = iter
    .src_ranked("src_order_loop", r, @proofutil.nat(19), ready, project, project)
    .src_block()
  let zero_w = @proofutil.word32(@proofutil.nat(0))
  let initial = s.join([base, zero_w, zero_w], req, mem0)
  let store_vc = seq([
    calc(),
    arw([thm("enc_update_length")]),
    @int.asm_arith_tac,
  ])
  let updated = @quote.elab_term(
    @quote.q(
      "list_update(list_update(list_update(list_update(list_update(scratch0,4,word(1184016)),5,word(101254920)),6,word(67831050)),7,word(34407180)),8,word(983310))",
    ),
    ctx~,
  )
  let init_vc = seq([
    src_exs_term([@proofutil.nat(19), updated, zero_w]),
    calc(),
    asimp([
      thm("enc_order_written"),
      thm("enc_update_length"),
      thm("enc_scratch_saved"),
      @logic.arith_q(@quote.q("0 < 4")),
      @logic.arith_q(@quote.q("0 < 5")),
      @logic.arith_q(@quote.q("0 < 6")),
      @logic.arith_q(@quote.q("0 < 7")),
      @logic.arith_q(@quote.q("0 < 8")),
    ]),
  ])
  let start = src_fragment(
    "src_order_begin",
    domain_vars + [rp],
    rp,
    initial,
    ops[:17].to_owned(),
    ready,
    [rp],
    Array::make(5, store_vc) + [init_vc],
    rules=["enc_scratch_store"] + @logic.step_rules,
  )
  let end_ = src_fragment(
    "src_order_end",
    domain_vars + [rp],
    rp,
    ready,
    ops[18:].to_owned(),
    post,
    [rp],
    [seq([src_exs_term([i, scratch]), arw([])])],
  )
  let frag = start
    .src_then(blk)
    .src_then(end_)
    .src_pre(pre, seq([strip(), arw([@lists.thm("APPEND")])]))
  close_source_total(
    "deflate_cl_order_size_source",
    cl_order_size_func,
    zeros,
    pre,
    post,
    domain_vars,
    args,
    frag,
    code_doc="Inline cl_order_size from zlib.wasm/raw/deflate/trees.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="cl_order_size writes the RFC 1951 code-length permutation into scratch[4..8], preserves scratch[0], and returns the trimmed HCLEN count in [4, 19].",
  )
}

///|
fn src_freq_witness(base : @kernel.Term) -> @tactics.Tactic raise {
  let target = @proofutil.app("val", [base])
  g => {
    for (_, a) in g.0 {
      let t = @kernel.concl(a)
      if @logic.head_name(t) == "star" {
        let arr = @basics.find_term(
          x => {
            @logic.args_of(x, "arr", 2) is Some(_) &&
            @basics.aconv(@kernel.rand(@kernel.rator(x)), target)
          },
          t,
        )
        return @tactics.exists_tac(@kernel.rand(arr))(g)
      }
    }
    raise Failure("missing source histogram array")
  }
}

///|
fn prove_count_symbols_source() -> Unit raise {
  let s = src_state_vars()
  let tp = src_word_var("tp")
  let size = src_num_var("size")
  let base = src_word_var("base")
  let tape = src_words_var("tape")
  let frontws = src_words_var("frontws")
  let bins = src_words_var("bins")
  let endws = src_words_var("endws")
  let scratch = src_words_var("scratch")
  let flagw = src_word_var("flagw")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let i = src_num_var("i")
  let r = src_num_var("r")
  let t3 = src_word_var("t3")
  let t4 = src_word_var("t4")
  let t5 = src_word_var("t5")
  let t6 = src_word_var("t6")
  let domain_vars = [tp, size, base, tape, frontws, bins, endws, fp]
  let zeros = src_zeros_term(4)
  let ctx = s.args() +
    domain_vars +
    [args, scratch, flagw, i, r, t3, t4, t5, t6]
  let req = @quote.elab_term(
    @quote.q(
      "val(base)+32768 <= 4294967296 && LENGTH(tape) == 32768 && val(tp)+131072 <= 4294967296 && size <= 32768",
    ),
    ctx~,
  )
  let split_req = @quote.elab_term(
    @quote.q(
      "LENGTH(frontws) == 16 && LENGTH(bins) == 340 && LENGTH(endws) == 7836",
    ),
    ctx~,
  )
  let mem_init = @quote.elab_term(
    @quote.q(
      "star(arr(val(base),APPEND(frontws,APPEND(bins,endws))),star(arr(val(tp),tape),fp(gs,ms)),h)",
    ),
    ctx~,
  )
  let mem_scr = @quote.elab_term(
    @quote.q("star(arr(val(base),scratch),star(arr(val(tp),tape),fp(gs,ms)),h)"),
    ctx~,
  )
  let pre = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @basics.mk_eq(s.lc, @proofutil.app("APPEND", [args, zeros])),
      @quote.elab_term(
        @quote.q(
          "args == [V_num(ConstInt32(tp)),V_num(ConstInt32(word(size))),V_num(ConstInt32(base))]",
        ),
        ctx~,
      ),
      @bool.mk_conj(req, split_req),
      mem_init,
    ]),
  )
  let post = s.bind(
    src_exs(
      [flagw, scratch],
      src_conjs([
        @quote.elab_term(@quote.q("vs == [V_num(ConstInt32(flagw))]"), ctx~),
        @quote.elab_term(
          @quote.q("LENGTH(scratch) == 8192 && HD(scratch) == HD(frontws)"),
          ctx~,
        ),
        mem_scr,
      ]),
    ),
  )
  let regs_i = [
    @quote.elab_term(@quote.q("word_add(tp,word(4*i))"), ctx~),
    @quote.elab_term(@quote.q("(word(size-i) : Word[32])"), ctx~),
    base,
    t3,
    t4,
    t5,
    t6,
  ]
  let inv_scr = @quote.elab_term(
    @quote.q("LENGTH(scratch) == 8192 && HD(scratch) == HD(frontws)"),
    ctx~,
  )
  let state = (extra : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [i, scratch, t3, t4, t5, t6],
          src_conjs([
            req,
            @quote.elab_term(@quote.q("i <= size"), ctx~),
            extra,
            @basics.mk_eq(s.lc, @proofutil.values_term(regs_i)),
            inv_scr,
            mem_scr,
          ]),
        ),
      ]),
    )
  }
  let ready = state(@quote.elab_term(@quote.q("true")))
  let at_r = state(@quote.elab_term(@quote.q("size - i == r"), ctx~))
  let dec = state(@quote.elab_term(@quote.q("size - i < r"), ctx~))
  let mid1 = state(
    @quote.elab_term(
      @quote.q("size - i == r && i < size && val(t4) < 286"),
      ctx~,
    ),
  )
  let mid2 = state(
    @quote.elab_term(@quote.q("size - i == r && i < size"), ctx~),
  )
  let mid2_dist = state(
    @quote.elab_term(
      @quote.q("size - i == r && i < size && val(t4) < 30"),
      ctx~,
    ),
  )
  let w = @words.thm
  let open_tac = seq([
    both([
      thm("wasm_bool_zero"),
      thm("val_uge"),
      thm("val_ugt"),
      @equal.gsym(w("VAL_EQ")),
      @logic.arith_q(@quote.q("∀ x : Num, ∀ y : Num, (x >= y) == !(x < y)")),
      @logic.arith_q(@quote.q("∀ x : Num, ∀ y : Num, (x > y) == (y < x)")),
    ]),
    val_words_tac(),
    both([]),
  ])
  let saved_ths = [
    @logic.arith_q(@quote.q("∀ j : Num, 0 < j+16")),
    @logic.arith_q(@quote.q("∀ j : Num, 0 < j+304")),
  ]
  let zero_w = @proofutil.word32(@proofutil.nat(0))
  let keep_vc = seq([
    src_freq_witness(base),
    calc(),
    asimp([thm("enc_update_length"), thm("enc_scratch_saved")] + saved_ths),
    @int.asm_arith_tac,
  ])
  let leave_vc = seq([
    src_return_value(),
    src_exs_term([@proofutil.values_term([zero_w])]),
    arw([]),
    src_exs_term([zero_w]),
    keep_vc,
  ])
  let limit_vc = seq([
    calc(),
    arw([thm("enc_update_length")]),
    @int.asm_arith_tac,
  ])
  let hit_vc = seq([
    src_exs_term([i]),
    src_freq_witness(base),
    calc(),
    asimp([thm("enc_update_length"), thm("enc_scratch_saved")] + saved_ths),
    open_tac,
    @int.asm_arith_tac,
  ])
  let exit_loop_vc = seq([
    open_tac,
    src_exs_term([i, scratch]),
    arw([]),
    val_words_tac(),
    @int.asm_arith_tac,
  ])
  let ops = @basics.dest_list(count_symbols_func.code_term()).to_array()
  let body = src_block_loop_ops(ops[9])
  let bvars = domain_vars + [r]
  let labels = [dec, ready, post]
  // Cut 1: body[:14] (BrIf(1) on rem==0, load token->t3, mask->t4, If(t4>=286, return 0))
  let b0 = src_fragment(
    "src_symbols_b0",
    bvars,
    post,
    at_r,
    body[:14].to_owned(),
    mid1,
    labels,
    [
      exit_loop_vc,
      seq([open_tac, @int.asm_arith_tac]),
      leave_vc,
      hit_vc,
    ],
    rules=["src_freq_token"] + @logic.step_rules,
  )
  // Inside body[29] (`If(t4 > 256, dist_ops, [])`), dist_ops has `If(t4 >= 30, return 0)` at dist_ops[7]
  let dist_ops = src_if_then_ops(body[29])
  let d0 = src_fragment(
    "src_symbols_d0",
    bvars,
    post,
    mid2,
    dist_ops[:10].to_owned(),
    mid2_dist,
    [mid2] + labels,
    [leave_vc, hit_vc],
  )
  let d1 = src_fragment(
    "src_symbols_d1",
    bvars,
    post,
    mid2_dist,
    dist_ops[10:].to_owned(),
    mid2,
    [mid2] + labels,
    [limit_vc, limit_vc, hit_vc],
  )
  let dist_then = d0.src_then(d1)
  // Build `body[14:29]` (increment lit freq + compute `t4 > 256`) then `src_guarded_if`
  let exact_mid2_fn = (lc_ws : Array[@kernel.Term]) => {
    s.exact_st(
      lc_ws,
      src_conjs([
        req,
        @quote.elab_term(@quote.q("i <= size && size - i == r && i < size"), ctx~),
        inv_scr,
      ]),
      mem_scr,
    )
  }
  let explicit_bvars = bvars + [i, scratch, t3, t4, t5, t6]
  let p_mid1_exp = s.join(
    regs_i,
    src_conjs([
      req,
      @quote.elab_term(
        @quote.q("i <= size && size - i == r && i < size && val(t4) < 286"),
        ctx~,
      ),
      inv_scr,
    ]),
    mem_scr,
  )
  let p5_new = @quote.elab_term(
    @quote.q("word_add(base,word_jshl(t4,word(2)))"),
    ctx~,
  )
  let scr_lit = @quote.elab_term(
    @quote.q(
      "list_update(scratch,val(t4)+16,word_add(EL(val(t4)+16,scratch),word(1)))",
    ),
    ctx~,
  )
  let regs_after_lit = [
    regs_i[0],
    regs_i[1],
    base,
    t3,
    t4,
    p5_new,
    t6,
  ]
  let mem_scr_lit = @quote.elab_term(
    @quote.q(
      "star(arr(val(base),list_update(scratch,val(t4)+16,word_add(EL(val(t4)+16,scratch),word(1)))),star(arr(val(tp),tape),fp(gs,ms)),h)",
    ),
    ctx=[s.gs, s.ms, s.h, base, scratch, t4, tp, tape, fp],
  )
  let test_gt256 = @quote.elab_term(
    @quote.q("wasm_bool(word_ugt(t4,word(256)))"),
    ctx=[t4],
  )
  let inv_scr_lit = @quote.elab_term(
    @quote.q(
      "LENGTH(list_update(scratch,val(t4)+16,word_add(EL(val(t4)+16,scratch),word(1)))) == 8192 && HD(list_update(scratch,val(t4)+16,word_add(EL(val(t4)+16,scratch),word(1)))) == HD(frontws)",
    ),
    ctx=[scratch, t4, frontws],
  )
  let cut_lit = s.join_stack(
    [test_gt256],
    regs_after_lit,
    src_conjs([
      req,
      @quote.elab_term(@quote.q("i <= size && size - i == r && i < size"), ctx~),
      inv_scr_lit,
    ]),
    mem_scr_lit,
  )
  let b1_lit = src_fragment(
    "src_symbols_b1_lit",
    explicit_bvars,
    post,
    p_mid1_exp,
    body[14:29].to_owned(),
    cut_lit,
    labels,
    [
      limit_vc,
      limit_vc,
      seq([
        calc(),
        asimp([thm("enc_update_length"), thm("enc_scratch_saved")] + saved_ths),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let exact_st_lit = exact_mid2_fn(regs_after_lit)
  let exact_st_lit = @kernel.vsubst(
    @list.List([(scr_lit, scratch)]),
    exact_st_lit,
  )
  let enter_dist = seq([
    rw([thm("st")]),
    strip(),
    src_exs_term([i, scr_lit, t3, t4, p5_new, t6]),
    arw([]),
  ])
  let dist_if = src_guarded_if(
    dist_then,
    dist_then.src_skip(),
    exact_st_lit,
    test_gt256,
    enter_dist,
    enter_dist,
  )
  let b1 = b1_lit
    .src_then(
      dist_if.src_pre(
        cut_lit,
        seq([rw([thm("st"), @lists.thm("APPEND")]), strip(), arw([])]),
      ),
    )
    .src_hide([i, scratch, t3, t4, t5, t6])
    .src_pre(
      mid1,
      seq([
        strip(),
        src_exs_term([i, scratch, t3, t4, t5, t6]),
        arw([]),
      ]),
    )
  let step_vc = seq([
    src_get_fact_tm("enc_sub", [r, @proofutil.nat(1)]),
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q("4*(i+1) == 4*i+4 && size - (i+1) == r - 1"),
        ctx~,
      ),
      @int.asm_arith_tac,
    ),
    @logic.split_conjs(),
    src_exs_term([
      @quote.elab_term(@quote.q("i + 1"), ctx~),
      scratch,
    ]),
    arw([@equal.gsym(w("WORD_ADD_ASSOC")), @equal.gsym(w("WORD_ADD"))]),
    @int.asm_arith_tac,
  ])
  let b2 = src_fragment(
    "src_symbols_b2",
    bvars,
    post,
    mid2,
    body[30:].to_owned(),
    ready,
    labels,
    [
      step_vc,
    ],
  )
  let iter = b0.src_then(b1).src_then(b2)
  let project = seq([
    strip(),
    arw([]),
    src_exs_term([@quote.elab_term(@quote.q("size - i"), ctx~)]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([src_exs_term([i, scratch, t3, t4, t5, t6]), arw([])]),
      ]),
    ),
  ])
  let blk = iter
    .src_ranked("src_symbols_loop", r, size, ready, project, project)
    .src_block()
  let initial = s.join(
    [
      tp,
      @quote.elab_term(@quote.q("(word(size) : Word[32])"), ctx~),
      base,
      zero_w,
      zero_w,
      zero_w,
      zero_w,
    ],
    @bool.mk_conj(req, split_req),
    mem_init,
  )
  let lens = [
    @lists.thm("LENGTH_REPLICATE"),
    @lists.thm("LENGTH_APPEND"),
    thm("enc_update_length"),
  ]
  let access_vc = seq([arw(lens), calc(), arw([]), @int.asm_arith_tac])
  let enter_vc = seq([
    src_exs_term([@proofutil.nat(0)]),
    src_freq_witness(base),
    calc(),
    asimp(
      lens +
      [
        thm("enc_scratch_saved"),
        thm("enc_freq_first"),
        @logic.arith_q(@quote.q("0 < 272")),
        @arith.thm("SUB_0"),
        w("WORD_ADD_0"),
      ],
    ),
    calc(),
    arw([]),
    @int.asm_arith_tac,
  ])
  let init_frag = src_fragment(
    "src_symbols_clear",
    domain_vars,
    post,
    initial,
    ops[:9].to_owned(),
    ready,
    [post],
    [access_vc, enter_vc],
    rules=["src_freq_clear", "enc_scratch_store"] + @logic.step_rules,
  )
  let one_vc = seq([
    src_exs_term([i]),
    src_freq_witness(base),
    calc(),
    asimp(
      lens +
      [thm("enc_scratch_saved"), @logic.arith_q(@quote.q("0 < 304"))],
    ),
  ])
  let tail_if = src_fragment(
    "src_symbols_match_pad",
    domain_vars,
    post,
    ready,
    ops[10:13].to_owned(),
    ready,
    [post],
    [access_vc, one_vc, one_vc],
    rules=["enc_scratch_store"] + @logic.step_rules,
  )
  let tail_ret = src_fragment(
    "src_symbols_ret",
    domain_vars,
    post,
    ready,
    ops[13:].to_owned(),
    post,
    [post],
    [seq([src_freq_witness(base), arw([])])],
  )
  let frag = init_frag
    .src_then(blk)
    .src_then(tail_if)
    .src_then(tail_ret)
    .src_pre(pre, seq([strip(), arw([@lists.thm("APPEND")])]))
  close_source_total(
    "deflate_count_symbols_source",
    count_symbols_func,
    zeros,
    pre,
    post,
    domain_vars,
    args,
    frag,
    code_doc="Inline count_symbols from zlib.wasm/raw/deflate/trees.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="count_symbols zeroes the literal/length and distance histograms, validates symbol ranges across the token tape, seeds EOB and an empty-distance fallback, and preserves scratch[0].",
  )
}

///|
fn prove_sort_leaves_source() -> Unit raise {
  let s = src_state_vars()
  let freq = src_word_var("freq")
  let size = src_num_var("size")
  let queue = src_word_var("queue")
  let scale = src_word_var("scale")
  let weights0 = src_words_var("weights0")
  let heads0 = src_words_var("heads0")
  let weights = src_words_var("weights")
  let slots = src_words_var("slots")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let rp = src_assertion("rp")
  let i = src_num_var("i")
  let j = src_num_var("j")
  let e = src_num_var("e")
  let r = src_num_var("r")
  let z = src_num_var("z")
  let v5 = src_word_var("v5")
  let v7 = src_word_var("v7")
  let v8 = src_word_var("v8")
  let domain_vars = [freq, size, queue, scale, weights0, heads0, fp]
  let zeros = src_zeros_term(5)
  let ctx = s.args() +
    domain_vars +
    [args, rp, weights, slots, i, j, e, r, z, v5, v7, v8]
  let bounds = @quote.elab_term(
    @quote.q(
      "0 < size && size <= 286 && val(freq)+4*size <= 4294967296 && val(queue)+1144 <= 4294967296",
    ),
    ctx~,
  )
  let mem0 = @quote.elab_term(
    @quote.q(
      "star(arr(val(freq),weights0),star(arr(val(queue),heads0),fp(gs,ms)),h)",
    ),
    ctx~,
  )
  let mem = @quote.elab_term(
    @quote.q(
      "star(arr(val(freq),weights),star(arr(val(queue),slots),fp(gs,ms)),h)",
    ),
    ctx~,
  )
  let pre = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @basics.mk_eq(s.lc, @proofutil.app("APPEND", [args, zeros])),
      @quote.elab_term(
        @quote.q(
          "args == [V_num(ConstInt32(freq)),V_num(ConstInt32(word(size))),V_num(ConstInt32(queue)),V_num(ConstInt32(scale))]",
        ),
        ctx~,
      ),
      src_conjs([
        bounds,
        @quote.elab_term(
          @quote.q("LENGTH(weights0) == size && LENGTH(heads0) == 286"),
          ctx~,
        ),
      ]),
      mem0,
    ]),
  )
  let post = s.bind(
    src_exs(
      [e, weights, slots],
      src_conjs([
        @quote.elab_term(@quote.q("vs == [V_num(ConstInt32(word(4*e)))]"), ctx~),
        @quote.elab_term(
          @quote.q(
            "e <= size && LENGTH(weights) == size && LENGTH(slots) == 286",
          ),
          ctx~,
        ),
        mem,
      ]),
    ),
  )
  // Source locals in sort_leaves:
  // 0: $f (freq + 4*i), 1: $n (size), 2: $q (queue), 3: $scale,
  // 4: $i (word(i)), 5: $j, 6: $end (word(4*e)), 7: $x, 8: $y
  let lc_regs = (j_tm : @kernel.Term, x_tm : @kernel.Term, y_tm : @kernel.Term) => {
    [
      @quote.elab_term(@quote.q("word_add(freq,word(4*i))"), ctx~),
      @quote.elab_term(@quote.q("(word(size) : Word[32])"), ctx~),
      queue,
      scale,
      @quote.elab_term(@quote.q("(word(i) : Word[32])"), ctx~),
      j_tm,
      @quote.elab_term(@quote.q("(word(4*e) : Word[32])"), ctx~),
      x_tm,
      y_tm,
    ]
  }
  let base_facts = (i_cond : @kernel.Term, e_cond : @kernel.Term, extra : @kernel.Term) => {
    src_conjs([
      bounds,
      i_cond,
      extra,
      e_cond,
      @quote.elab_term(
        @quote.q("LENGTH(weights) == size && LENGTH(slots) == 286"),
        ctx~,
      ),
    ])
  }
  let leaf_state = (i_cond : @kernel.Term, extra : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [i, e, weights, slots, v5, v7, v8],
          src_conjs([
            @basics.mk_eq(s.lc, @proofutil.values_term(lc_regs(v5, v7, v8))),
            base_facts(
              i_cond,
              @quote.elab_term(@quote.q("e <= i"), ctx~),
              extra,
            ),
            mem,
          ]),
        ),
      ]),
    )
  }
  let leaf_join = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [e, weights, slots, v5, v7, v8],
        src_conjs([
          @basics.mk_eq(s.lc, @proofutil.values_term(lc_regs(v5, v7, v8))),
          base_facts(
            @quote.elab_term(@quote.q("i < size"), ctx~),
            @quote.elab_term(@quote.q("e <= i + 1"), ctx~),
            @quote.elab_term(@quote.q("size - i == r"), ctx~),
          ),
          mem,
        ]),
      ),
    ]),
  )
  let ops = @basics.dest_list(sort_leaves_func.code_term()).to_array()
  let outer = @basics.dest_list(@kernel.rand(ops[0])).to_array()
  let active = src_if_then_ops(outer[4])
  let ins_ops = src_block_loop_ops(active[10])
  let dec_outer = leaf_state(
    @quote.elab_term(@quote.q("i < size"), ctx~),
    @quote.elab_term(@quote.q("size - i < r"), ctx~),
  )
  // Inner insertion loop invariant (fixed i, e, weights, v7):
  let ins_state = (extra : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [j, slots, v8],
          src_conjs([
            base_facts(
              @quote.elab_term(@quote.q("i < size"), ctx~),
              @quote.elab_term(@quote.q("e <= i"), ctx~),
              @quote.elab_term(@quote.q("size - i == r && j < 286"), ctx~),
            ),
            extra,
            @basics.mk_eq(
              s.lc,
              @proofutil.values_term(
                lc_regs(@quote.elab_term(@quote.q("(word(4*j) : Word[32])"), ctx~), v7, v8),
              ),
            ),
            mem,
          ]),
        ),
      ]),
    )
  }
  let ins_ready = ins_state(@quote.elab_term(@quote.q("true")))
  let ins_at_z = ins_state(@quote.elab_term(@quote.q("j == z"), ctx~))
  let ins_dec = ins_state(@quote.elab_term(@quote.q("j < z"), ctx~))
  let w = @words.thm
  let ins_test = seq([
    both([thm("wasm_bool_zero"), @equal.gsym(w("VAL_EQ"))]),
    val_words_tac(),
  ])
  let ins_bound = seq([ins_test, arw([]), @int.asm_arith_tac])
  let ins_bail = seq([src_exs_term([z, slots]), arw([])])
  let ins_step = seq([
    ins_test,
    src_get_fact_q("enc_sub", [@quote.q("4*z"), @quote.q("4")], ctx~),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("4*(z-1) == 4*z-4"), ctx~),
      @int.asm_arith_tac,
    ),
    src_exs_term([
      @quote.elab_term(@quote.q("z - 1"), ctx~),
      @quote.elab_term(@quote.q("list_update(slots,z,EL(z-1,slots))"), ctx~),
    ]),
    arw([thm("enc_update_length")]),
    @int.asm_arith_tac,
  ])
  let inner_vars = domain_vars + [rp, r, i, e, weights, v7]
  let ins_iter = src_fragment(
    "src_insert_body",
    inner_vars + [z],
    rp,
    ins_at_z,
    ins_ops,
    ins_ready,
    [ins_dec, ins_ready, leaf_join, dec_outer, rp],
    [
      ins_bail,
      ins_bound,
      ins_bail,
      ins_bound,
      ins_step,
    ],
    rules=["src_queue_load_1", "src_queue_store_1"] + @logic.step_rules,
  )
  let ins_proj = seq([
    strip(),
    arw([]),
    src_exs_term([j]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([src_exs_term([j, slots, v8]), arw([])]),
      ]),
    ),
  ])
  let ins_blk = ins_iter
    .src_ranked(
      "src_insert_loop",
      z,
      @proofutil.nat(286),
      ins_ready,
      ins_proj,
      ins_proj,
    )
    .src_block()
  let place_done = seq([
    src_exs_term([
      @quote.elab_term(@quote.q("e + 1"), ctx~),
      weights,
      @quote.elab_term(@quote.q("list_update(slots,j,v7)"), ctx~),
    ]),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("4*(e+1) == 4*e+4"), ctx~),
      @int.asm_arith_tac,
    ),
    arw([@equal.gsym(w("WORD_ADD")), thm("enc_update_length")]),
    @int.asm_arith_tac,
  ])
  let place = src_fragment(
    "src_place_leaf",
    inner_vars,
    rp,
    ins_ready,
    active[11:].to_owned(),
    leaf_join,
    [leaf_join, dec_outer, rp],
    [seq([arw([]), @int.asm_arith_tac]), place_done],
    rules=["src_queue_store_1"] + @logic.step_rules,
  )
  let insert_and_place = ins_blk
    .src_then(place)
    .src_hide([weights, v7])
  let leaf_key = @quote.elab_term(@quote.q("EL(i,weights)"), ctx~)
  let facts_r = base_facts(
    @quote.elab_term(@quote.q("i < size"), ctx~),
    @quote.elab_term(@quote.q("e <= i"), ctx~),
    @quote.elab_term(@quote.q("size - i == r"), ctx~),
  )
  let live_before = s.join(lc_regs(v5, leaf_key, v8), facts_r, mem)
  let scaled_state = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [weights, v7],
        src_conjs([
          @basics.mk_eq(s.lc, @proofutil.values_term(lc_regs(v5, v7, v8))),
          facts_r,
          mem,
        ]),
      ),
    ]),
  )
  let staged_state = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [weights, v7],
        src_conjs([
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term(
              lc_regs(@quote.elab_term(@quote.q("(word(4*e) : Word[32])"), ctx~), v7, v8),
            ),
          ),
          facts_r,
          mem,
        ]),
      ),
    ]),
  )
  let live_vars = domain_vars + [rp, r, i, e, weights, slots, v5, v7, v8]
  let scaled_val = @quote.elab_term(
    @quote.q("word_jushr(word_add(EL(i,weights),word(1)),word(1))"),
    ctx~,
  )
  let scale_frag = src_fragment(
    "src_leaf_scale",
    live_vars,
    rp,
    live_before,
    active[:2].to_owned(),
    scaled_state,
    [leaf_join, dec_outer, rp],
    [
      seq([
        src_exs_term([
          @quote.elab_term(
            @quote.q("list_update(weights,i,word_jushr(word_add(EL(i,weights),word(1)),word(1)))"),
            ctx~,
          ),
          scaled_val,
        ]),
        arw([thm("enc_update_length")]),
      ]),
      seq([src_exs_term([weights, leaf_key]), arw([])]),
    ],
    rules=["src_leaf_store"] + @logic.step_rules,
  )
  let pack_frag = src_fragment(
    "src_leaf_pack",
    domain_vars + [rp, r, i, e, slots, v5, v8],
    rp,
    scaled_state,
    active[2:10].to_owned(),
    staged_state,
    [leaf_join, dec_outer, rp],
    [
      seq([
        src_exs_term([
          weights,
          @quote.elab_term(
            @quote.q("word_or(word_jshl(v7,word(9)),word(i))"),
            ctx~,
          ),
        ]),
        arw([]),
      ]),
    ],
  )
  let yes_branch = scale_frag
    .src_then(pack_frag)
    .src_then(
      insert_and_place.src_pre(
        staged_state,
        seq([
          strip(),
          src_exs_term([weights, v7, e, slots, v8]),
          arw([]),
          @int.asm_arith_tac,
        ]),
      ),
    )
  let exact_key_st = s.exact_st(lc_regs(v5, leaf_key, v8), facts_r, mem)
  let enter_yes = seq([rw([thm("st")]), strip(), arw([])])
  let skip_no = seq([
    enter_yes,
    src_exs_term([e, weights, slots, v5, leaf_key, v8]),
    arw([]),
    @int.asm_arith_tac,
  ])
  let choose = src_guarded_if(
    yes_branch,
    yes_branch.src_skip(),
    exact_key_st,
    leaf_key,
    enter_yes,
    skip_no,
  )
  let load_pre = s.join(lc_regs(v5, v7, v8), facts_r, mem)
  let load_cut = s.join_stack([leaf_key], lc_regs(v5, leaf_key, v8), facts_r, mem)
  let load_frag = src_fragment(
    "src_leaf_load_key",
    live_vars,
    rp,
    load_pre,
    outer[:4].to_owned(),
    load_cut,
    [dec_outer, rp],
    [arw([])],
    rules=["src_leaf_load"] + @logic.step_rules,
  )
  let bump_vc = seq([
    both([
      thm("wasm_bool_zero"),
      thm("val_ult"),
      @equal.gsym(w("WORD_ADD_ASSOC")),
      @equal.gsym(w("WORD_ADD")),
    ]),
    val_words_tac(),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("4*(i+1) == 4*i+4"), ctx~),
      @int.asm_arith_tac,
    ),
    src_exs_term([
      @quote.elab_term(@quote.q("i + 1"), ctx~),
      e,
      weights,
      slots,
    ]),
    arw([]),
    @int.asm_arith_tac,
  ])
  let done_loop = leaf_state(
    @quote.elab_term(@quote.q("i <= size && size <= i"), ctx~),
    @quote.elab_term(@quote.q("true")),
  )
  let adv_frag = src_fragment(
    "src_leaf_next",
    domain_vars + [rp, r, i],
    rp,
    leaf_join,
    outer[5:].to_owned(),
    done_loop,
    [dec_outer, rp],
    [
      bump_vc,
      bump_vc,
    ],
  )
  let loop_body = load_frag
    .src_then(
      choose.src_pre(
        load_cut,
        seq([rw([thm("st"), @lists.thm("APPEND")]), strip(), arw([])]),
      ),
    )
    .src_then(adv_frag)
    .src_hide([i, e, weights, slots, v5, v7, v8])
  let ready_outer = leaf_state(
    @quote.elab_term(@quote.q("i < size"), ctx~),
    @quote.elab_term(@quote.q("true")),
  )
  let outer_proj = seq([
    strip(),
    arw([]),
    src_exs_term([@quote.elab_term(@quote.q("size - i"), ctx~)]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([
          src_exs_term([i, e, weights, slots, v5, v7, v8]),
          arw([]),
        ]),
      ]),
    ),
  ])
  let run = loop_body.src_ranked(
    "src_leaves_loop",
    r,
    size,
    ready_outer,
    outer_proj,
    outer_proj,
  )
  let end_frag = src_fragment(
    "src_leaves_end",
    domain_vars + [rp],
    rp,
    done_loop,
    ops[1:].to_owned(),
    post,
    [rp],
    [
      seq([
        src_exs_term([e, weights, slots]),
        arw([]),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let zero_w = @proofutil.word32(@proofutil.nat(0))
  let enter_outer = seq([
    strip(),
    arw([@lists.thm("APPEND")]),
    src_exs_term([
      @proofutil.nat(0),
      @proofutil.nat(0),
      weights0,
      heads0,
      zero_w,
      zero_w,
      zero_w,
    ]),
    calc(),
    arw([w("WORD_ADD_0"), @arith.thm("LE_REFL")]),
  ])
  let frag = run.src_then(end_frag).src_pre(pre, enter_outer)
  close_source_total(
    "deflate_sort_leaves_source",
    sort_leaves_func,
    zeros,
    pre,
    post,
    domain_vars,
    args,
    frag,
    code_doc="Inline sort_leaves from zlib.wasm/raw/deflate/trees.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="sort_leaves optionally rescales active symbol weights and insertion-sorts packed (weight, symbol) leaves into the private leaf queue, returning the byte count 4*e <= 4*size.",
  )
}

///|
fn prove_rle_encode_lengths_source() -> Unit raise {
  let s = src_state_vars()
  let base = src_word_var("base")
  let nl = src_num_var("nl")
  let nd = src_num_var("nd")
  let scratch0 = src_words_var("scratch0")
  let scratch = src_words_var("scratch")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let rp = src_assertion("rp")
  let i = src_num_var("i")
  let j = src_num_var("j")
  let c = src_num_var("c")
  let r = src_num_var("r")
  let z = src_num_var("z")
  let v6 = src_word_var("v6")
  let v7 = src_word_var("v7")
  let v8 = src_word_var("v8")
  let v9 = src_word_var("v9")
  let v10 = src_word_var("v10")
  let v11 = src_word_var("v11")
  let sym = src_word_var("sym")
  let extra = src_word_var("extra")
  let domain_vars = [base, nl, nd, scratch0, fp]
  let zeros = src_zeros_term(9)
  let ctx = s.args() +
    domain_vars +
    [args, rp, scratch, i, j, c, r, z, v6, v7, v8, v9, v10, v11, sym, extra]
  let req = @quote.elab_term(
    @quote.q(
      "val(base)+32768 <= 4294967296 && LENGTH(scratch0) == 8192 && 257 <= nl && nl <= 286 && 1 <= nd && nd <= 30",
    ),
    ctx~,
  )
  let mem0 = @quote.elab_term(
    @quote.q("star(arr(val(base),scratch0),fp(gs,ms),h)"),
    ctx~,
  )
  let mem = @quote.elab_term(
    @quote.q("star(arr(val(base),scratch),fp(gs,ms),h)"),
    ctx~,
  )
  let pre = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @basics.mk_eq(s.lc, @proofutil.app("APPEND", [args, zeros])),
      @quote.elab_term(
        @quote.q(
          "args == [V_num(ConstInt32(base)),V_num(ConstInt32(word(nl))),V_num(ConstInt32(word(nd)))]",
        ),
        ctx~,
      ),
      req,
      mem0,
    ]),
  )
  let saved = @quote.elab_term(
    @quote.q("LENGTH(scratch) == 8192 && HD(scratch) == HD(scratch0)"),
    ctx~,
  )
  let post = s.bind(
    src_exs(
      [c, scratch],
      src_conjs([
        @quote.elab_term(@quote.q("vs == [V_num(ConstInt32(word(c)))]"), ctx~),
        @quote.elab_term(@quote.q("c <= nl + nd"), ctx~),
        saved,
        mem,
      ]),
    ),
  )
  // Source locals in rle_encode_lengths:
  // 0: $a (base), 1: $nl, 2: $nd,
  // 3: $p (base + 6656 + 4*i), 4: $n ((nl+nd) - i), 5: $cnt (c),
  // 6: $r, 7: $s, 8: $x, 9: $prev, 10: $len, 11: $f
  let lc_regs = (
    r_tm : @kernel.Term,
    s_tm : @kernel.Term,
    x_tm : @kernel.Term,
    prev_tm : @kernel.Term,
    len_tm : @kernel.Term,
    f_tm : @kernel.Term,
  ) => {
    [
      base,
      @quote.elab_term(@quote.q("(word(nl) : Word[32])"), ctx~),
      @quote.elab_term(@quote.q("(word(nd) : Word[32])"), ctx~),
      @quote.elab_term(@quote.q("word_add(base,word(6656+4*i))"), ctx~),
      @quote.elab_term(@quote.q("(word((nl+nd)-i) : Word[32])"), ctx~),
      @quote.elab_term(@quote.q("(word(c) : Word[32])"), ctx~),
      r_tm,
      s_tm,
      x_tm,
      prev_tm,
      len_tm,
      f_tm,
    ]
  }
  let rle_state = (cond : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [i, c, scratch, v6, v7, v8, v9, v10, v11],
          src_conjs([
            req,
            saved,
            @quote.elab_term(@quote.q("c <= i"), ctx~),
            cond,
            @basics.mk_eq(
              s.lc,
              @proofutil.values_term(lc_regs(v6, v7, v8, v9, v10, v11)),
            ),
            mem,
          ]),
        ),
      ]),
    )
  }
  let rle_start = rle_state(@quote.elab_term(@quote.q("i < nl + nd"), ctx~))
  let rle_dec = rle_state(
    @quote.elab_term(@quote.q("i < nl + nd && (nl + nd) - i < r"), ctx~),
  )
  let rle_done = rle_state(
    @quote.elab_term(@quote.q("i <= nl + nd && nl + nd <= i"), ctx~),
  )
  let width_tm = @quote.elab_term(@quote.q("EL(1664+i,scratch)"), ctx~)
  let live_facts = src_conjs([
    req,
    saved,
    @quote.elab_term(
      @quote.q(
        "c <= i && i < nl + nd && (nl + nd) - i == r && val(EL(1664+i,scratch)) <= 15",
      ),
      ctx~,
    ),
  ])
  let zero_w = @proofutil.word32(@proofutil.nat(0))
  let one_w = @proofutil.word32(@proofutil.nat(1))
  let ops = @basics.dest_list(rle_encode_lengths_func.code_term()).to_array()
  let outer = @basics.dest_list(@kernel.rand(ops[30])).to_array()
  let active = src_if_then_ops(outer[19])
  let same_ops = src_block_loop_ops(active[0])
  let loop_vars = domain_vars + [r, i, c, scratch, v9, v11]
  // Inner $same loop:
  let rle_rep = (cond : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        @bool.mk_exists(
          j,
          src_conjs([
            live_facts,
            @quote.elab_term(@quote.q("1 <= j && j <= (nl + nd) - i"), ctx~),
            cond,
            @basics.mk_eq(
              s.lc,
              @proofutil.values_term(
                lc_regs(
                  @quote.elab_term(@quote.q("(word(j) : Word[32])"), ctx~),
                  width_tm,
                  zero_w,
                  v9,
                  width_tm,
                  v11,
                ),
              ),
            ),
            mem,
          ]),
        ),
      ]),
    )
  }
  let same_ready = rle_rep(@quote.elab_term(@quote.q("true")))
  let same_at_z = rle_rep(
    @quote.elab_term(@quote.q("((nl + nd) - i) - j == z"), ctx~),
  )
  let same_dec = rle_rep(
    @quote.elab_term(@quote.q("((nl + nd) - i) - j < z"), ctx~),
  )
  let stop_vc = seq([src_exs_term([j]), arw([]), @int.asm_arith_tac])
  let check_vc = seq([
    both([
      thm("wasm_bool_zero"),
      thm("val_uge"),
      @logic.arith_q(@quote.q("∀ a : Num, ∀ b : Num, (a >= b) == !(a < b)")),
    ]),
    val_words_tac(),
    both([]),
  ])
  let w = @words.thm
  let next_same_vc = seq([
    check_vc,
    src_exs_term([@quote.elab_term(@quote.q("j + 1"), ctx~)]),
    arw([@equal.gsym(w("WORD_ADD"))]),
    @int.asm_arith_tac,
  ])
  let look_vc = seq([check_vc, arw([]), @int.asm_arith_tac])
  let rle_piece = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [j, sym, extra],
        src_conjs([
          live_facts,
          @quote.elab_term(
            @quote.q("1 <= j && j <= (nl + nd) - i && val(sym) <= 18"),
            ctx~,
          ),
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term(
              lc_regs(
                @quote.elab_term(@quote.q("(word(j) : Word[32])"), ctx~),
                sym,
                extra,
                v9,
                width_tm,
                v11,
              ),
            ),
          ),
          mem,
        ]),
      ),
    ]),
  )
  let same_iter = src_fragment(
    "src_same_body",
    loop_vars + [z],
    post,
    same_at_z,
    same_ops,
    same_ready,
    [same_dec, same_ready, rle_piece, rle_dec, post],
    [
      stop_vc,
      stop_vc,
      look_vc,
      stop_vc,
      next_same_vc,
    ],
    rules=["src_run_lookahead", "enc_select"] + @logic.step_rules,
  )
  let same_proj = seq([
    strip(),
    arw([]),
    src_exs_term([
      @quote.elab_term(@quote.q("((nl + nd) - i) - j"), ctx~),
    ]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([src_exs_term([j]), arw([]), @int.asm_arith_tac]),
      ]),
    ),
  ])
  let same_blk = same_iter
    .src_ranked(
      "src_same_loop",
      z,
      @proofutil.nat(316),
      same_ready,
      same_proj,
      same_proj,
    )
    .src_block()
  let narrow_vc = seq([
    src_exs_term([@proofutil.nat(1)]),
    val_words_tac(),
    arw([]),
    @int.asm_arith_tac,
  ])
  let choice_vc = seq([
    src_exs_term([j]),
    @tactics.repeat_tac(@class.cond_cases_tac),
    arw([]),
    val_words_tac(),
    @int.asm_arith_tac,
  ])
  let select_kind = src_fragment(
    "src_run_kind",
    loop_vars,
    post,
    same_ready,
    active[1:].to_owned(),
    rle_piece,
    [rle_piece, rle_dec, post],
    [narrow_vc, choice_vc, choice_vc],
    rules=["enc_select"] + @logic.step_rules,
  )
  let yes_propose = same_blk.src_then(select_kind)
  let exact_rep_st = s.exact_st(
    lc_regs(one_w, width_tm, zero_w, v9, width_tm, v11),
    live_facts,
    mem,
  )
  let test_rep = @quote.elab_term(
    @quote.q(
      "word_or(wasm_bool(EL(1664+i,scratch) == word(0)),wasm_bool(EL(1664+i,scratch) == v9))",
    ),
    ctx~,
  )
  let enter_rep = seq([
    rw([thm("st")]),
    strip(),
    arw([]),
    src_exs_term([@proofutil.nat(1)]),
    arw([]),
    @int.asm_arith_tac,
  ])
  let skip_rep = seq([
    rw([thm("st")]),
    strip(),
    arw([]),
    src_exs_term([@proofutil.nat(1), width_tm, zero_w]),
    arw([]),
    @int.asm_arith_tac,
  ])
  let branch_rep = src_guarded_if(
    yes_propose,
    yes_propose.src_skip(),
    exact_rep_st,
    test_rep,
    enter_rep,
    skip_rep,
  )
  // Prefix of outer loop: outer[:7] (load $len, If($len > 15, return 0)) then outer[7:19] (init $r, $s, $x, push test_rep)
  let before_outer = s.join(
    lc_regs(v6, v7, v8, v9, v10, v11),
    src_conjs([
      req,
      saved,
      @quote.elab_term(
        @quote.q("c <= i && i < nl + nd && (nl + nd) - i == r"),
        ctx~,
      ),
    ]),
    mem,
  )
  let checked_outer = s.join(
    lc_regs(v6, v7, v8, v9, width_tm, v11),
    live_facts,
    mem,
  )
  let cut_outer = s.join_stack(
    [test_rep],
    lc_regs(one_w, width_tm, zero_w, v9, width_tm, v11),
    live_facts,
    mem,
  )
  let early_vc = seq([
    src_return_value(),
    src_exs_term([@proofutil.values_term([zero_w])]),
    rw([]),
    src_exs_term([@proofutil.nat(0), scratch]),
    arw([]),
    @int.asm_arith_tac,
  ])
  let ok_width_vc = seq([
    both([thm("wasm_bool_zero"), thm("val_ugt")]),
    val_words_tac(),
    arw([]),
    @int.asm_arith_tac,
  ])
  let inspect0 = src_fragment(
    "src_run_check0",
    loop_vars + [v6, v7, v8, v10],
    post,
    before_outer,
    outer[:7].to_owned(),
    checked_outer,
    [rle_dec, post],
    [seq([arw([]), @int.asm_arith_tac]), early_vc, ok_width_vc],
    rules=["src_run_read"] + @logic.step_rules,
  )
  let inspect1 = src_fragment(
    "src_run_check1",
    loop_vars + [v6, v7, v8],
    post,
    checked_outer,
    outer[7:19].to_owned(),
    cut_outer,
    [rle_dec, post],
    [],
  )
  let ok_store_vc = seq([
    calc(),
    val_words_tac(),
    arw([thm("enc_update_length")]),
    @int.asm_arith_tac,
  ])
  let step_outer_vc = seq([
    src_get_fact_q("enc_sub", [@quote.q("(nl + nd) - i"), @quote.q("j")], ctx~),
    both([@equal.gsym(w("VAL_EQ"))]),
    val_words_tac(),
    both([]),
    src_get_fact_tm("enc_sub", [r, j]),
    src_get_fact_tm("enc_shl", [@proofutil.nat(2), j]),
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q("6656+4*(i+j) == 6656+4*i+4*j && (nl+nd)-(i+j) == r - j"),
        ctx~,
      ),
      @int.asm_arith_tac,
    ),
    @logic.split_conjs(),
    src_exs_term([
      @quote.elab_term(@quote.q("i + j"), ctx~),
      @quote.elab_term(@quote.q("c + 1"), ctx~),
    ]),
    src_freq_witness(base),
    arw([
      @equal.gsym(w("WORD_ADD_ASSOC")),
      @equal.gsym(w("WORD_ADD")),
      thm("enc_update_length"),
    ]),
    calc(),
    asimp([
      thm("enc_scratch_saved"),
      @logic.arith_q(@quote.q("∀ k : Num, 0 < k+336")),
      @logic.arith_q(@quote.q("∀ k : Num, 0 < k+768")),
    ]),
    arw([]),
    val_words_tac(),
    @int.asm_arith_tac,
  ])
  let adv_outer = src_fragment(
    "src_run_next",
    loop_vars,
    post,
    rle_piece,
    outer[20:].to_owned(),
    rle_done,
    [rle_dec, post],
    [
      ok_store_vc,
      ok_store_vc,
      ok_store_vc,
      step_outer_vc,
      step_outer_vc,
    ],
  )
  let outer_body = inspect0
    .src_then(inspect1)
    .src_then(
      branch_rep.src_pre(
        cut_outer,
        seq([rw([thm("st"), @lists.thm("APPEND")]), strip(), arw([])]),
      ),
    )
    .src_then(adv_outer)
    .src_hide([i, c, scratch, v6, v7, v8, v9, v10, v11])
  let outer_proj = seq([
    strip(),
    arw([]),
    src_exs_term([@quote.elab_term(@quote.q("(nl + nd) - i"), ctx~)]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([
          src_exs_term([i, c, scratch, v6, v7, v8, v9, v10, v11]),
          arw([]),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  ])
  let run = outer_body.src_ranked(
    "src_runs_loop",
    r,
    @proofutil.nat(316),
    rle_start,
    outer_proj,
    outer_proj,
  )
  let init_lc = [
    base,
    @quote.elab_term(@quote.q("(word(nl) : Word[32])"), ctx~),
    @quote.elab_term(@quote.q("(word(nd) : Word[32])"), ctx~),
    zero_w,
    zero_w,
    zero_w,
    zero_w,
    zero_w,
    zero_w,
    zero_w,
    zero_w,
    zero_w,
  ]
  let begin_state = s.join(init_lc, req, mem0)
  let first_ok = src_get_fact_q(
    "enc_word_copy_size",
    [@quote.q("scratch0"), @quote.q("1664"), @quote.q("384"), @quote.q("nl")],
    ctx~,
  )
  let second_copy = @quote.elab_term(
    @quote.q(
      "enc_word_copy(enc_word_copy(scratch0,1664,384,nl),1664+nl,672,nd)",
    ),
    ctx~,
  )
  let copied_vc = seq([
    first_ok,
    src_get_fact_q(
      "enc_word_copy_size",
      [
        @quote.q("enc_word_copy(scratch0,1664,384,nl)"),
        @quote.q("1664+nl"),
        @quote.q("672"),
        @quote.q("nd"),
      ],
      ctx~,
    ),
    src_exs_term([@proofutil.nat(0), @proofutil.nat(0), second_copy]),
    arw([@equal.gsym(w("WORD_ADD")), @arith.thm("SUB_0")]),
    calc(),
    arw([]),
    @int.asm_arith_tac,
  ])
  let init_frag = src_fragment(
    "src_run_copies",
    domain_vars,
    post,
    begin_state,
    ops[:30].to_owned(),
    rle_start,
    [post],
    [seq([first_ok, arw([])]), copied_vc],
    rules=["enc_run_literals", "enc_run_distances"] + @logic.step_rules,
  )
  let end_frag = src_fragment(
    "src_run_end",
    domain_vars,
    post,
    rle_done,
    ops[31:].to_owned(),
    post,
    [post],
    [
      seq([
        src_exs_term([c, scratch]),
        arw([]),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let frag = init_frag
    .src_then(run)
    .src_then(end_frag)
    .src_pre(pre, seq([strip(), arw([@lists.thm("APPEND")])]))
  close_source_total(
    "deflate_rle_encode_lengths_source",
    rle_encode_lengths_func,
    zeros,
    pre,
    post,
    domain_vars,
    args,
    frag,
    code_doc="Inline rle_encode_lengths from zlib.wasm/raw/deflate/trees.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="rle_encode_lengths concatenates the trimmed literal/length and distance code-length tables, encodes runs using RFC 1951 symbols 0..18, populates the CL histogram, and preserves scratch[0].",
  )
}

///|
fn src_node_witness(
  queue : @kernel.Term,
  lens : @kernel.Term,
) -> @tactics.Tactic raise {
  let q_val = @proofutil.app("val", [queue])
  let l_val = @proofutil.app("val", [lens])
  g => {
    for (_, a) in g.0 {
      if @logic.head_name(@kernel.concl(a)) == "star" {
        let data = [q_val, l_val].map(p_val => {
          @kernel.rand(
            @basics.find_term(
              t => {
                @logic.args_of(t, "arr", 2) is Some(_) &&
                @basics.aconv(@kernel.rand(@kernel.rator(t)), p_val)
              },
              @kernel.concl(a),
            ),
          )
        })
        return seq(data.map(t => @tactics.exists_tac(t)))(g)
      }
    }
    raise Failure("missing source queue or length table")
  }
}

///|
fn src_node_return(
  queue : @kernel.Term,
  lens : @kernel.Term,
) -> @tactics.Tactic raise {
  seq([
    src_return_value(),
    rw([
      @lists.thm("CONS_11"),
      @ind_types.injectivity("value"),
      @ind_types.injectivity("v_num"),
    ]),
    @tactics.try_tac(
      @tactics.conv_tac(@equal.top_depth_conv(@ind_types.unwind_conv)),
    ),
    rw([]),
    src_node_witness(queue, lens),
    arw([thm("enc_update_length")]),
  ])
}

///|
fn prove_merge_queues_source() -> Unit raise {
  let s = src_state_vars()
  let queue = src_word_var("queue")
  let leaves = src_num_var("leaves")
  let lens = src_word_var("lens")
  let size = src_num_var("size")
  let heads0 = src_words_var("heads0")
  let weights0 = src_words_var("weights0")
  let slots = src_words_var("slots")
  let weights = src_words_var("weights")
  let outw = src_word_var("outw")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let i = src_num_var("i")
  let j = src_num_var("j")
  let e = src_num_var("e")
  let left = src_num_var("left")
  let right = src_num_var("right")
  let idx_v = src_num_var("idx")
  let r = src_num_var("r")
  let z = src_num_var("z")
  let v4 = src_word_var("v4")
  let v5 = src_word_var("v5")
  let v6 = src_word_var("v6")
  let v8 = src_word_var("v8")
  let v9 = src_word_var("v9")
  let v10 = src_word_var("v10")
  let v11 = src_word_var("v11")
  let v12 = src_word_var("v12")
  let domain_vars = [queue, leaves, lens, size, heads0, weights0, fp]
  let zeros = src_zeros_term(9)
  let ctx = s.args() +
    domain_vars +
    [
      args, slots, weights, outw, i, j, e, left, right, idx_v, r, z, v4, v5, v6,
      v8, v9, v10, v11, v12,
    ]
  let req = @quote.elab_term(
    @quote.q(
      "1 <= leaves && leaves <= size && size <= 286 && val(queue)+4608 <= 4294967296 && val(lens)+4*size <= 4294967296",
    ),
    ctx~,
  )
  let mem0 = @quote.elab_term(
    @quote.q(
      "star(arr(val(queue),heads0),star(arr(val(lens),weights0),fp(gs,ms)),h)",
    ),
    ctx~,
  )
  let mem = @quote.elab_term(
    @quote.q(
      "star(arr(val(queue),slots),star(arr(val(lens),weights),fp(gs,ms)),h)",
    ),
    ctx~,
  )
  let pre = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @basics.mk_eq(s.lc, @proofutil.app("APPEND", [args, zeros])),
      @quote.elab_term(
        @quote.q(
          "args == [V_num(ConstInt32(queue)),V_num(ConstInt32(word(4*leaves))),V_num(ConstInt32(lens)),V_num(ConstInt32(word(size)))]",
        ),
        ctx~,
      ),
      src_conjs([
        req,
        @quote.elab_term(
          @quote.q("LENGTH(heads0) == 1152 && LENGTH(weights0) == size"),
          ctx~,
        ),
      ]),
      mem0,
    ]),
  )
  let post = s.bind(
    src_exs(
      [outw, slots, weights],
      src_conjs([
        @quote.elab_term(@quote.q("vs == [V_num(ConstInt32(outw))]"), ctx~),
        @quote.elab_term(
          @quote.q("LENGTH(slots) == 1152 && LENGTH(weights) == size"),
          ctx~,
        ),
        mem,
      ]),
    ),
  )
  let merge_fact = src_conjs([
    req,
    @quote.elab_term(
      @quote.q("LENGTH(slots) == 1152 && LENGTH(weights) == size"),
      ctx~,
    ),
  ])
  // Source locals in merge_queues:
  // 0: $q (queue), 1: $leaves (4*leaves), 2: $lens, 3: $n (size),
  // 4: $l, 5: $r, 6: $end, 7: $root (4*(2*leaves - 2)),
  // 8: $sum, 9: $i, 10: $j, 11: $depth, 12: $max
  let root_w = @quote.elab_term(@quote.q("(word(4*(2*leaves-2)) : Word[32])"), ctx~)
  let lc_merge = (
    l_tm : @kernel.Term,
    r_tm : @kernel.Term,
    end_tm : @kernel.Term,
    sum_tm : @kernel.Term,
    i_tm : @kernel.Term,
    j_tm : @kernel.Term,
    d_tm : @kernel.Term,
    m_tm : @kernel.Term,
  ) => {
    [
      queue,
      @quote.elab_term(@quote.q("(word(4*leaves) : Word[32])"), ctx~),
      lens,
      @quote.elab_term(@quote.q("(word(size) : Word[32])"), ctx~),
      l_tm,
      r_tm,
      end_tm,
      root_w,
      sum_tm,
      i_tm,
      j_tm,
      d_tm,
      m_tm,
    ]
  }
  let pop_state = (cond : @kernel.Term, picked : Bool) => {
    let i_reg = if picked {
      @quote.elab_term(@quote.q("(word(4*idx) : Word[32])"), ctx~)
    } else {
      v9
    }
    let t_vars = if picked {
      [left, right, j, slots, weights, v8, v11, v12, idx_v]
    } else {
      [left, right, j, slots, weights, v8, v9, v11, v12]
    }
    let extra_idx = if picked {
      @quote.elab_term(@quote.q("idx < 571"), ctx~)
    } else {
      @quote.elab_term(@quote.q("true"))
    }
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          t_vars,
          src_conjs([
            merge_fact,
            @quote.elab_term(
              @quote.q(
                "e <= 570 && 571 - e == r && left <= 571 && right <= 571 && j <= 2",
              ),
              ctx~,
            ),
            extra_idx,
            cond,
            @basics.mk_eq(
              s.lc,
              @proofutil.values_term(
                lc_merge(
                  @quote.elab_term(@quote.q("(word(4*left) : Word[32])"), ctx~),
                  @quote.elab_term(@quote.q("(word(4*right) : Word[32])"), ctx~),
                  @quote.elab_term(@quote.q("(word(4*e) : Word[32])"), ctx~),
                  v8,
                  i_reg,
                  @quote.elab_term(@quote.q("(word(j) : Word[32])"), ctx~),
                  v11,
                  v12,
                ),
              ),
            ),
            mem,
          ]),
        ),
      ]),
    )
  }
  let ops = @basics.dest_list(merge_queues_func.code_term()).to_array()
  let merge_ops = src_block_loop_ops(ops[19])
  let pop_ops = @basics.dest_list(@kernel.rand(merge_ops[8])).to_array()
  // pop_ops[0] is `Block(Empty, chosen_ops)` where chosen_ops[0] is `Block(Empty, inner_ops)`
  let chosen_ops = @basics.dest_list(@kernel.rand(pop_ops[0])).to_array()
  let inner_ops = @basics.dest_list(@kernel.rand(chosen_ops[0])).to_array()

  let queue_state = (extra : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [e, left, right, slots, weights, v8, v9, v10, v11, v12],
          src_conjs([
            merge_fact,
            @quote.elab_term(
              @quote.q("e <= 571 && left <= 571 && right <= 571"),
              ctx~,
            ),
            extra,
            @basics.mk_eq(
              s.lc,
              @proofutil.values_term(
                lc_merge(
                  @quote.elab_term(@quote.q("(word(4*left) : Word[32])"), ctx~),
                  @quote.elab_term(@quote.q("(word(4*right) : Word[32])"), ctx~),
                  @quote.elab_term(@quote.q("(word(4*e) : Word[32])"), ctx~),
                  v8,
                  v9,
                  v10,
                  v11,
                  v12,
                ),
              ),
            ),
            mem,
          ]),
        ),
      ]),
    )
  }
  let q_ready = queue_state(@quote.elab_term(@quote.q("true")))
  let q_at_r = queue_state(@quote.elab_term(@quote.q("571 - e == r"), ctx~))
  let q_dec = queue_state(@quote.elab_term(@quote.q("571 - e < r"), ctx~))

  let pop_full = pop_state(
    @quote.elab_term(@quote.q("1 <= j && j == z"), ctx~),
    false,
  )
  let pop_picked = pop_state(
    @quote.elab_term(@quote.q("1 <= j && j == z"), ctx~),
    true,
  )
  let pop_left = pop_state(
    @quote.elab_term(@quote.q("1 <= j && j == z && left < leaves"), ctx~),
    false,
  )
  let pop_right = pop_state(
    @quote.elab_term(@quote.q("1 <= j && j == z && right < e"), ctx~),
    false,
  )
  let pop_dec = pop_state(
    @quote.elab_term(@quote.q("1 <= j && j < z"), ctx~),
    false,
  )
  let pop_done = pop_state(
    @quote.elab_term(@quote.q("j == 0"), ctx~),
    false,
  )

  let w = @words.thm
  let flags_tac = seq([
    both([
      thm("wasm_bool_zero"),
      thm("val_ule"),
      thm("val_uge"),
      thm("val_ult"),
      thm("val_ugt"),
      @logic.arith_q(@quote.q("∀ n : Num, ∀ m : Num, (n > m) == (m < n)")),
      @logic.arith_q(@quote.q("∀ n : Num, ∀ m : Num, (n >= m) == !(n < m)")),
    ]),
    val_words_tac(),
    arw([thm("enc_update_length")]),
  ])
  let limit_vc = seq([flags_tac, @int.asm_arith_tac])
  let keep_pop = seq([
    src_exs_term([left, right, j]),
    src_node_witness(queue, lens),
    limit_vc,
  ])
  let choose_left = seq([
    src_exs_term([
      @quote.elab_term(@quote.q("left + 1"), ctx~),
      right,
      j,
    ]),
    src_node_witness(queue, lens),
    src_exs_term([left]),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("4*(left+1) == 4*left+4"), ctx~),
      @int.asm_arith_tac,
    ),
    arw([@equal.gsym(w("WORD_ADD"))]),
    limit_vc,
  ])
  let choose_right = seq([
    src_exs_term([
      left,
      @quote.elab_term(@quote.q("right + 1"), ctx~),
      j,
    ]),
    src_node_witness(queue, lens),
    src_exs_term([right]),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("4*(right+1) == 4*right+4"), ctx~),
      @int.asm_arith_tac,
    ),
    arw([@equal.gsym(w("WORD_ADD"))]),
    limit_vc,
  ])
  let pvars = domain_vars + [e, r, z]
  let pop_tail_labels = [pop_dec, q_dec, q_ready, post]
  // Inner block of pop: labels inside inner_ops are `[pop_full, pop_picked, ...]`
  let in0 = src_fragment(
    "src_pop_in0",
    pvars,
    post,
    pop_full,
    inner_ops[:8].to_owned(),
    pop_left,
    [pop_full, pop_picked] + pop_tail_labels,
    [
      keep_pop,
      limit_vc,
      limit_vc,
      keep_pop,
      keep_pop,
      keep_pop,
    ],
    rules=["src_node_load_0"] + @logic.step_rules,
  )
  let in1 = src_fragment(
    "src_pop_in1",
    pvars,
    post,
    pop_left,
    inner_ops[8:].to_owned(),
    pop_full,
    [pop_full, pop_picked] + pop_tail_labels,
    [
      choose_left,
    ],
  )
  let inner_blk = in0.src_then(in1).src_block()
  let ch1 = src_fragment(
    "src_pop_ch1",
    pvars,
    post,
    pop_full,
    chosen_ops[1:5].to_owned(),
    pop_right,
    [pop_picked] + pop_tail_labels,
    [src_node_return(queue, lens), keep_pop],
  )
  let ch2 = src_fragment(
    "src_pop_ch2",
    pvars,
    post,
    pop_right,
    chosen_ops[5:].to_owned(),
    pop_picked,
    [pop_picked] + pop_tail_labels,
    [choose_right],
  )
  let chosen_blk = inner_blk.src_then(ch1).src_then(ch2).src_block()
  let dec_tac = seq([
    src_get_fact_tm("enc_sub", [z, @proofutil.nat(1)]),
    @tactics.pop_assum(t => both([t])),
    both([@equal.gsym(w("VAL_EQ"))]),
    val_words_tac(),
    arw([]),
  ])
  let again_vc = seq([
    dec_tac,
    src_exs_term([
      left,
      right,
      @quote.elab_term(@quote.q("z - 1"), ctx~),
    ]),
    src_node_witness(queue, lens),
    limit_vc,
  ])
  let stop_pop_vc = seq([
    dec_tac,
    src_exs_term([left, right, @proofutil.nat(0)]),
    src_node_witness(queue, lens),
    limit_vc,
  ])
  let pop_after = src_fragment(
    "src_pop_update",
    pvars,
    post,
    pop_picked,
    pop_ops[1:].to_owned(),
    pop_done,
    pop_tail_labels,
    [
      limit_vc,
      limit_vc,
      again_vc,
      stop_pop_vc,
    ],
    rules=["src_node_load_0", "src_node_store_2304"] + @logic.step_rules,
  )
  let pop_proj = seq([
    strip(),
    arw([]),
    src_exs_term([j]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([
          src_exs_term([
            left, right, j, slots, weights, v8, v9, v11, v12,
          ]),
          arw([]),
        ]),
      ]),
    ),
  ])
  let pop_loop = chosen_blk
    .src_then(pop_after)
    .src_ranked(
      "src_pop_loop",
      z,
      @proofutil.nat(2),
      pop_state(@quote.elab_term(@quote.q("1 <= j"), ctx~), false),
      pop_proj,
      pop_proj,
    )
  // Merge outer loop:
  // merge_ops[:8]: BrIf(1, end > root), sum = 0, j = 2 -> pop_state(1 <= j)
  // merge_ops[8]: pop_loop -> pop_done
  // merge_ops[9:]: store internal node at queue + end, end += 4, Br(0)
  let merge_bail = seq([
    flags_tac,
    src_exs_term([e, left, right]),
    src_node_witness(queue, lens),
    arw([]),
  ])
  let merge_enter_pop = seq([
    flags_tac,
    src_exs_term([left, right, @proofutil.nat(2)]),
    src_node_witness(queue, lens),
    arw([]),
    @int.asm_arith_tac,
  ])
  let m0_frag = src_fragment(
    "src_merge_begin",
    domain_vars + [e, r],
    post,
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [left, right, slots, weights, v8, v9, v10, v11, v12],
          src_conjs([
            merge_fact,
            @quote.elab_term(
              @quote.q(
                "e <= 571 && left <= 571 && right <= 571 && 571 - e == r",
              ),
              ctx~,
            ),
            @basics.mk_eq(
              s.lc,
              @proofutil.values_term(
                lc_merge(
                  @quote.elab_term(@quote.q("(word(4*left) : Word[32])"), ctx~),
                  @quote.elab_term(@quote.q("(word(4*right) : Word[32])"), ctx~),
                  @quote.elab_term(@quote.q("(word(4*e) : Word[32])"), ctx~),
                  v8,
                  v9,
                  v10,
                  v11,
                  v12,
                ),
              ),
            ),
            mem,
          ]),
        ),
      ]),
    ),
    merge_ops[:8].to_owned(),
    pop_state(@quote.elab_term(@quote.q("1 <= j"), ctx~), false),
    [q_dec, q_ready, post],
    [
      merge_bail,
      merge_enter_pop,
    ],
  )
  let bump_merge = seq([
    src_exs_term([
      @quote.elab_term(@quote.q("e + 1"), ctx~),
      left,
      right,
    ]),
    src_node_witness(queue, lens),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("4*(e+1) == 4*e+4"), ctx~),
      @int.asm_arith_tac,
    ),
    arw([thm("enc_update_length"), @equal.gsym(w("WORD_ADD"))]),
    @int.asm_arith_tac,
  ])
  let m2_frag = src_fragment(
    "src_merge_node",
    domain_vars + [e, r],
    post,
    pop_done,
    merge_ops[9:].to_owned(),
    q_ready,
    [q_dec, q_ready, post],
    [
      limit_vc,
      bump_merge,
    ],
    rules=["src_node_store_0"] + @logic.step_rules,
  )
  let merge_iter = m0_frag
    .src_then(pop_loop)
    .src_then(m2_frag)
    .src_hide([e])
    .src_pre(
      q_at_r,
      seq([
        strip(),
        src_exs_term([
          e, left, right, slots, weights, v8, v9, v10, v11, v12,
        ]),
        arw([]),
      ]),
    )
  let merge_proj = seq([
    strip(),
    arw([]),
    src_exs_term([@quote.elab_term(@quote.q("571 - e"), ctx~)]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([
          src_exs_term([
            e, left, right, slots, weights, v8, v9, v10, v11, v12,
          ]),
          arw([]),
        ]),
      ]),
    ),
  ])
  let merge_blk = merge_iter
    .src_ranked(
      "src_merge_loop",
      r,
      @proofutil.nat(571),
      q_ready,
      merge_proj,
      merge_proj,
    )
    .src_block()

  // Walk loop (`ops[25]`):
  let walk_state = (i_tm : @kernel.Term, bind_i : Bool, extra : @kernel.Term) => {
    let vs_list = if bind_i {
      [i, slots, weights, v4, v5, v6, v8, v10, v11, v12]
    } else {
      [slots, weights, v4, v5, v6, v8, v10, v11, v12]
    }
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          vs_list,
          src_conjs([
            merge_fact,
            @bool.mk_conj(
              @proofutil.app("<=", [i_tm, @proofutil.nat(570)]),
              extra,
            ),
            @basics.mk_eq(
              s.lc,
              @proofutil.values_term(
                lc_merge(
                  v4,
                  v5,
                  v6,
                  v8,
                  @proofutil.word32(
                    @proofutil.app("*", [@proofutil.nat(4), i_tm]),
                  ),
                  v10,
                  v11,
                  v12,
                ),
              ),
            ),
            mem,
          ]),
        ),
      ]),
    )
  }
  let walk_ready = walk_state(i, true, @quote.elab_term(@quote.q("true")))
  let walk_at_r = walk_state(r, false, @quote.elab_term(@quote.q("true")))
  let walk_dec = walk_state(i, true, @quote.elab_term(@quote.q("i < r"), ctx~))
  let walk_ops = @basics.dest_list(@kernel.rand(ops[25])).to_array()
  let wvars = domain_vars + [r]
  let wlabels = [walk_dec, post]
  let w_join = seq([
    src_node_witness(queue, lens),
    arw([thm("enc_update_length")]),
  ])
  let w_bound = seq([
    flags_tac,
    arw([thm("enc_update_length")]),
    @int.asm_arith_tac,
  ])
  let w0 = src_fragment(
    "src_walk_0",
    wvars,
    post,
    walk_at_r,
    walk_ops[:5].to_owned(),
    walk_at_r,
    wlabels,
    [w_bound, seq([w_join, w_bound])],
    rules=["src_node_store_2304"] + @logic.step_rules,
  )
  // `walk_ops[8]` is `If(Empty, leaf_ops, [])` where leaf_ops has `If` at [10] and [21]
  let leaf_ops = src_if_then_ops(walk_ops[8])
  let walk_valid_sym = walk_state(
    r,
    false,
    @quote.elab_term(@quote.q("val(v10) < size"), ctx~),
  )
  let lf0 = src_fragment(
    "src_walk_leaf0",
    wvars,
    post,
    walk_at_r,
    leaf_ops[:11].to_owned(),
    walk_valid_sym,
    [walk_at_r] + wlabels,
    [w_bound, src_node_return(queue, lens), seq([w_join, w_bound])],
    rules=["src_node_load_0"] + @logic.step_rules,
  )
  let lf1 = src_fragment(
    "src_walk_leaf1",
    wvars,
    post,
    walk_valid_sym,
    leaf_ops[11:].to_owned(),
    walk_at_r,
    [walk_at_r] + wlabels,
    [w_join, w_join],
    rules=["src_node_width"] + @logic.step_rules,
  )
  let leaf_then = lf0.src_then(lf1)
  let exp_wvars = wvars + [slots, weights, v4, v5, v6, v8, v10, v11, v12]
  let r4_w = @quote.elab_term(@quote.q("(word(4*r) : Word[32])"), ctx~)
  let leaves4_w = @quote.elab_term(@quote.q("(word(4*leaves) : Word[32])"), ctx~)
  let test_is_leaf = @quote.elab_term(
    @quote.q("wasm_bool(word_ult((word(4*r) : Word[32]),word(4*leaves)))"),
    ctx~,
  )
  let w_exp_fact = src_conjs([
    merge_fact,
    @quote.elab_term(@quote.q("r <= 570"), ctx~),
  ])
  let w_exp_lc = lc_merge(v4, v5, v6, v8, r4_w, v10, v11, v12)
  let w1_pre = s.join(w_exp_lc, w_exp_fact, mem)
  let w1_cut = s.join_stack([test_is_leaf], w_exp_lc, w_exp_fact, mem)
  let w1_test = src_fragment(
    "src_walk_leaf_test",
    exp_wvars,
    post,
    w1_pre,
    walk_ops[5:8].to_owned(),
    w1_cut,
    wlabels,
    [],
  )
  let exact_w1 = s.exact_st(w_exp_lc, w_exp_fact, mem)
  let enter_w1 = seq([
    rw([thm("st")]),
    strip(),
    src_exs_term([slots, weights, v4, v5, v6, v8, v10, v11, v12]),
    arw([]),
  ])
  let w1_if = src_guarded_if(
    leaf_then,
    leaf_then.src_skip(),
    exact_w1,
    test_is_leaf,
    enter_w1,
    enter_w1,
  )
  let _ = leaves4_w
  let w1 = w1_test
    .src_then(
      w1_if.src_pre(
        w1_cut,
        seq([rw([thm("st"), @lists.thm("APPEND")]), strip(), arw([])]),
      ),
    )
    .src_hide([slots, weights, v4, v5, v6, v8, v10, v11, v12])
    .src_pre(
      walk_at_r,
      seq([
        strip(),
        src_exs_term([slots, weights, v4, v5, v6, v8, v10, v11, v12]),
        arw([]),
      ]),
    )
  let walk_pos = walk_state(
    r,
    false,
    @quote.elab_term(@quote.q("0 < r"), ctx~),
  )
  let w2 = src_fragment(
    "src_walk_zero",
    wvars,
    post,
    walk_at_r,
    walk_ops[9:12].to_owned(),
    walk_pos,
    wlabels,
    [
      src_node_return(queue, lens),
      seq([w_join, both([@equal.gsym(w("VAL_EQ"))]), w_bound]),
    ],
  )
  let walk_parent_ok = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [slots, weights, v4, v5, v6, v8, v10, v11, v12],
        src_conjs([
          merge_fact,
          @quote.elab_term(
            @quote.q("r <= 570 && 0 < r && val(v10) <= 4*(2*leaves-2)"),
            ctx~,
          ),
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term(
              lc_merge(
                v4,
                v5,
                v6,
                v8,
                @quote.elab_term(@quote.q("(word(4*(r-1)) : Word[32])"), ctx~),
                v10,
                v11,
                v12,
              ),
            ),
          ),
          mem,
        ]),
      ),
    ]),
  )
  let sub4_tac = seq([
    src_get_fact_q("enc_sub", [@quote.q("4*r"), @quote.q("4")], ctx~),
    @tactics.pop_assum(t => both([t])),
    val_words_tac(),
    arw([thm("enc_update_length")]),
  ])
  let down_vc = seq([flags_tac, sub4_tac, @int.asm_arith_tac])
  let w3 = src_fragment(
    "src_walk_parent",
    wvars,
    post,
    walk_pos,
    walk_ops[12:25].to_owned(),
    walk_parent_ok,
    wlabels,
    [
      down_vc,
      src_node_return(queue, lens),
      seq([
        flags_tac,
        sub4_tac,
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("4*(r-1) == 4*r-4"), ctx~),
          @int.asm_arith_tac,
        ),
        w_join,
        val_words_tac(),
        @int.asm_arith_tac,
      ]),
    ],
    rules=["src_parent_read", "src_parent_previous"] + @logic.step_rules,
  )
  let false_post = s.bind(@quote.elab_term(@quote.q("false")))
  let step_walk_vc = seq([
    flags_tac,
    src_exs_term([@quote.elab_term(@quote.q("r - 1"), ctx~)]),
    src_node_witness(queue, lens),
    arw([thm("enc_update_length")]),
    val_words_tac(),
    @int.asm_arith_tac,
  ])
  let w4 = src_fragment(
    "src_walk_step",
    wvars,
    post,
    walk_parent_ok,
    walk_ops[25:].to_owned(),
    false_post,
    wlabels,
    [
      seq([flags_tac, @int.asm_arith_tac]),
      step_walk_vc,
    ],
    rules=["src_parent_read", "src_parent_previous"] + @logic.step_rules,
  )
  let walk_proj = seq([
    strip(),
    arw([]),
    src_exs_term([i]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([
          src_exs_term([
            slots, weights, v4, v5, v6, v8, v10, v11, v12,
          ]),
          arw([]),
        ]),
      ]),
    ),
  ])
  let walk_loop = w0
    .src_then(w1)
    .src_then(w2)
    .src_then(w3)
    .src_then(w4)
    .src_ranked(
      "src_walk_loop",
      r,
      @proofutil.nat(570),
      walk_ready,
      walk_proj,
      walk_proj,
    )
    .src_unreachable_tail(ops[26:].to_owned())

  // Entry (`ops[:9]`, `ops[9:19]`) and transition (`ops[20:25]`):
  let zero_w = @proofutil.word32(@proofutil.nat(0))
  let init_lc = [
    queue,
    @quote.elab_term(@quote.q("(word(4*leaves) : Word[32])"), ctx~),
    lens,
    @quote.elab_term(@quote.q("(word(size) : Word[32])"), ctx~),
    zero_w,
    zero_w,
    zero_w,
    zero_w,
    zero_w,
    zero_w,
    zero_w,
    zero_w,
    zero_w,
  ]
  let entry_pre = s.join(
    init_lc,
    src_conjs([
      req,
      @quote.elab_term(
        @quote.q("LENGTH(heads0) == 1152 && LENGTH(weights0) == size"),
        ctx~,
      ),
    ]),
    mem0,
  )
  let filled_mem = @quote.elab_term(
    @quote.q(
      "star(arr(val(queue),heads0),star(arr(val(lens),REPLICATE(size,word(0))),fp(gs,ms)),h)",
    ),
    ctx~,
  )
  let entry_filled = s.join(
    init_lc,
    src_conjs([
      req,
      @quote.elab_term(@quote.q("LENGTH(heads0) == 1152"), ctx~),
    ]),
    filled_mem,
  )
  let init0 = src_fragment(
    "src_merge_init0",
    domain_vars,
    post,
    entry_pre,
    ops[:9].to_owned(),
    entry_filled,
    [post],
    [
      @int.asm_arith_tac,
      seq([
        both([thm("wasm_bool_zero"), @equal.gsym(w("VAL_EQ"))]),
        val_words_tac(),
        @int.asm_arith_tac,
      ]),
    ],
    rules=["enc_node_zero"] + @logic.step_rules,
  )
  let init1 = src_fragment(
    "src_merge_init1",
    domain_vars,
    post,
    entry_filled,
    ops[9:19].to_owned(),
    q_ready,
    [post],
    [
      seq([
        src_get_fact_q("enc_shl", [@quote.q("1"), @quote.q("4*leaves")], ctx~),
        src_get_fact_q(
          "enc_sub",
          [@quote.q("2*(4*leaves)"), @quote.q("8")],
          ctx~,
        ),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("4*(2*leaves-2) == 2*(4*leaves)-8"), ctx~),
          @int.asm_arith_tac,
        ),
        src_exs_term([
          leaves,
          @proofutil.nat(0),
          leaves,
          heads0,
          @quote.elab_term(@quote.q("REPLICATE(size,(word(0) : Word[32]))"), ctx~),
        ]),
        arw([@lists.thm("LENGTH_REPLICATE")]),
        calc(),
        arw([]),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let bridge = src_fragment(
    "src_merge_to_walk",
    domain_vars,
    post,
    q_ready,
    ops[20:25].to_owned(),
    walk_ready,
    [post],
    [
      seq([
        src_exs_term([
          @quote.elab_term(@quote.q("2*leaves - 2"), ctx~),
          slots,
          weights,
        ]),
        arw([]),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let frag = init0
    .src_then(init1)
    .src_then(merge_blk)
    .src_then(bridge)
    .src_then(walk_loop)
    .src_pre(pre, seq([strip(), arw([@lists.thm("APPEND")])]))
  close_source_total(
    "deflate_merge_queues_source",
    merge_queues_func,
    zeros,
    pre,
    post,
    domain_vars,
    args,
    frag,
    code_doc="Inline merge_queues from zlib.wasm/raw/deflate/trees.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="merge_queues executes the two-queue Huffman tree merge and reverse parent-to-depth walk within the 1152-word queue workspace and symbol-length table.",
  )
}

///|
fn prove_source_trees() -> Unit raise {
  prove_trim_lengths_source()
  prove_cl_order_size_source()
  prove_count_symbols_source()
  prove_sort_leaves_source()
  prove_rle_encode_lengths_source()
  prove_merge_queues_source()
}
