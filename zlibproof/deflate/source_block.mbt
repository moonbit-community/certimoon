// Source inline-WAT total-correctness proof for `basic_block` in
// `zlib.wasm/raw/deflate/deflate.wasm.mbt`, proving all three runtime modes
// (`mode == 0` stored block, `mode == 1` fast LZ77 + fixed/stored transaction,
// and `mode == 2` standard fallback transaction) directly from
// `basic_block_func` (`@wasm.WasmFunc`) and reusing the existing `deflateproof`
// LZ77, fixed-Huffman, stored-block, and pricing lemmas.

///|
fn src_empty_frag(
  rp : @kernel.Term,
  exact_st : @kernel.Term,
  ls : Array[@kernel.Term],
  labs_tail? : @kernel.Term,
) -> Fragment raise {
  let env = src_module_env()
  let tail = match labs_tail {
    Some(t) => t
    None => @lists.mk_list(@list.List([]), @kernel.type_of(rp))
  }
  let labels = ls.rev_fold(init=tail, (acc, x) => @lists.mk_cons(x, acc))
  let safe = @bool.ispecl(
    @list.List(env + [rp, exact_st, labels]),
    thm("sl_nil_g"),
  )
  { safe, term: @logic.term_of_bound(src_ok_specs(), safe) }
}

///|
fn src_control_cell(
  work : @kernel.Term,
  off : Int,
  val_w : @kernel.Term,
) -> @kernel.Term raise {
  @proofutil.cell_term(work, off, val_w)
}

///|
fn src_stars_h(
  items : Array[@kernel.Term],
  fp : @kernel.Term,
  s : SrcStateVars,
) -> @kernel.Term raise {
  @kernel.mk_comb(
    @proofutil.stars_term(items, @proofutil.frame_term(fp, s.gs, s.ms)),
    s.h,
  )
}

///|
fn src_body_pre(
  s : SrcStateVars,
  args : @kernel.Term,
  params : Array[@kernel.Term],
  zeros_tm : @kernel.Term,
  req : @kernel.Term,
  pre_mem_h : @kernel.Term,
) -> @kernel.Term raise {
  s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @basics.mk_eq(s.lc, @proofutil.app("APPEND", [args, zeros_tm])),
      @basics.mk_eq(args, @proofutil.values_term(params)),
      req,
      pre_mem_h,
    ]),
  )
}

///|
fn src_body_post(
  s : SrcStateVars,
  res_w : @kernel.Term,
  post_mem_h : @kernel.Term,
  ensures~ : @kernel.Term,
) -> @kernel.Term raise {
  s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.values_term([res_w])),
      ensures,
      post_mem_h,
    ]),
  )
}

///|
fn src_controls_array(
  work : @kernel.Term,
  words : Array[@kernel.Term],
) -> Array[@kernel.Term] raise {
  let out : Array[@kernel.Term] = []
  for idx in 0..<words.length() {
    out.push(src_control_cell(work, idx * 4, words[idx]))
  }
  out
}

///|
fn prove_source_block_helpers() -> Unit raise {
  let w = @words.thm
  let x = src_word_var("x")
  let c = src_num_var("c")
  let n = src_num_var("n")
  let ctx = [x, c, n]

  // Equate the source bit-reversal `word_or` operand order (shift-left before
  // shift-right for masks 85 and 51) to `enc_permutation`'s operand order.
  let s1_eq = @tactics.prove(
    @quote.elab_term(
      @quote.q(
        (
          #|word_or(word_jshl(word_and(x,word(85)),word(1)),word_and(word_jushr(x,word(1)),word(85))) ==
          #|word_or(word_and(word_jushr(x,word(1)),word(85)),word_jshl(word_and(x,word(85)),word(1)))
        ),
      ),
      ctx~,
    ),
    seq([
      @tactics.conv_tac(
        @equal.rator_conv(@equal.rand_conv(@simp.rewr_conv(w("WORD_OR_SYM")))),
      ),
      @tactics.refl_tac,
    ]),
  )
  let s2_eq = @tactics.prove(
    @quote.elab_term(
      @quote.q(
        (
          #|word_or(
          #|  word_jshl(word_and(word_or(word_jshl(word_and(x,word(85)),word(1)),word_and(word_jushr(x,word(1)),word(85))),word(51)),word(2)),
          #|  word_and(word_jushr(word_or(word_jshl(word_and(x,word(85)),word(1)),word_and(word_jushr(x,word(1)),word(85))),word(2)),word(51))) ==
          #|word_or(
          #|  word_and(word_jushr(word_or(word_and(word_jushr(x,word(1)),word(85)),word_jshl(word_and(x,word(85)),word(1))),word(2)),word(51)),
          #|  word_jshl(word_and(word_or(word_and(word_jushr(x,word(1)),word(85)),word_jshl(word_and(x,word(85)),word(1))),word(51)),word(2)))
        ),
      ),
      ctx~,
    ),
    seq([
      rw([s1_eq]),
      @tactics.conv_tac(
        @equal.rator_conv(@equal.rand_conv(@simp.rewr_conv(w("WORD_OR_SYM")))),
      ),
      @tactics.refl_tac,
    ]),
  )
  let _ = @logic.lemma_q(
    "src_permutation",
    @quote.q(
      (
        #|∀ c : Num, ∀ n : Num, enc_code_width(n) && c < EXP(2,n) →
        #|  word_jushr(
        #|    word_or(
        #|      word_jshl(
        #|        word_or(
        #|          word_jshl(
        #|            word_and(
        #|              word_or(
        #|                word_jshl(word_and(word_or(word_jshl(word_and((word(c) : Word[32]),word(85)),word(1)),word_and(word_jushr(word(c),word(1)),word(85))),word(51)),word(2)),
        #|                word_and(word_jushr(word_or(word_jshl(word_and(word(c),word(85)),word(1)),word_and(word_jushr(word(c),word(1)),word(85))),word(2)),word(51))),
        #|              word(15)),
        #|            word(4)),
        #|          word_jushr(
        #|            word_or(
        #|              word_jshl(word_and(word_or(word_jshl(word_and(word(c),word(85)),word(1)),word_and(word_jushr(word(c),word(1)),word(85))),word(51)),word(2)),
        #|              word_and(word_jushr(word_or(word_jshl(word_and(word(c),word(85)),word(1)),word_and(word_jushr(word(c),word(1)),word(85))),word(2)),word(51))),
        #|            word(4))),
        #|        word(1)),
        #|      word_jushr(word(c),word(8))),
        #|    word_sub(word(9),word(n))) ==
        #|  word(reverse_bits(n,c))
      ),
    ),
    seq([
      strip(),
      rw([@bool.gen(x, s2_eq)]),
      @tactics.mp_tac(
        @proofutil.at_q(
          "enc_permutation",
          [@quote.q("c"), @quote.q("n")],
          ctx~,
        ),
      ),
      arw([]),
    ]),
  )
}

///|
/// Mode 0 (`mode == word(0)`): stored DEFLATE block (`store_block(flag, xs)`).
fn prove_basic_block_store_source(
  native_thm : @kernel.Thm,
  zeros_thm : @kernel.Thm,
  zeros_tm : @kernel.Term,
) -> @kernel.Thm raise {
  let s = src_state_vars()
  let dst = src_word_var("dst")
  let buf = src_bytes_var("buf")
  let prefix = src_bytes_var("prefix")
  let work = src_word_var("work")
  let hp = src_word_var("hp")
  let hlen = src_num_var("hlen")
  let src = src_word_var("src")
  let xs = src_bytes_var("xs")
  let idx = src_num_var("idx")
  let nw = src_num_var("nw")
  let flag = src_num_var("flag")
  let zfact = src_bool_var("zfact")
  let fp = src_frame_var()
  let args = src_value_var("args")

  let domain_vars = [
    dst, buf, prefix, work, hp, hlen, src, xs, idx, nw, flag, zfact, fp,
  ]
  let ctx = [s.vs, s.lc, s.gs, s.ms, s.h, args] + domain_vars

  let zero_w = @proofutil.word32(@proofutil.nat(0))
  let params = [
    hp,
    @proofutil.word32(hlen),
    src,
    @quote.elab_term(@quote.q("(word(LENGTH(xs)) : Word[32])"), ctx~),
    @quote.elab_term(@quote.q("word_add(dst,word(LENGTH(prefix)))"), ctx~),
    @quote.elab_term(
      @quote.q("(word(LENGTH(buf)-LENGTH(prefix)) : Word[32])"),
      ctx~,
    ),
    zero_w,
    @proofutil.word32(flag),
    work,
  ]
  let regs0 = params + Array::make(29, zero_w)
  let req = @quote.elab_term(
    @quote.q(
      (
        #|zfact &&
        #|LENGTH(buf) < 2147483648 && val(dst)+LENGTH(buf) <= 4294967296 &&
        #|val(work)+64 <= 4294967296 &&
        #|hlen <= 32768 && LENGTH(prefix) <= LENGTH(buf) &&
        #|val(src)+LENGTH(xs) <= 4294967296 && LENGTH(xs) <= 32768 && flag <= 1
      ),
    ),
    ctx~,
  )
  let mem_of = (out_tm : @kernel.Term, i_tm : @kernel.Term, k_tm : @kernel.Term) => {
    src_stars_h(
      [
        @proofutil.app("enc_out", [dst, buf, out_tm]),
        @proofutil.app("pts", [@proofutil.app("val", [src]), xs]),
        src_control_cell(work, 0, @proofutil.word32(i_tm)),
        src_control_cell(work, 4, @proofutil.word32(k_tm)),
      ],
      fp,
      s,
    )
  }
  let pre_mem_h = mem_of(prefix, idx, nw)
  let written_tm = @quote.elab_term(
    @quote.q("APPEND(prefix,store_block(flag,xs))"),
    ctx~,
  )
  let out_post = @quote.elab_term(
    @quote.q(
      "if LENGTH(prefix)+(LENGTH(xs)+5) <= LENGTH(buf) { APPEND(prefix,store_block(flag,xs)) } else { prefix }",
    ),
    ctx~,
  )
  let idx_post = @quote.elab_term(
    @quote.q(
      "if LENGTH(prefix)+(LENGTH(xs)+5) <= LENGTH(buf) { idx+LENGTH(xs) } else { idx }",
    ),
    ctx~,
  )
  let nw_post = @quote.elab_term(
    @quote.q(
      "if LENGTH(prefix)+(LENGTH(xs)+5) <= LENGTH(buf) { nw+(LENGTH(xs)+5) } else { nw }",
    ),
    ctx~,
  )
  let post_mem_h = mem_of(out_post, idx_post, nw_post)
  let res_w = @quote.elab_term(
    @quote.q(
      "(if LENGTH(prefix)+(LENGTH(xs)+5) <= LENGTH(buf) { (word(LENGTH(xs)+5) : Word[32]) } else { word(4294967294) })",
    ),
    ctx~,
  )
  let pre = src_body_pre(s, args, params, zeros_tm, req, pre_mem_h)
  let post = src_body_post(s, res_w, post_mem_h, ensures=zfact)

  let ops = @basics.dest_list(basic_block_func.code_term()).to_array()
  let l = @lists.thm
  let w = @words.thm
  let a = @arith.thm

  let s0_post = s.join_stack([zero_w], regs0, req, pre_mem_h)
  let s0 = src_fragment(
    "src_bb_store_mode",
    domain_vars + [args],
    post,
    pre,
    [ops[0]],
    s0_post,
    [post],
    [],
  )
  let exact_entry = s.exact_st(regs0, req, pre_mem_h)
  let s1 = src_empty_frag(post, exact_entry, [exact_entry, post])
    .src_if_const(
      exact_entry,
      ops[1],
      0,
      seq([rw([thm("st")]), src_enter(), arw([])]),
    )
    .src_pre(
      s0_post,
      seq([rw([thm("st"), l("APPEND")]), src_enter(), arw([])]),
    )

  let regs_ok = regs0.copy()
  regs_ok[9] = @quote.elab_term(
    @quote.q("(word(LENGTH(xs)+5) : Word[32])"),
    ctx~,
  )
  let req_ok = src_conjs([
    req,
    @quote.elab_term(
      @quote.q("LENGTH(prefix)+(LENGTH(xs)+5) <= LENGTH(buf)"),
      ctx~,
    ),
  ])
  let begin_tac = seq([
    both([
      thm("val_ugt"),
      thm("wasm_bool_zero"),
      @equal.gsym(w("WORD_ADD")),
      @logic.arith_q(@quote.q("∀ x : Num, ∀ y : Num, (x > y) == (y < x)")),
    ]),
    val_words_tac(),
  ])
  let short_vc = seq([
    src_return_value(),
    begin_tac,
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q("!(LENGTH(prefix)+(LENGTH(xs)+5) <= LENGTH(buf))"),
        ctx~,
      ),
      @int.asm_arith_tac,
    ),
    take_star(),
    arw(star_rules()),
  ])
  let s2 = src_fragment(
    "src_bb_store_preflight",
    domain_vars,
    post,
    exact_entry,
    ops[2:10].to_owned(),
    s.join(regs_ok, req_ok, pre_mem_h),
    [post],
    [short_vc, seq([begin_tac, arw([]), @int.asm_arith_tac])],
  )

  let write_vc = seq([
    arw([]),
    src_get_fact_q(
      "enc_dest",
      [@quote.q("dst"), @quote.q("LENGTH(prefix)")],
      ctx~,
      tac=@int.asm_arith_tac,
    ),
    arw([l("LENGTH_APPEND"), l("LENGTH")]),
    @int.asm_arith_tac,
  ])
  let nz_tac = seq([
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@equal.gsym(w("VAL_EQ"))]))),
    val_words_tac(),
  ])
  let copy_vc = seq([
    arw([]),
    nz_tac,
    src_get_fact_q(
      "enc_dest",
      [@quote.q("dst"), @quote.q("LENGTH(prefix)")],
      ctx~,
      tac=@int.asm_arith_tac,
    ),
    src_get_fact_q(
      "enc_dest",
      [@quote.q("word_add(dst,word(LENGTH(prefix)))"), @quote.q("5")],
      ctx~,
      tac=@int.asm_arith_tac,
    ),
    arw([l("LENGTH_APPEND"), l("LENGTH")]),
    @int.asm_arith_tac,
  ])
  let join_vc = seq([
    arw([]),
    src_get_fact_q(
      "enc_sub",
      [@quote.q("65535"), @quote.q("LENGTH(xs)")],
      ctx~,
    ),
    take_star(),
    arw(
      bytes_rules() +
      [thm("store_block"), thm("store_header"), thm("store_le16")],
    ),
    val_words_tac(),
    calc(),
    rw(star_rules()),
  ])
  let sub_65535_0 = @bool.mp(
    @proofutil.at_q("enc_sub", [@quote.q("65535"), @quote.q("0")]),
    @logic.arith_q(@quote.q("0 <= 65535")),
  )
  let empty_vc = seq([
    arw([]),
    nz_tac,
    @tactics.subgoal_then(
      @quote.elab_term(@quote.q("xs == NIL"), ctx~),
      t => @tactics.subst_all_tac(t),
    ),
    @tactics.first(
      @list.List([
        solve(seq([rw([@equal.gsym(l("LENGTH_EQ_NIL"))]), @int.asm_arith_tac])),
        seq([
          take_star(),
          rw(
            bytes_rules() +
            [
              sub_65535_0,
              thm("store_block"),
              thm("store_header"),
              thm("store_le16"),
            ],
          ),
          val_words_tac(),
          calc(),
          both([l("LENGTH"), a("ADD_CLAUSES")] + star_rules()),
          @tactics.disch_tac,
          arw([]),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  ])
  let s3 = src_fragment(
    "src_bb_store_payload",
    domain_vars,
    post,
    s.join(regs_ok, req_ok, pre_mem_h),
    ops[10:35].to_owned(),
    s.join(regs_ok, req_ok, mem_of(written_tm, idx, nw)),
    [post],
    Array::make(5, write_vc) + [copy_vc, join_vc, empty_vc],
    rules=store_rules,
  )
  let s4 = src_fragment(
    "src_bb_store_commit",
    domain_vars,
    post,
    s.join(regs_ok, req_ok, mem_of(written_tm, idx, nw)),
    ops[35:].to_owned(),
    post,
    [post],
    [
      seq([
        take_star(),
        arw([@equal.gsym(w("WORD_ADD"))] + star_rules()),
      ]),
    ],
    rules=store_rules,
  )
  let frag = s0.src_then(s1).src_then(s2).src_then(s3).src_then(s4)
  close_source_body(
    "deflate_basic_block_source_code",
    native_thm,
    zeros_thm,
    pre,
    post,
    domain_vars,
    args,
    frag,
  )
}

///|
/// Build the shared `fast_arm[20:98]` transaction + emitter fragment (`src_tx`)
/// over `basic_block_func`'s 38 locals, parameterized by free registers and
/// frame `fp`, returning via `Return` to `tx_exit`.
fn build_source_fast_transaction() -> (
  Fragment,
  Array[@kernel.Term],
  Array[@kernel.Term],
) raise {
  let s = src_state_vars()
  let l = @lists.thm
  let w = @words.thm
  let a = @arith.thm
  let sassn_ty = @kernel.type_of(src_assertion("rp"))
  let labs_v = @kernel.mk_var(
    "labs",
    @kernel.mk_type("list", @list.List([sassn_ty])),
  )
  let rp_var = src_assertion("rp")

  let v_vars = Array::makei(38, idx => src_word_var("v\{idx}"))
  let t_vars = Array::makei(38, idx => src_word_var("t\{idx}"))

  let hp = src_word_var("hp")
  let hist = src_bytes_var("hist")
  let src = src_word_var("src")
  let xs = src_bytes_var("xs")
  let dst = src_word_var("dst")
  let buf = src_bytes_var("buf")
  let work = src_word_var("work")
  let stop = src_bool_var("stop")
  let last = src_bool_var("last")
  let wire = src_bytes_var("wire")
  let prefix = src_bytes_var("prefix")
  let next = src_bytes_var("next")
  let p_bytes = src_bytes_var("p")
  let carry = src_num_var("carry")
  let rembits = src_num_var("rembits")
  let tp = src_word_var("tp")
  let ts = src_tokens_var("ts")
  let ws = src_words_var("ws")
  let pool = src_words_var("pool")
  let m0 = src_word_var("m0")
  let m1 = src_word_var("m1")
  let m2 = src_word_var("m2")
  let m3 = src_word_var("m3")
  let m4 = src_word_var("m4")
  let m5 = src_word_var("m5")
  let fp = src_frame_var()

  let r = src_num_var("r")
  let n = src_num_var("n")
  let x = src_num_var("x")
  let b = src_num_var("b")
  let avail = src_num_var("avail")
  let k = src_num_var("k")
  let m = src_num_var("m")
  let j = src_num_var("j")
  let y = src_num_var("y")
  let s_num = src_num_var("s")
  let c = src_num_var("c")
  let width = src_num_var("width")
  let extra = src_num_var("extra")
  let a_num = src_num_var("a")
  let b_num = src_num_var("b_f")
  let c_num = src_num_var("c_f")
  let d_num = src_num_var("d_f")
  let second = src_bool_var("second")
  let prev = src_word_var("prev")
  let fields_ty = @quote.elab_type(@quote.qty("List[(Num,Num)]"))
  let fields = @kernel.mk_var("fields", fields_ty)
  let tail = @kernel.mk_var("tail", fields_ty)

  let ctx = [
    s.vs, s.lc, s.gs, s.ms, s.h, labs_v, rp_var, hp, hist, src, xs, dst, buf,
    work, stop, last, wire, prefix, next, p_bytes, carry, rembits, tp, ts, ws,
    pool, m0, m1, m2, m3, m4, m5, fp, r, n, x, b, avail, k, m, j, y, s_num, c,
    width, extra, a_num, b_num, c_num, d_num, second, prev, fields, tail,
  ] + v_vars + t_vars

  let zero_w = @proofutil.word32(@proofutil.nat(0))
  let one_w = @proofutil.word32(@proofutil.nat(1))
  let full_w = @quote.elab_term(@quote.q("(word(4294967294) : Word[32])"))

  let ops = @basics.dest_list(basic_block_func.code_term()).to_array()
  let fast_arm = src_if_then_ops(ops[1])
  let if71_arms = @basics.strip_comb(fast_arm[71]).1.to_array()
  let fixed_ops = @basics.dest_list(if71_arms[1]).to_array()
  let stored_ops = @basics.dest_list(if71_arms[2]).to_array()
  let emit_loop_ops = src_block_loop_ops(fixed_ops[2])
  let drain_ops = src_block_loop_ops(emit_loop_ops[0])
  let emit_if_arms = @basics.strip_comb(emit_loop_ops[2]).1.to_array()
  let dist_ops = @basics.dest_list(emit_if_arms[1]).to_array()
  let sym_ops = @basics.dest_list(emit_if_arms[2]).to_array()
  let sym_if_arms = @basics.strip_comb(sym_ops[31]).1.to_array()
  let sym_lit_ops = @basics.dest_list(sym_if_arms[1]).to_array()
  let sym_len_ops = @basics.dest_list(sym_if_arms[2]).to_array()

  let dest_bounds_tm = @quote.elab_term(
    @quote.q(
      "LENGTH(buf) < 2147483648 && val(dst)+LENGTH(buf) <= 4294967296 && val(work)+64 <= 4294967296",
    ),
    ctx~,
  )
  // Note: `drain_loop` and `emit_loop` do not touch `work` at all; keep their
  // bounds strictly on `dst`/`buf` (`LENGTH(buf) < 2147483648 && val(dst)+LENGTH(buf) <= 4294967296`)!
  let out_bounds_tm = @quote.elab_term(
    @quote.q("LENGTH(buf) < 2147483648 && val(dst)+LENGTH(buf) <= 4294967296"),
    ctx~,
  )

  // --------------------------------------------------------------------------
  // 2a. Inner byte-drain loop (`emit_loop_ops[0]`)
  // --------------------------------------------------------------------------
  let drain_regs = () => {
    let regs = v_vars.copy()
    regs[10] = @proofutil.word32(x)
    regs[11] = @proofutil.word32(n)
    regs[30] = @quote.elab_term(
      @quote.q("word_add(dst,word(LENGTH(prefix)))"),
      ctx~,
    )
    regs
  }
  let drain_mem_h = src_stars_h(
    [@proofutil.app("enc_out", [dst, buf, prefix])],
    fp,
    s,
  )
  let drain_req = src_conjs([
    out_bounds_tm,
    @quote.elab_term(
      @quote.q(
        "LENGTH(wire) <= LENGTH(buf) && n <= 25 && x < EXP(2,n) && enc_backlog(prefix,n,x,fields,wire,carry,rembits)",
      ),
      ctx~,
    ),
  ])
  let drain_state = (cond_tm : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [prefix, n, x],
          src_conjs([
            drain_req,
            cond_tm,
            @basics.mk_eq(s.lc, @proofutil.values_term(drain_regs())),
            drain_mem_h,
          ]),
        ),
      ]),
    )
  }
  let drain_done = drain_state(@quote.elab_term(@quote.q("n < 8"), ctx~))
  let drain_dec = drain_state(
    @quote.elab_term(@quote.q("DIV(n,8) < r"), ctx~),
  )
  let drain_other_vs = Array::makei(38, idx => idx)
    .filter(idx => idx != 10 && idx != 11 && idx != 30)
    .map(idx => v_vars[idx])
  let div8 = (tm_s : @quote.Quote) => {
    @tactics.mp_tac(
      @bool.ispecl(
        @list.List([@quote.elab_term(tm_s, ctx~), @proofutil.nat(8)]),
        a("DIVISION"),
      ),
    )
  }
  let drain_test = seq([
    both([thm("val_ult"), thm("wasm_bool_zero")]),
    val_words_tac(),
  ])
  let drain_step_tac = seq([
    drain_test,
    src_get_fact_q(
      "enc_backlog_drain",
      [
        @quote.q("prefix"),
        @quote.q("n"),
        @quote.q("x"),
        @quote.q("fields"),
        @quote.q("wire"),
        @quote.q("carry"),
        @quote.q("rembits"),
      ],
      ctx~,
      tac=seq([arw([]), @int.asm_arith_tac]),
    ),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("DIV(n-8,8) < DIV(n,8)"), ctx~),
      seq([div8(@quote.q("n")), div8(@quote.q("n-8")), @int.asm_arith_tac]),
    ),
  ])
  let drain_body = src_fragment(
    "src_bb_drain_body",
    [fields, wire, carry, rembits, dst, buf, r, rp_var, fp, labs_v] +
      drain_other_vs,
    rp_var,
    drain_state(@quote.elab_term(@quote.q("DIV(n,8) == r"), ctx~)),
    drain_ops,
    drain_done,
    [drain_dec, drain_done],
    [
      @int.arith_tac,
      seq([drain_test, src_exs_term([prefix, n, x]), arw([])]),
      seq([
        drain_step_tac,
        src_get_fact_q(
          "enc_dest",
          [@quote.q("dst"), @quote.q("LENGTH(prefix)")],
          ctx~,
          tac=@int.asm_arith_tac,
        ),
        arw([]),
        @int.asm_arith_tac,
      ]),
      @int.arith_tac,
      seq([
        drain_step_tac,
        src_get_fact_q(
          "enc_drain_i32",
          [@quote.q("n"), @quote.q("x")],
          ctx~,
          tac=seq([arw([]), @int.asm_arith_tac]),
        ),
        src_get_fact_q("enc_sub", [@quote.q("n"), @quote.q("8")], ctx~),
        src_exs_term([
          @quote.elab_term(
            @quote.q("APPEND(prefix,[(word(x) : Word[8])])"),
            ctx~,
          ),
          @quote.elab_term(@quote.q("n-8"), ctx~),
          @quote.elab_term(@quote.q("DIV(x,256)"), ctx~),
        ]),
        take_star(),
        arw(
          [
            @equal.gsym(w("WORD_ADD_ASSOC")),
            @equal.gsym(w("WORD_ADD")),
            l("LENGTH_APPEND"),
            l("LENGTH"),
            @logic.arith_q(@quote.q("SUC(0) == 1")),
          ] + star_rules(),
        ),
        @tactics.disch_tac,
        arw([]),
        div8(@quote.q("n")),
        div8(@quote.q("n-8")),
        @int.asm_arith_tac,
      ]),
    ],
    rules=["enc_put"] + @logic.step_rules,
    labs_tail=labs_v,
  )
  let drain_proj = seq([
    strip(),
    arw([]),
    src_exs_term([@quote.elab_term(@quote.q("DIV(n,8)"), ctx~)]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        seq([div8(@quote.q("n")), @int.asm_arith_tac]),
        seq([src_exs_term([prefix, n, x]), arw([])]),
      ]),
    ),
  ])
  let drain_blk = drain_body
    .src_ranked(
      "src_bb_field_drain",
      r,
      @proofutil.nat(3),
      drain_state(@quote.elab_term(@quote.q("true"))),
      drain_proj,
      drain_proj,
    )
    .src_block()

  // --------------------------------------------------------------------------
  // 2b. Fixed-Huffman field selection + reversal + append (`emit_loop_ops`)
  // --------------------------------------------------------------------------
  let emit_temps = [21, 25, 32, 33, 34, 35, 36]
  let emit_regs = (tvs : Array[@kernel.Term]) => {
    let regs = v_vars.copy()
    regs[10] = @proofutil.word32(x)
    regs[11] = @proofutil.word32(n)
    regs[12] = @quote.elab_term(@quote.q("(word(LENGTH(ws)) : Word[32])"), ctx~)
    regs[14] = tp
    regs[15] = @proofutil.word32(j)
    regs[27] = prev
    regs[30] = @quote.elab_term(
      @quote.q("word_add(dst,word(LENGTH(prefix)))"),
      ctx~,
    )
    regs[37] = @proofutil.app("wasm_bool", [second])
    for idx in emit_temps {
      regs[idx] = tvs[idx]
    }
    regs
  }
  let emit_fixed_vs = Array::makei(38, idx => idx)
    .filter(
      idx =>
        idx != 10 &&
        idx != 11 &&
        idx != 12 &&
        idx != 14 &&
        idx != 15 &&
        idx != 27 &&
        idx != 30 &&
        idx != 37 &&
        !emit_temps.contains(idx),
    )
    .map(idx => v_vars[idx])
  let emit_table_tm = @quote.elab_term(
    @quote.q("arr(val(tp),APPEND(ws,pool))"),
    ctx~,
  )
  let emit_mem_h = (out_tm : @kernel.Term) => {
    src_stars_h(
      [emit_table_tm, @proofutil.app("enc_out", [dst, buf, out_tm])],
      fp,
      s,
    )
  }
  let emit_req = src_conjs([
    out_bounds_tm,
    @quote.elab_term(
      @quote.q(
        "LENGTH(wire) <= LENGTH(buf) && val(tp)+131072 <= 4294967296 && LENGTH(ws)+LENGTH(pool) == 32768",
      ),
      ctx~,
    ),
  ])
  let emit_ready = src_conjs([
    emit_req,
    @quote.elab_term(
      @quote.q(
        "n <= 25 && x < EXP(2,n) && enc_backlog(prefix,n,x,fields,wire,carry,rembits)",
      ),
      ctx~,
    ),
  ])
  let emit_state = (
    rank_tm : @kernel.Term,
    cond_tm : @kernel.Term,
    drained : Bool,
    bind_rank : Bool,
  ) => {
    let ex_list = (if bind_rank { [m] } else { [] }) +
      [prefix, n, x, j, second, prev, fields] +
      emit_temps.map(idx => t_vars[idx])
    let hold_tm = if drained {
      @quote.elab_term(@quote.q("n < 8"), ctx~)
    } else {
      @quote.elab_term(@quote.q("true"))
    }
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          ex_list,
          src_conjs([
            emit_ready,
            @proofutil.app("enc_feed", [rank_tm, ws, j, second, prev, fields]),
            cond_tm,
            hold_tm,
            @basics.mk_eq(s.lc, @proofutil.values_term(emit_regs(t_vars))),
            emit_mem_h(prefix),
          ]),
        ),
      ]),
    )
  }
  let emit_exit = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [prev] + emit_temps.map(idx => t_vars[idx]),
        src_conjs([
          emit_req,
          @quote.elab_term(@quote.q("rembits < 8 && carry < EXP(2,rembits)"), ctx~),
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term({
              let regs = emit_regs(t_vars)
              regs[10] = @proofutil.word32(carry)
              regs[11] = @proofutil.word32(rembits)
              regs[15] = @quote.elab_term(
                @quote.q("(word(LENGTH(ws)+1) : Word[32])"),
                ctx~,
              )
              regs[30] = @quote.elab_term(
                @quote.q("word_add(dst,word(LENGTH(wire)))"),
                ctx~,
              )
              regs[37] = zero_w
              regs
            }),
          ),
          emit_mem_h(wire),
        ]),
      ),
    ]),
  )
  let emit_selected = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [
          prefix, n, x, j, second, prev, fields, m, tail, c, width, extra, y,
          t_vars[21], t_vars[25], t_vars[36],
        ],
        src_conjs([
          emit_ready,
          @quote.elab_term(
            @quote.q(
              "n < 8 && k == SUC(m) && enc_slice(c,width,extra,y,fields,tail) && enc_feed(m,ws,j,second,prev,tail)",
            ),
            ctx~,
          ),
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term({
              let regs = emit_regs(t_vars)
              regs[32] = @proofutil.word32(width)
              regs[33] = @proofutil.word32(c)
              regs[34] = @proofutil.word32(y)
              regs[35] = @proofutil.word32(extra)
              regs
            }),
          ),
          emit_mem_h(prefix),
        ]),
      ),
    ]),
  )
  let emit_dec = emit_state(
    m,
    @quote.elab_term(@quote.q("m < k"), ctx~),
    false,
    true,
  )
  let emit_scope = [
    wire, carry, rembits, dst, buf, tp, ws, pool, k, rp_var, fp, labs_v,
  ] + emit_fixed_vs

  let shifts = [1, 2, 9, 14, 19].map(sh => thm("enc_ushr_const_\{sh}"))
  let packed_abcd = @quote.elab_term(
    @quote.q("enc_pack_token(a,b_f,c_f,d_f)"),
    ctx~,
  )
  let take_unpack_tac = seq([
    src_get_fact_q(
      "enc_unpack_token",
      [@quote.q("a"), @quote.q("b_f"), @quote.q("c_f"), @quote.q("d_f")],
      ctx~,
      tac=@int.asm_arith_tac,
    ),
    both(shifts),
    @logic.use_eqs(t => {
      @basics.is_eq(t) &&
      (@logic.head_name(@equal.rhs(t)) catch { _ => "" }) == "word" &&
      ["word_and", "word_ushr"].contains(
        @logic.head_name(@equal.lhs(t)) catch { _ => "" },
      ) &&
      ["enc_pack_token", "word_ushr"].contains(
        @logic.head_name(@kernel.rand(@kernel.rator(@equal.lhs(t)))) catch {
          _ => ""
        },
      )
    }),
    arw([
      thm("val_uge"),
      thm("val_ugt"),
      thm("val_ult"),
      thm("zand_bool"),
      thm("wasm_bool_zero"),
    ]),
    val_words_tac(),
  ])
  let dist_field_tac = seq([
    take_unpack_tac,
    rw([thm("enc_dbits"), w("word_ushr")]),
    val_words_tac(),
    calc(),
    @class.asm_cases_tac(@quote.elab_term(@quote.q("c_f >= 4"), ctx~)),
    arw([]),
    src_get_fact_q(
      "enc_sub",
      [@quote.q("DIV(c_f,2)"), @quote.q("1")],
      ctx~,
      tac=@int.asm_arith_tac,
    ),
    arw([]),
  ])
  let lit_field_tac = seq([
    both([thm("val_ult"), thm("wasm_bool_zero"), thm("val_uge"), thm("zand_bool")]),
    val_words_tac(),
    arw(
      [
        thm("val_ult"),
        thm("wasm_bool_zero"),
        thm("val_uge"),
        thm("zand_bool"),
        thm("fixed_code"),
        thm("fixed_width"),
        thm("src_enc_lbits"),
      ],
    ),
    val_words_tac(),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("!(a >= 265)"), ctx~),
      @int.asm_arith_tac,
    ),
    @class.asm_cases_tac(@quote.elab_term(@quote.q("a < 144"), ctx~)),
    @tactics.first(
      @list.List([
        solve(
          seq([
            @proofutil.have_tm(
              @quote.elab_term(@quote.q("!(a >= 144)"), ctx~),
              @int.asm_arith_tac,
            ),
            arw([@wasm.thm("wasm_bool"), @equal.gsym(w("WORD_ADD"))]),
            calc(),
            rw([]),
          ]),
        ),
        seq([
          @proofutil.have_tm(
            @quote.elab_term(@quote.q("a >= 144"), ctx~),
            @int.asm_arith_tac,
          ),
          arw([@wasm.thm("wasm_bool"), @equal.gsym(w("WORD_ADD"))]),
          calc(),
          rw([]),
        ]),
      ]),
    ),
  ])
  let len_field_tac = seq([
    both([thm("val_ult"), thm("wasm_bool_zero"), thm("val_uge"), thm("zand_bool")]),
    val_words_tac(),
    arw(
      [
        thm("val_ult"),
        thm("wasm_bool_zero"),
        thm("val_uge"),
        thm("zand_bool"),
        thm("fixed_code"),
        thm("fixed_width"),
        thm("src_enc_lbits"),
      ],
    ),
    val_words_tac(),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("!(a < 144)"), ctx~),
      @int.asm_arith_tac,
    ),
    src_get_fact_q("enc_sub", [@quote.q("a"), @quote.q("256")], ctx~),
    src_get_fact_q("enc_sub", [@quote.q("a"), @quote.q("88")], ctx~),
    @class.asm_cases_tac(
      @quote.elab_term(@quote.q("a >= 265 && a < 285"), ctx~),
    ),
    @tactics.try_tac(
      seq([
        src_get_fact_q("enc_sub", [@quote.q("a"), @quote.q("261")], ctx~),
        arw([thm("enc_ushr_const_2"), w("word_ushr")]),
        val_words_tac(),
        calc(),
        arw([]),
      ]),
    ),
    @class.asm_cases_tac(@quote.elab_term(@quote.q("a < 280"), ctx~)),
    @tactics.first(
      @list.List([
        solve(
          seq([
            @proofutil.have_tm(
              @quote.elab_term(@quote.q("!(a >= 280)"), ctx~),
              @int.asm_arith_tac,
            ),
            arw([@wasm.thm("wasm_bool"), @equal.gsym(w("WORD_ADD"))]),
            calc(),
            rw([]),
          ]),
        ),
        seq([
          @proofutil.have_tm(
            @quote.elab_term(@quote.q("a >= 280"), ctx~),
            @int.asm_arith_tac,
          ),
          arw([@wasm.thm("wasm_bool"), @equal.gsym(w("WORD_ADD"))]),
          calc(),
          rw([]),
        ]),
      ]),
    ),
  ])

  let dist_in_fact = src_conjs([
    emit_ready,
    @quote.elab_term(
      @quote.q("n < 8 && second && enc_feed(k,ws,j,second,prev,fields)"),
      ctx~,
    ),
  ])
  let dist_frag = src_fragment(
    "src_bb_emit_dist",
    emit_scope +
      [prefix, n, x, j, second, prev, fields] +
      emit_temps.map(idx => v_vars[idx]),
    rp_var,
    s.join(emit_regs(v_vars), dist_in_fact, emit_mem_h(prefix)),
    dist_ops,
    emit_selected,
    [emit_selected, emit_dec, emit_exit],
    [
      seq([
        src_get_fact_q(
          "enc_feed_distance",
          [
            @quote.q("k"),
            @quote.q("ws"),
            @quote.q("j"),
            @quote.q("second"),
            @quote.q("prev"),
            @quote.q("fields"),
          ],
          ctx~,
          tac=arw([]),
        ),
        @tactics.rule_assum_tac(
          @simp.rewrite_rule(
            ths([
              @tactics.prove(
                @quote.elab_term(
                  @quote.q(
                    "(∀ a : Num, ∀ b : Num, ∀ c : Num, ∀ d : Num, enc_pack_token(a,b,c,d) == enc_pack_token(a,b,c,d))",
                  ),
                ),
                rw([]),
              ),
            ]),
          ),
        ),
        g => {
          // Rename the existential witnesses (a, b, c, d, m, tail) produced by
          // `enc_feed_distance` or instantiate directly!
          @tactics.all_tac(g)
        },
        @logic.subst_only("prev"),
        // In `enc_feed_distance`, witnesses introduced by `strip_assume_tac`
        // are named `m`, `a`, `b`, `c`, `d`, `tail`:
        src_exs_term([
          prefix,
          n,
          x,
          j,
          @quote.elab_term(@quote.q("false")),
          @quote.elab_term(@quote.q("enc_pack_token(a,b,c,d)"), ctx=[
            src_num_var("a"),
            src_num_var("b"),
            src_num_var("c"),
            src_num_var("d"),
          ]),
          fields,
          m,
          tail,
          src_num_var("c"),
          @proofutil.nat(5),
          @quote.elab_term(@quote.q("enc_dbits(c)"), ctx=[src_num_var("c")]),
          src_num_var("d"),
          v_vars[21],
          v_vars[25],
          v_vars[36],
        ]),
        arw([@wasm.thm("wasm_bool")]),
        seq([
          src_get_fact_q(
            "enc_unpack_token",
            [@quote.q("a"), @quote.q("b"), @quote.q("c"), @quote.q("d")],
            ctx=[
              src_num_var("a"),
              src_num_var("b"),
              src_num_var("c"),
              src_num_var("d"),
            ],
            tac=@int.asm_arith_tac,
          ),
          both(shifts),
          @logic.use_eqs(t => {
            @basics.is_eq(t) &&
            (@logic.head_name(@equal.rhs(t)) catch { _ => "" }) == "word" &&
            ["word_and", "word_ushr"].contains(
              @logic.head_name(@equal.lhs(t)) catch { _ => "" },
            ) &&
            ["enc_pack_token", "word_ushr"].contains(
              @logic.head_name(@kernel.rand(@kernel.rator(@equal.lhs(t)))) catch {
                _ => ""
              },
            )
          }),
          arw([
            thm("val_uge"),
            thm("val_ugt"),
            thm("val_ult"),
            thm("zand_bool"),
            thm("wasm_bool_zero"),
          ]),
          val_words_tac(),
          rw([thm("enc_dbits"), w("word_ushr")]),
          val_words_tac(),
          calc(),
          @class.asm_cases_tac(
            @quote.elab_term(@quote.q("c >= 4"), ctx=[src_num_var("c")]),
          ),
          @tactics.conv_tac(@words.word_reduce_conv),
          arw([]),
          src_get_fact_q(
            "enc_sub",
            [@quote.q("DIV(c,2)"), @quote.q("1")],
            ctx=[src_num_var("c")],
            tac=@int.asm_arith_tac,
          ),
          @tactics.conv_tac(@words.word_reduce_conv),
          arw([]),
        ]),
      ]),
    ],
    rules=["enc_select"] + store_rules,
    labs_tail=labs_v,
  )
  ignore(dist_field_tac)

  // `sym_ops[:8]` -> `emit_loaded` (with `local 27 == enc_pack_token(a,b_f,c_f,d_f)`):
  let sym_in_fact = src_conjs([
    emit_ready,
    @quote.elab_term(
      @quote.q("n < 8 && !second && enc_feed(k,ws,j,second,prev,fields)"),
      ctx~,
    ),
  ])
  let sym_loaded_fact = src_conjs([
    emit_ready,
    @quote.elab_term(
      @quote.q(
        (
          #|n < 8 && k == SUC(m) &&
          #|a <= 285 && b_f < 32 && c_f < 30 && d_f < 8192 &&
          #|enc_slice(fixed_code(a),fixed_width(a),enc_lbits(a),b_f,fields,tail) &&
          #|enc_feed(m,ws,j+1,a > 256,enc_pack_token(a,b_f,c_f,d_f),tail)
        ),
      ),
      ctx~,
    ),
  ])
  let sym_loaded_regs = () => {
    let regs = emit_regs(v_vars)
    regs[27] = packed_abcd
    regs[37] = zero_w
    regs
  }
  let emit_loaded_st = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [m, tail, a_num, b_num, c_num, d_num],
        src_conjs([
          sym_loaded_fact,
          @basics.mk_eq(s.lc, @proofutil.values_term(sym_loaded_regs())),
          emit_mem_h(prefix),
        ]),
      ),
    ]),
  )
  let feed_pos_tac = seq([
    src_get_fact_q(
      "enc_feed_position",
      [
        @quote.q("k"),
        @quote.q("ws"),
        @quote.q("j"),
        @quote.q("second"),
        @quote.q("prev"),
        @quote.q("fields"),
      ],
      ctx~,
      tac=arw([]),
    ),
    both([thm("wasm_bool_zero"), thm("val_ugt")]),
    val_words_tac(),
  ])
  let sym_input_vc = (sentinel : Bool) => {
    let j_cond = if sentinel {
      @quote.elab_term(@quote.q("j == LENGTH(ws)"), ctx~)
    } else {
      @quote.elab_term(@quote.q("j < LENGTH(ws)"), ctx~)
    }
    seq([
      feed_pos_tac,
      both([@equal.gsym(w("VAL_EQ"))]),
      val_words_tac(),
      @proofutil.have_tm(j_cond, @int.asm_arith_tac),
      src_get_fact_q(
        "enc_feed_symbol",
        [
          @quote.q("k"),
          @quote.q("ws"),
          @quote.q("j"),
          @quote.q("second"),
          @quote.q("prev"),
          @quote.q("fields"),
        ],
        ctx~,
        tac=seq([
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.first(
            @list.List([
              @tactics.first_assum(t => @tactics.accept_tac(t)),
              @int.asm_arith_tac,
            ]),
          ),
        ]),
      ),
      src_exs_term([
        m,
        tail,
        src_num_var("a"),
        src_num_var("b"),
        src_num_var("c"),
        src_num_var("d"),
      ]),
      if sentinel {
        @logic.subst_only("j")
      } else {
        seq([
          @proofutil.have_tm(
            @quote.elab_term(@quote.q("!(j == LENGTH(ws))"), ctx~),
            @int.asm_arith_tac,
          ),
          @tactics.pop_assum(t => both([t])),
        ])
      },
      both([l("EL_APPEND"), a("ADD_CLAUSES")]),
      arw([@wasm.thm("wasm_bool")]),
      val_words_tac(),
      arw([]),
    ])
  }
  let sym_head = src_fragment(
    "src_bb_emit_sym_load",
    emit_scope +
      [prefix, n, x, j, second, prev, fields] +
      emit_temps.map(idx => v_vars[idx]),
    rp_var,
    s.join(emit_regs(v_vars), sym_in_fact, emit_mem_h(prefix)),
    sym_ops[:8].to_owned(),
    emit_loaded_st,
    [emit_selected, emit_dec, emit_exit],
    [
      @int.arith_tac,
      seq([
        feed_pos_tac,
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("LENGTH(ws) < j"), ctx~),
          @int.asm_arith_tac,
        ),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("fields == NIL"), ctx~),
          @meson.asm_meson_tac(ths([])),
        ),
        src_get_fact_q(
          "enc_backlog_end",
          [
            @quote.q("prefix"),
            @quote.q("n"),
            @quote.q("x"),
            @quote.q("fields"),
            @quote.q("wire"),
            @quote.q("carry"),
            @quote.q("rembits"),
          ],
          ctx~,
          tac=arw([]),
        ),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("j == LENGTH(ws)+1"), ctx~),
          @int.asm_arith_tac,
        ),
        @logic.subst_only("prefix"),
        @logic.subst_only("x"),
        @logic.subst_only("n"),
        src_exs_term([prev] + emit_temps.map(idx => v_vars[idx])),
        arw([thm("enc_empty_stack"), @wasm.thm("wasm_bool")]),
      ]),
      sym_input_vc(true),
      seq([
        feed_pos_tac,
        both([@equal.gsym(w("VAL_EQ"))]),
        val_words_tac(),
        rw([l("LENGTH_APPEND")]),
        arw([]),
        @int.asm_arith_tac,
      ]),
      sym_input_vc(false),
    ],
    rules=store_rules,
    labs_tail=labs_v,
  )

  // `sym_ops[8:31]` + `sym_ops[31]` (`If(a < 256, sym_lit_ops, sym_len_ops)`):
  let sym_unpacked_regs = () => {
    let regs = sym_loaded_regs()
    regs[15] = @quote.elab_term(@quote.q("(word(j+1) : Word[32])"), ctx~)
    regs[25] = @proofutil.word32(a_num)
    regs[34] = @proofutil.word32(b_num)
    regs[35] = zero_w
    regs[37] = @quote.elab_term(@quote.q("wasm_bool(a > 256)"), ctx~)
    regs
  }
  let a_lt_256_w = @quote.elab_term(@quote.q("wasm_bool(a < 256)"), ctx~)
  let sym_mid = src_fragment(
    "src_bb_emit_sym_unpack",
    emit_scope +
      [prefix, n, x, j, fields, m, tail, a_num, b_num, c_num, d_num] +
      emit_temps.map(idx => v_vars[idx]),
    rp_var,
    s.join(sym_loaded_regs(), sym_loaded_fact, emit_mem_h(prefix)),
    sym_ops[8:31].to_owned(),
    s.join_stack([a_lt_256_w], sym_unpacked_regs(), sym_loaded_fact, emit_mem_h(prefix)),
    [emit_selected, emit_dec, emit_exit],
    [
      seq([
        take_unpack_tac,
        arw([@equal.gsym(w("WORD_ADD"))]),
      ]),
    ],
    rules=store_rules,
    labs_tail=labs_v,
  )
  let pick_sym_witnesses = seq([
    src_exs_term([
      prefix,
      n,
      x,
      @quote.elab_term(@quote.q("j+1"), ctx~),
      @quote.elab_term(@quote.q("a > 256"), ctx~),
      packed_abcd,
      fields,
      m,
      tail,
      @quote.elab_term(@quote.q("fixed_code(a)"), ctx~),
      @quote.elab_term(@quote.q("fixed_width(a)"), ctx~),
      @quote.elab_term(@quote.q("enc_lbits(a)"), ctx~),
      b_num,
      @quote.elab_term(
        @quote.q("wasm_bool(if a < 256 { a >= 144 } else { a >= 280 })"),
        ctx~,
      ),
      @proofutil.word32(a_num),
      v_vars[36],
    ]),
    arw([@equal.gsym(w("WORD_ADD"))]),
  ])
  let sym_lit_frag = src_fragment(
    "src_bb_emit_sym_lit",
    emit_scope +
      [prefix, n, x, j, fields, m, tail, a_num, b_num, c_num, d_num] +
      [21, 32, 33, 36].map(idx => v_vars[idx]),
    rp_var,
    s.join(
      sym_unpacked_regs(),
      src_conjs([sym_loaded_fact, @quote.elab_term(@quote.q("a < 256"), ctx~)]),
      emit_mem_h(prefix),
    ),
    sym_lit_ops,
    emit_selected,
    [emit_selected, emit_selected, emit_dec, emit_exit],
    [seq([pick_sym_witnesses, lit_field_tac])],
    rules=["enc_select"] + store_rules,
    labs_tail=labs_v,
  )
  let sym_len_frag = src_fragment(
    "src_bb_emit_sym_len",
    emit_scope +
      [prefix, n, x, j, fields, m, tail, a_num, b_num, c_num, d_num] +
      [21, 32, 33, 36].map(idx => v_vars[idx]),
    rp_var,
    s.join(
      sym_unpacked_regs(),
      src_conjs([sym_loaded_fact, @quote.elab_term(@quote.q("!(a < 256)"), ctx~)]),
      emit_mem_h(prefix),
    ),
    sym_len_ops,
    emit_selected,
    [emit_selected, emit_selected, emit_dec, emit_exit],
    [
      seq([pick_sym_witnesses, len_field_tac]),
      seq([pick_sym_witnesses, len_field_tac]),
    ],
    rules=["enc_select"] + store_rules,
    labs_tail=labs_v,
  )
  let sym_tail = sym_mid
    .src_then(
      src_guarded_if(
        sym_lit_frag,
        sym_len_frag,
        s.exact_st(sym_unpacked_regs(), sym_loaded_fact, emit_mem_h(prefix)),
        a_lt_256_w,
        seq([both([thm("st"), thm("wasm_bool_zero")]), src_enter(), arw([])]),
        seq([both([thm("st"), thm("wasm_bool_zero")]), src_enter(), arw([])]),
      ).src_pre(
        s.join_stack([a_lt_256_w], sym_unpacked_regs(), sym_loaded_fact, emit_mem_h(prefix)),
        seq([rw([thm("st"), l("APPEND")]), src_enter(), arw([])]),
      ),
    )
    .src_hide([m, tail, a_num, b_num, c_num, d_num])
    .src_pre(
      emit_loaded_st,
      seq([
        strip(),
        src_exs_term([m, tail, a_num, b_num, c_num, d_num]),
        arw([]),
      ]),
    )
  let sym_frag = sym_head.src_then(sym_tail)

  // `emit_loop_ops[1:3]` (`LocalGet(37), If(Empty, dist_ops, sym_ops)`):
  let drained_fact = src_conjs([
    emit_ready,
    @quote.elab_term(
      @quote.q("n < 8 && enc_feed(k,ws,j,second,prev,fields)"),
      ctx~,
    ),
  ])
  let second_w = @proofutil.app("wasm_bool", [second])
  let push_second = src_fragment(
    "src_bb_emit_test_dist",
    emit_scope +
      [prefix, n, x, j, second, prev, fields] +
      emit_temps.map(idx => v_vars[idx]),
    rp_var,
    s.join(emit_regs(v_vars), drained_fact, emit_mem_h(prefix)),
    [emit_loop_ops[1]],
    s.join_stack([second_w], emit_regs(v_vars), drained_fact, emit_mem_h(prefix)),
    [emit_dec, emit_exit],
    [],
    labs_tail=labs_v,
  )
  let emit_choose = push_second
    .src_then(
      src_guarded_if(
        dist_frag,
        sym_frag,
        s.exact_st(emit_regs(v_vars), drained_fact, emit_mem_h(prefix)),
        second_w,
        seq([both([thm("st"), thm("wasm_bool_zero")]), src_enter(), arw([])]),
        seq([both([thm("st"), thm("wasm_bool_zero")]), src_enter(), arw([])]),
      ).src_pre(
        s.join_stack([second_w], emit_regs(v_vars), drained_fact, emit_mem_h(prefix)),
        seq([rw([thm("st"), l("APPEND")]), src_enter(), arw([])]),
      ),
    )
    .src_hide(
      [prefix, n, x, j, second, prev, fields] +
      emit_temps.map(idx => v_vars[idx]),
    )
    .src_pre(
      emit_state(k, @quote.elab_term(@quote.q("true")), true, false),
      seq([
        strip(),
        src_exs_term(
          [prefix, n, x, j, second, prev, fields] +
          emit_temps.map(idx => t_vars[idx]),
        ),
        arw([]),
      ]),
    )

  // `emit_loop_ops[3:70]` (bit reversal + field append + `Br(0)`):
  let slice_tm = @quote.elab_term(
    @quote.q("enc_slice(c,width,extra,y,fields,tail)"),
    ctx~,
  )
  let open_slice_tac = seq([
    src_get_fact_q(
      "enc_backlog_slice",
      [
        @quote.q("prefix"),
        @quote.q("n"),
        @quote.q("x"),
        @quote.q("fields"),
        @quote.q("wire"),
        @quote.q("carry"),
        @quote.q("rembits"),
        @quote.q("c"),
        @quote.q("width"),
        @quote.q("extra"),
        @quote.q("y"),
        @quote.q("tail"),
      ],
      ctx~,
      tac=arw([]),
    ),
    @tactics.undisch_then(
      slice_tm,
      t => {
        let facts = @bool.conjuncts_rule(
          @simp.rewrite_rule(ths([thm("enc_slice")]))(t),
        ).to_array()
        seq(facts[:5].to_owned().map(ft => @tactics.assume_tac(ft)))
      },
    ),
    src_get_fact_q(
      "src_permutation",
      [@quote.q("c"), @quote.q("width")],
      ctx~,
      tac=arw([]),
    ),
    @tactics.assume_tac(
      @proofutil.at_q(
        "reverse_bits_bound",
        [@quote.q("width"), @quote.q("c")],
        ctx~,
      ),
    ),
  ])
  let enough_tac = seq([arw([]), @int.asm_arith_tac])
  let emit_append = src_fragment(
    "src_bb_emit_append",
    emit_scope,
    rp_var,
    emit_selected,
    emit_loop_ops[3:].to_owned(),
    emit_exit,
    [emit_dec, emit_exit],
    [
      @int.arith_tac,
      seq([
        open_slice_tac,
        src_get_fact_q(
          "enc_append_i32",
          [
            @quote.q("width"),
            @quote.q("extra"),
            @quote.q("reverse_bits(width,c)"),
            @quote.q("y"),
          ],
          ctx~,
          tac=enough_tac,
        ),
        src_get_fact_q(
          "append_bits_bound",
          [
            @quote.q("width"),
            @quote.q("extra"),
            @quote.q("reverse_bits(width,c)"),
            @quote.q("y"),
          ],
          ctx~,
          tac=enough_tac,
        ),
        src_get_fact_q(
          "enc_append_i32",
          [
            @quote.q("n"),
            @quote.q("width+extra"),
            @quote.q("x"),
            @quote.q("reverse_bits(width,c)+EXP(2,width)*y"),
          ],
          ctx~,
          tac=enough_tac,
        ),
        src_get_fact_q(
          "append_bits_bound",
          [
            @quote.q("n"),
            @quote.q("width+extra"),
            @quote.q("x"),
            @quote.q("reverse_bits(width,c)+EXP(2,width)*y"),
          ],
          ctx~,
          tac=enough_tac,
        ),
        src_exs_term([
          m,
          prefix,
          @quote.elab_term(@quote.q("n+(width+extra)"), ctx~),
          @quote.elab_term(
            @quote.q("x+EXP(2,n)*(reverse_bits(width,c)+EXP(2,width)*y)"),
            ctx~,
          ),
          j,
          second,
          prev,
          tail,
          @quote.elab_term(
            @quote.q("(word(reverse_bits(width,c)+EXP(2,width)*y) : Word[32])"),
            ctx~,
          ),
          t_vars[25],
          @proofutil.word32(width),
          @proofutil.word32(c),
          @proofutil.word32(y),
          @proofutil.word32(extra),
          @quote.elab_term(
            @quote.q("(word(reverse_bits(width,c)) : Word[32])"),
            ctx~,
          ),
        ]),
        both([thm("append_bits"), @pair.thm("FST"), @equal.gsym(w("WORD_ADD"))]),
        arw([thm("enc_empty_stack"), a("ADD1")]),
        @int.asm_arith_tac,
      ]),
    ],
    labs_tail=labs_v,
  )

  // Instantiate `drain_blk` at the top of `emit_loop_ops` (`emit_loop_ops[0]`):
  let drain_in_emit_fp = @basics.list_mk_abs(
    @list.List([s.gs, s.ms, s.h]),
    src_conjs([
      @quote.elab_term(
        @quote.q(
          "val(tp)+131072 <= 4294967296 && LENGTH(ws)+LENGTH(pool) == 32768 && enc_feed(k,ws,j,second,prev,fields)",
        ),
        ctx~,
      ),
      src_stars_h([emit_table_tm], fp, s),
    ]),
  )
  let drain_subst = @list.List(
    [
      (@quote.elab_term(@quote.q("(word(LENGTH(ws)) : Word[32])"), ctx~), v_vars[12]),
      (tp, v_vars[14]),
      (@proofutil.word32(j), v_vars[15]),
      (prev, v_vars[27]),
      (second_w, v_vars[37]),
      (drain_in_emit_fp, fp),
      (
        @lists.mk_cons(emit_dec, @lists.mk_cons(emit_exit, labs_v)),
        labs_v,
      ),
    ] + emit_temps.map(idx => (t_vars[idx], v_vars[idx])),
  )
  let norm_st = [
    thm("st"),
    @equal.gsym(thm("star_assoc")),
    thm("star_pure_r"),
    @class.thm("ETA_AX"),
  ]
  let emit_entry_fact = src_conjs([
    emit_ready,
    @proofutil.app("enc_feed", [k, ws, j, second, prev, fields]),
  ])
  let drain_in_emit = {
    safe: @equal.conv_rule(beta(), @kernel.inst_rule(drain_subst, drain_blk.safe)),
    term: @equal.conv_rule(beta(), @kernel.inst_rule(drain_subst, drain_blk.term)),
  }
    .src_pre(
      s.exact_st(emit_regs(t_vars), emit_entry_fact, emit_mem_h(prefix)),
      seq([
        rw(norm_st),
        strip(),
        arw([]),
        src_exs_term([prefix, n, x]),
        both(star_rules()),
        arw([]),
      ]),
    )
    .src_post(
      emit_state(k, @quote.elab_term(@quote.q("true")), true, false),
      seq([
        rw(norm_st),
        strip(),
        arw([]),
        src_exs_term(
          [prefix, n, x, j, second, prev, fields] +
          emit_temps.map(idx => t_vars[idx]),
        ),
        both(star_rules()),
        arw([]),
      ]),
    )
  let emit_iter = drain_in_emit
    .src_then(emit_choose)
    .src_then(emit_append)
    .src_hide(
      [prefix, n, x, j, second, prev, fields] +
      emit_temps.map(idx => t_vars[idx]),
    )
  let emit_init_st = emit_state(
    m,
    @quote.elab_term(@quote.q("m <= 2*LENGTH(ws)+1"), ctx~),
    false,
    true,
  )
  let emit_proj = seq([
    strip(),
    arw([]),
    src_exs_term([m]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([
          src_exs_term(
            [prefix, n, x, j, second, prev, fields] +
            emit_temps.map(idx => t_vars[idx]),
          ),
          arw([thm("st")]),
        ]),
      ]),
    ),
  ])
  let emit_loop_blk = emit_iter
    .src_ranked(
      "src_bb_emit_loop",
      k,
      @proofutil.nat(65537),
      emit_init_st,
      emit_proj,
      emit_proj,
    )
    .src_block()

  // --------------------------------------------------------------------------
  // 2c. Complete `fixed_ops` (`fixed_ops[0:2]` + `emit_loop_blk` + `fixed_ops[3:9]`)
  // --------------------------------------------------------------------------
  let emit_room_tm = @quote.elab_term(
    @quote.q("(last && !(rembits == 0) → LENGTH(wire) < LENGTH(buf))"),
    ctx~,
  )
  let emit_chunk_tm = @quote.elab_term(
    @quote.q(
      "(if last && !(rembits == 0) { APPEND(wire,[(word(carry) : Word[8])]) } else { wire })",
    ),
    ctx~,
  )
  let fixed_in_regs = (i_val : @kernel.Term) => {
    let regs = v_vars.copy()
    regs[7] = @proofutil.app("wasm_bool", [last])
    regs[10] = @proofutil.word32(x)
    regs[11] = @proofutil.word32(n)
    regs[12] = @quote.elab_term(@quote.q("(word(LENGTH(ws)) : Word[32])"), ctx~)
    regs[14] = tp
    regs[15] = i_val
    regs[30] = @quote.elab_term(
      @quote.q("word_add(dst,word(LENGTH(prefix)))"),
      ctx~,
    )
    regs[37] = zero_w
    regs
  }
  let fixed_in_req = src_conjs([
    emit_ready,
    @quote.elab_term(
      @quote.q("enc_feed(k,ws,0,false,v27,fields) && k <= 2*LENGTH(ws)+1"),
      ctx~,
    ),
    emit_room_tm,
  ])
  let fixed_other_vs = Array::makei(38, idx => idx)
    .filter(
      idx =>
        idx != 7 &&
        idx != 10 &&
        idx != 11 &&
        idx != 12 &&
        idx != 14 &&
        idx != 15 &&
        idx != 30 &&
        idx != 37,
    )
    .map(idx => v_vars[idx])
  let fx_start = src_fragment(
    "src_bb_fixed_start",
    [wire, carry, rembits, dst, buf, tp, ws, pool, k, prefix, n, x, fields, last, rp_var, fp, labs_v] +
      fixed_other_vs,
    rp_var,
    s.join(fixed_in_regs(v_vars[15]), fixed_in_req, emit_mem_h(prefix)),
    fixed_ops[:2].to_owned(),
    s.join(fixed_in_regs(zero_w), fixed_in_req, emit_mem_h(prefix)),
    [],
    [],
    labs_tail=labs_v,
  )
  let loop_fp2 = @basics.list_mk_abs(
    @list.List([s.gs, s.ms, s.h]),
    src_conjs([emit_room_tm, @basics.list_mk_comb(fp, @list.List([s.gs, s.ms, s.h]))]),
  )
  let loop_in_fx = {
    safe: @equal.conv_rule(
      beta(),
      @kernel.inst_rule(
        @list.List([(@proofutil.app("wasm_bool", [last]), v_vars[7]), (loop_fp2, fp)]),
        emit_loop_blk.safe,
      ),
    ),
    term: @equal.conv_rule(
      beta(),
      @kernel.inst_rule(
        @list.List([(@proofutil.app("wasm_bool", [last]), v_vars[7]), (loop_fp2, fp)]),
        emit_loop_blk.term,
      ),
    ),
  }.src_pre(
    s.join(fixed_in_regs(zero_w), fixed_in_req, emit_mem_h(prefix)),
    seq([
      rw(norm_st),
      strip(),
      arw([]),
      src_exs_term(
        [
          k,
          prefix,
          n,
          x,
          @proofutil.nat(0),
          @quote.elab_term(@quote.q("false")),
          v_vars[27],
          fields,
        ] + emit_temps.map(idx => v_vars[idx]),
      ),
      arw([@wasm.thm("wasm_bool")]),
    ]),
  )
  let fin_pre_regs = () => {
    let regs = fixed_in_regs(
      @quote.elab_term(@quote.q("(word(LENGTH(ws)+1) : Word[32])"), ctx~),
    )
    regs[10] = @proofutil.word32(carry)
    regs[11] = @proofutil.word32(rembits)
    regs[27] = prev
    regs[30] = @quote.elab_term(
      @quote.q("word_add(dst,word(LENGTH(wire)))"),
      ctx~,
    )
    for idx in emit_temps {
      regs[idx] = t_vars[idx]
    }
    regs
  }
  let fin_post_st = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [prev] + emit_temps.map(idx => t_vars[idx]),
        src_conjs([
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term({
              let regs = fin_pre_regs()
              regs[10] = @quote.elab_term(
                @quote.q("(word(if last { 0 } else { carry }) : Word[32])"),
                ctx~,
              )
              regs[11] = @quote.elab_term(
                @quote.q("(word(if last { 0 } else { rembits }) : Word[32])"),
                ctx~,
              )
              regs
            }),
          ),
          emit_mem_h(emit_chunk_tm),
        ]),
      ),
    ]),
  )
  let fin_gate = seq([
    both([thm("zand_bool"), @equal.gsym(w("VAL_EQ")), thm("wasm_bool_zero")]),
    val_words_tac(),
  ])
  let fx_finish = src_fragment(
    "src_bb_fixed_finish",
    [wire, carry, rembits, dst, buf, tp, ws, pool, last, rp_var, fp, labs_v, prev] +
      emit_temps.map(idx => t_vars[idx]) +
      emit_fixed_vs.filter(v => v != v_vars[7]),
    rp_var,
    s.join(
      fin_pre_regs(),
      src_conjs([
        emit_req,
        @quote.elab_term(@quote.q("rembits < 8 && carry < EXP(2,rembits)"), ctx~),
        emit_room_tm,
      ]),
      emit_mem_h(wire),
    ),
    fixed_ops[3:].to_owned(),
    fin_post_st,
    [],
    [
      seq([
        fin_gate,
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("LENGTH(wire) < LENGTH(buf)"), ctx~),
          @meson.asm_meson_tac(ths([])),
        ),
        src_get_fact_q(
          "enc_dest",
          [@quote.q("dst"), @quote.q("LENGTH(wire)")],
          ctx~,
          tac=@int.asm_arith_tac,
        ),
        arw([a("ADD_CLAUSES")]),
        @int.asm_arith_tac,
      ]),
      seq([
        fin_gate,
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("last && !(rembits == 0)"), ctx~),
          arw([]),
        ),
        @logic.split_conjs(),
        src_exs_term([prev] + emit_temps.map(idx => t_vars[idx])),
        src_get_fact_q(
          "enc_field_small",
          [@quote.q("rembits"), @quote.q("carry")],
          ctx~,
          tac=seq([arw([]), @int.asm_arith_tac]),
        ),
        take_star(),
        arw([w("word_zx")] + star_rules()),
        val_words_tac(),
        rw([]),
      ]),
      seq([
        fin_gate,
        src_exs_term([prev] + emit_temps.map(idx => t_vars[idx])),
        @tactics.thenl(
          @class.asm_cases_tac(last),
          @list.List([
            seq([
              @proofutil.have_tm(
                @quote.elab_term(@quote.q("rembits == 0"), ctx~),
                @meson.asm_meson_tac(ths([])),
              ),
              @proofutil.have_tm(
                @quote.elab_term(@quote.q("carry == 0"), ctx~),
                seq([
                  @tactics.undisch_tac(
                    @quote.elab_term(@quote.q("carry < EXP(2,rembits)"), ctx~),
                  ),
                  arw([]),
                  calc(),
                  @int.arith_tac,
                ]),
              ),
              take_star(),
              arw(star_rules()),
            ]),
            seq([take_star(), arw(star_rules())]),
          ]),
        ),
      ]),
    ],
    rules=["src_put_1"] + store_rules,
    labs_tail=labs_v,
  )
    .src_hide([prev] + emit_temps.map(idx => t_vars[idx]))
    .src_pre(
      @logic.triple_l_terms(@kernel.concl(loop_in_fx.safe)).2,
      seq([
        rw(norm_st),
        strip(),
        arw([]),
        src_exs_term([prev] + emit_temps.map(idx => t_vars[idx])),
        both(star_rules()),
        arw([]),
      ]),
    )
  let fixed_emit_frag = fx_start.src_then(loop_in_fx).src_then(fx_finish)

  // Wrap `fixed_emit_frag` + `fast_arm[72:97]` (6 control stores + `LocalGet(9)`):
  let dirty_words = [m0, m1, m2, m3, m4, m5]
  let fx_ctrl_fp = @basics.list_mk_abs(
    @list.List([s.gs, s.ms, s.h]),
    src_conjs([
      dest_bounds_tm,
      src_stars_h(src_controls_array(work, dirty_words), fp, s),
    ]),
  )
  let fx_with_ctrl_post = @basics.subst(
    @list.List([(work, v_vars[8]), (one_w, v_vars[29])]),
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [prev] + emit_temps.map(idx => t_vars[idx]),
          src_conjs([
            dest_bounds_tm,
            @basics.mk_eq(
              s.lc,
              @proofutil.values_term({
                let regs = fin_pre_regs()
                regs[8] = work
                regs[10] = @quote.elab_term(
                  @quote.q("(word(if last { 0 } else { carry }) : Word[32])"),
                  ctx~,
                )
                regs[11] = @quote.elab_term(
                  @quote.q("(word(if last { 0 } else { rembits }) : Word[32])"),
                  ctx~,
                )
                regs[29] = one_w
                regs
              }),
            ),
            src_stars_h(
              src_controls_array(work, dirty_words) +
              [emit_table_tm, @proofutil.app("enc_out", [dst, buf, emit_chunk_tm])],
              fp,
              s,
            ),
          ]),
        ),
      ]),
    ),
  )
  let fx_inst_subst = @list.List([
    (work, v_vars[8]),
    (one_w, v_vars[29]),
    (@lists.mk_cons(fx_with_ctrl_post, labs_v), labs_v),
    (fx_ctrl_fp, fp),
  ])
  let fx_exact_in = s.exact_st(
    {
      let regs = fixed_in_regs(v_vars[15])
      regs[8] = work
      regs[29] = one_w
      regs
    },
    src_conjs([dest_bounds_tm, fixed_in_req]),
    src_stars_h(
      src_controls_array(work, dirty_words) +
      [emit_table_tm, @proofutil.app("enc_out", [dst, buf, prefix])],
      fp,
      s,
    ),
  )
  let fx_if = {
    safe: @equal.conv_rule(beta(), @kernel.inst_rule(fx_inst_subst, fixed_emit_frag.safe)),
    term: @equal.conv_rule(beta(), @kernel.inst_rule(fx_inst_subst, fixed_emit_frag.term)),
  }
    .src_post(
      fx_with_ctrl_post,
      seq([
        rw(norm_st),
        strip(),
        arw([]),
        src_exs_term([prev] + emit_temps.map(idx => t_vars[idx])),
        both(star_rules()),
        arw([]),
      ]),
    )
    .src_if_const(
      fx_exact_in,
      fast_arm[71],
      1,
      seq([rw(norm_st), src_enter(), both(star_rules()), arw([])]),
    )
  let fx_commit_words = [
    @quote.elab_term(@quote.q("word_add(m0,v3)"), ctx~),
    @quote.elab_term(@quote.q("word_add(m1,v9)"), ctx~),
    @quote.elab_term(
      @quote.q("(word(if last { 0 } else { carry }) : Word[32])"),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q("(word(if last { 0 } else { rembits }) : Word[32])"),
      ctx~,
    ),
    @quote.elab_term(@quote.q("(word(LENGTH(ws)) : Word[32])"), ctx~),
    one_w,
  ]
  let fx_commit_post = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.values_term([v_vars[9]])),
      src_stars_h(
        src_controls_array(work, fx_commit_words) +
        [emit_table_tm, @proofutil.app("enc_out", [dst, buf, emit_chunk_tm])],
        fp,
        s,
      ),
    ]),
  )
  let fx_commit = src_fragment(
    "src_bb_fixed_commit",
    dirty_words +
      [work, last, wire, carry, rembits, dst, buf, tp, ws, pool, rp_var, fp, labs_v] +
      Array::makei(38, idx => idx)
        .filter(
          idx =>
            idx != 7 &&
            idx != 8 &&
            idx != 10 &&
            idx != 11 &&
            idx != 12 &&
            idx != 14 &&
            idx != 15 &&
            idx != 27 &&
            idx != 29 &&
            idx != 30 &&
            idx != 37 &&
            !emit_temps.contains(idx),
        )
        .map(idx => v_vars[idx]),
    rp_var,
    fx_with_ctrl_post,
    fast_arm[72:97].to_owned(),
    fx_commit_post,
    [],
    [
      seq([
        take_star(),
        both([@equal.gsym(l("APPEND_ASSOC")), l("APPEND")] + star_rules()),
        arw([]),
      ]),
    ],
    rules=store_rules,
    labs_tail=labs_v,
  )
  let fixed_full_arm = fx_if.src_then(fx_commit)

  // --------------------------------------------------------------------------
  // 2d. Stored fallback arm (`stored_ops` + `fast_arm[72:97]`)
  // --------------------------------------------------------------------------
  let st_regs = (hold_w : @kernel.Term, nb_w : @kernel.Term, p_w : @kernel.Term) => {
    let regs = v_vars.copy()
    regs[2] = src
    regs[3] = @quote.elab_term(@quote.q("(word(LENGTH(xs)) : Word[32])"), ctx~)
    regs[8] = work
    regs[9] = @quote.elab_term(
      @quote.q("(word(fast_stored_size(r,LENGTH(xs))) : Word[32])"),
      ctx~,
    )
    regs[10] = hold_w
    regs[11] = nb_w
    regs[12] = @quote.elab_term(@quote.q("(word(LENGTH(ts)) : Word[32])"), ctx~)
    regs[29] = zero_w
    regs[30] = p_w
    regs
  }
  let st_req = src_conjs([
    dest_bounds_tm,
    @quote.elab_term(
      @quote.q(
        (
          #|r < 8 && x < 256 &&
          #|LENGTH(prefix)+fast_stored_size(r,LENGTH(xs)) <= LENGTH(buf) &&
          #|0 < LENGTH(xs) && LENGTH(xs) <= 32768 && val(src)+LENGTH(xs) <= 4294967296
        ),
      ),
      ctx~,
    ),
  ])
  let st_mem_h = (ws_ctrl : Array[@kernel.Term], out_tm : @kernel.Term) => {
    src_stars_h(
      [
        @proofutil.app("enc_out", [dst, buf, out_tm]),
        @proofutil.app("pts", [@proofutil.app("val", [src]), xs]),
      ] + src_controls_array(work, ws_ctrl),
      fp,
      s,
    )
  }
  let st_padded = @quote.elab_term(
    @quote.q(
      "(if 5 < r { APPEND(APPEND(prefix,[(word(x) : Word[8])]),[word(0)]) } else { APPEND(prefix,[(word(x) : Word[8])]) })",
    ),
    ctx~,
  )
  let st_ptr_w = @quote.elab_term(
    @quote.q("word_add(dst,word(LENGTH(prefix)+(if 5 < r { 1 } else { 0 })))"),
    ctx~,
  )
  let st_wire = @quote.elab_term(
    @quote.q(
      "APPEND(if 5 < r { APPEND(APPEND(prefix,[(word(x) : Word[8])]),[word(0)]) } else { APPEND(prefix,[(word(x) : Word[8])]) },APPEND(store_le16(LENGTH(xs)),APPEND(store_le16(65535-LENGTH(xs)),xs)))",
    ),
    ctx~,
  )
  let st_other_vs = Array::makei(38, idx => idx)
    .filter(
      idx =>
        idx != 2 &&
        idx != 3 &&
        idx != 8 &&
        idx != 9 &&
        idx != 10 &&
        idx != 11 &&
        idx != 12 &&
        idx != 29 &&
        idx != 30,
    )
    .map(idx => v_vars[idx])
  let st_vars = dirty_words +
    [work, ts, src, xs, r, x, dst, buf, prefix, rp_var, fp, labs_v] +
    st_other_vs
  let st_post_body = s.join(
    st_regs(zero_w, zero_w, st_ptr_w),
    src_conjs([
      dest_bounds_tm,
      @quote.elab_term(
        @quote.q("LENGTH(APPEND(if 5 < r { APPEND(APPEND(prefix,[(word(x) : Word[8])]),[word(0)]) } else { APPEND(prefix,[(word(x) : Word[8])]) },APPEND(store_le16(LENGTH(xs)),APPEND(store_le16(65535-LENGTH(xs)),xs)))) == LENGTH(prefix)+fast_stored_size(r,LENGTH(xs))"),
        ctx~,
      ),
    ]),
    st_mem_h(dirty_words, st_wire),
  )
  let size_rw = [
    thm("fast_stored_size"),
    l("LENGTH_APPEND"),
    l("LENGTH"),
    thm("enc_le16_length"),
  ]
  let r3_gt8 = @logic.arith_q(@quote.q("∀ r : Num, (r+3 > 8) == (5 < r)"))
  let st_gate = seq([
    both([
      thm("val_ugt"),
      thm("wasm_bool_zero"),
      thm("fast_stored_size"),
    ]),
    val_words_tac(),
    both([r3_gt8]),
  ])
  let add_rws = [@equal.gsym(w("WORD_ADD_ASSOC")), @equal.gsym(w("WORD_ADD"))]
  let st_aligned = seq([
    st_gate,
    take_star(),
    arw(add_rws + [w("word_zx"), a("ADD_CLAUSES")] + star_rules()),
    val_words_tac(),
    arw([]),
  ])
  let st0 = src_fragment(
    "src_bb_stored_align",
    st_vars,
    rp_var,
    s.join(
      st_regs(
        @proofutil.word32(x),
        @quote.elab_term(@quote.q("(word(r+3) : Word[32])"), ctx~),
        @quote.elab_term(@quote.q("word_add(dst,word(LENGTH(prefix)))"), ctx~),
      ),
      st_req,
      st_mem_h(dirty_words, prefix),
    ),
    stored_ops[:7].to_owned(),
    s.join(
      st_regs(
        @proofutil.word32(x),
        @quote.elab_term(@quote.q("(word(r+3) : Word[32])"), ctx~),
        st_ptr_w,
      ),
      st_req,
      st_mem_h(dirty_words, st_padded),
    ),
    [st_post_body],
    [
      seq([
        both([thm("fast_stored_size")]),
        src_get_fact_q(
          "enc_dest",
          [@quote.q("dst"), @quote.q("LENGTH(prefix)")],
          ctx~,
          tac=@int.asm_arith_tac,
        ),
        arw([]),
        @int.asm_arith_tac,
      ]),
      seq([
        st_gate,
        arw([]),
        src_get_fact_q(
          "enc_dest",
          [@quote.q("dst"), @quote.q("LENGTH(prefix)+1")],
          ctx~,
          tac=seq([arw(size_rw), @int.asm_arith_tac]),
        ),
        arw(add_rws + size_rw),
        @int.asm_arith_tac,
      ]),
      st_aligned,
      st_aligned,
    ],
    rules=store_rules,
    labs_tail=labs_v,
  )
  let st_setup = seq([
    both([thm("fast_stored_size")]),
    src_get_fact_q(
      "enc_dest",
      [
        @quote.q("dst"),
        @quote.q("LENGTH(prefix)+(if 5 < r { 1 } else { 0 })"),
      ],
      ctx~,
      tac=seq([
        @class.asm_cases_tac(@quote.elab_term(@quote.q("5 < r"), ctx~)),
        arw([thm("fast_stored_size")]),
        @int.asm_arith_tac,
      ]),
    ),
    src_get_fact_q("enc_sub", [@quote.q("65535"), @quote.q("LENGTH(xs)")], ctx~),
    arw([]),
    val_words_tac(),
  ])
  let st_lengths = seq([
    @class.asm_cases_tac(@quote.elab_term(@quote.q("5 < r"), ctx~)),
    both(size_rw),
    arw(size_rw),
    @int.asm_arith_tac,
  ])
  let st1 = src_fragment(
    "src_bb_stored_copy",
    st_vars,
    rp_var,
    s.join(
      st_regs(
        @proofutil.word32(x),
        @quote.elab_term(@quote.q("(word(r+3) : Word[32])"), ctx~),
        st_ptr_w,
      ),
      st_req,
      st_mem_h(dirty_words, st_padded),
    ),
    stored_ops[7:].to_owned(),
    st_post_body,
    [st_post_body],
    [
      seq([st_setup, st_lengths]),
      seq([st_setup, st_lengths]),
      seq([
        st_setup,
        src_get_fact_q(
          "enc_dest",
          [
            @quote.q(
              "word_add(dst,word(LENGTH(prefix)+(if 5 < r { 1 } else { 0 })))",
            ),
            @quote.q("5"),
          ],
          ctx~,
          tac=seq([arw([]), st_lengths]),
        ),
        arw([]),
        st_lengths,
      ]),
      seq([
        src_get_fact_q(
          "enc_sub",
          [@quote.q("65535"), @quote.q("LENGTH(xs)")],
          ctx~,
        ),
        take_star(),
        arw([@equal.gsym(l("APPEND_ASSOC"))] + star_rules()),
        val_words_tac(),
        @tactics.disch_tac,
        arw([]),
        st_lengths,
      ]),
    ],
    rules=["enc_put16"] + store_rules,
    labs_tail=labs_v,
  )
  let st_exact_in = s.exact_st(
    st_regs(
      @proofutil.word32(x),
      @quote.elab_term(@quote.q("(word(r+3) : Word[32])"), ctx~),
      @quote.elab_term(@quote.q("word_add(dst,word(LENGTH(prefix)))"), ctx~),
    ),
    st_req,
    st_mem_h(dirty_words, prefix),
  )
  let st_if = st0
    .src_then(st1)
    .src_if_const(st_exact_in, fast_arm[71], 0, seq([rw([thm("st")]), src_enter(), arw([])]))
  let st_commit_words = [
    @quote.elab_term(@quote.q("word_add(m0,word(LENGTH(xs)))"), ctx~),
    @quote.elab_term(
      @quote.q("word_add(m1,word(fast_stored_size(r,LENGTH(xs))))"),
      ctx~,
    ),
    zero_w,
    zero_w,
    @quote.elab_term(@quote.q("(word(LENGTH(ts)) : Word[32])"), ctx~),
    zero_w,
  ]
  let st_commit_post = s.bind(
    src_conjs([
      @basics.mk_eq(
        s.vs,
        @proofutil.values_term([
          @quote.elab_term(
            @quote.q("(word(fast_stored_size(r,LENGTH(xs))) : Word[32])"),
            ctx~,
          ),
        ]),
      ),
      @quote.elab_term(
        @quote.q(
          "LENGTH(APPEND(if 5 < r { APPEND(APPEND(prefix,[(word(x) : Word[8])]),[word(0)]) } else { APPEND(prefix,[(word(x) : Word[8])]) },APPEND(store_le16(LENGTH(xs)),APPEND(store_le16(65535-LENGTH(xs)),xs)))) == LENGTH(prefix)+fast_stored_size(r,LENGTH(xs))",
        ),
        ctx~,
      ),
      st_mem_h(st_commit_words, st_wire),
    ]),
  )
  let st_commit = src_fragment(
    "src_bb_stored_commit",
    st_vars,
    rp_var,
    st_post_body,
    fast_arm[72:97].to_owned(),
    st_commit_post,
    [],
    [
      seq([
        take_star(),
        both([@equal.gsym(l("APPEND_ASSOC")), l("APPEND")] + star_rules()),
        arw([]),
      ]),
    ],
    rules=store_rules,
    labs_tail=labs_v,
  )
  let stored_full_arm = st_if.src_then(st_commit)

  // --------------------------------------------------------------------------
  // 2e. Combine `fixed_full_arm` and `stored_full_arm` via `src_combine_cases`
  //     (`commit_plan` covering `fast_arm[71:97]`)
  // --------------------------------------------------------------------------
  let fast_choice_tm = @quote.elab_term(
    @quote.q("fast_use_fixed(rembits,LENGTH(xs),enc_price(ts))"),
    ctx~,
  )
  let block_charge_tm = @quote.elab_term(
    @quote.q("FST(fast_cost(stop,rembits,LENGTH(xs),enc_price(ts)))"),
    ctx~,
  )
  let hand_bits_tm = @quote.elab_term(
    @quote.q("carry+EXP(2,rembits)*((if stop { 1 } else { 0 })+2)"),
    ctx~,
  )
  let store_joined_tm = @quote.elab_term(
    @quote.q("carry+EXP(2,rembits)*(if stop { 1 } else { 0 })"),
    ctx~,
  )
  let block_tag_tm = @quote.elab_term(
    @quote.q(
      "(if fast_use_fixed(rembits,LENGTH(xs),enc_price(ts)) { carry+EXP(2,rembits)*((if stop { 1 } else { 0 })+2) } else { carry+EXP(2,rembits)*(if stop { 1 } else { 0 }) })",
    ),
    ctx~,
  )
  let block_tape_tm = @quote.elab_term(
    @quote.q("arr(val(tp),APPEND(MAP(enc_token_word,ts),pool))"),
    ctx~,
  )
  let commit_mem_h = (ws_ctrl : Array[@kernel.Term], out_tm : @kernel.Term) => {
    src_stars_h(
      src_controls_array(work, ws_ctrl) +
      [
        block_tape_tm,
        @proofutil.app("pts", [@proofutil.app("val", [src]), xs]),
        @proofutil.app("enc_out", [dst, buf, out_tm]),
      ],
      fp,
      s,
    )
  }
  let commit_regs = () => {
    let regs = v_vars.copy()
    regs[2] = src
    regs[3] = @quote.elab_term(@quote.q("(word(LENGTH(xs)) : Word[32])"), ctx~)
    regs[7] = @proofutil.app("wasm_bool", [stop])
    regs[8] = work
    regs[9] = @proofutil.word32(block_charge_tm)
    regs[10] = @proofutil.word32(block_tag_tm)
    regs[11] = @quote.elab_term(@quote.q("(word(rembits+3) : Word[32])"), ctx~)
    regs[12] = @quote.elab_term(@quote.q("(word(LENGTH(ts)) : Word[32])"), ctx~)
    regs[14] = tp
    regs[29] = @proofutil.app("wasm_bool", [fast_choice_tm])
    regs[30] = @quote.elab_term(
      @quote.q("word_add(dst,word(LENGTH(wire)))"),
      ctx~,
    )
    regs[37] = zero_w
    regs
  }
  let hand_ready_tm = @quote.elab_term(
    @quote.q(
      "enc_scan(hist,xs,LENGTH(xs),ts) && LENGTH(xs) <= 32768 && rembits < 8 && carry < EXP(2,rembits)",
    ),
    ctx~,
  )
  let block_room_tm = @quote.elab_term(
    @quote.q(
      "LENGTH(wire)+FST(fast_cost(stop,rembits,LENGTH(xs),enc_price(ts))) <= LENGTH(buf)",
    ),
    ctx~,
  )
  let block_checked_tm = src_conjs([
    hand_ready_tm,
    block_room_tm,
    dest_bounds_tm,
    @quote.elab_term(
      @quote.q(
        "val(src)+LENGTH(xs) <= 4294967296 && val(tp)+131072 <= 4294967296 && LENGTH(ts)+LENGTH(pool) == 32768",
      ),
      ctx~,
    ),
    @proofutil.app("<", [
      block_tag_tm,
      @quote.elab_term(@quote.q("EXP(2,rembits+3)"), ctx~),
    ]),
  ])
  let commit_before = s.join_stack(
    [@proofutil.app("wasm_bool", [fast_choice_tm])],
    commit_regs(),
    block_checked_tm,
    commit_mem_h(dirty_words, wire),
  )
  let commit_words_out = [
    @quote.elab_term(@quote.q("word_add(m0,word(LENGTH(xs)))"), ctx~),
    @basics.list_mk_icomb(
      "word_add",
      @list.List([m1, @proofutil.word32(block_charge_tm)]),
    ),
    @proofutil.word32(y),
    @proofutil.word32(s_num),
    @quote.elab_term(@quote.q("(word(LENGTH(ts)) : Word[32])"), ctx~),
    @proofutil.app("wasm_bool", [fast_choice_tm]),
  ]
  let fast_plan_tm = @quote.elab_term(
    @quote.q("enc_plan(hist,xs,wire,carry,rembits,stop,ts,next,y,s)"),
    ctx~,
  )
  let commit_exit_st = s.bind(
    src_conjs([
      @basics.mk_eq(
        s.vs,
        @proofutil.values_term([@proofutil.word32(block_charge_tm)]),
      ),
      src_exs(
        [next, y, s_num],
        src_conjs([fast_plan_tm, commit_mem_h(commit_words_out, next)]),
      ),
    ]),
  )

  let c_regs = commit_regs()
  let c_reg_pairs = Array::makei(38, idx => idx)
    .filter(idx => c_regs[idx] != v_vars[idx])
    .map(idx => (c_regs[idx], v_vars[idx]))
  let fixed_plan_out = [
    @quote.elab_term(
      @quote.q("(if stop && !(s == 0) { APPEND(p,[word(y)]) } else { p })"),
      ctx~,
    ),
    @quote.elab_term(@quote.q("(if stop { 0 } else { y })"), ctx~),
    @quote.elab_term(@quote.q("(if stop { 0 } else { s })"), ctx~),
  ]
  let fixed_bind_fp = @basics.list_mk_abs(
    @list.List([s.gs, s.ms, s.h]),
    src_conjs([
      fast_choice_tm,
      @proofutil.app(
        "enc_plan",
        [hist, xs, wire, carry, rembits, stop, ts] + fixed_plan_out,
      ),
      src_stars_h(
        [@proofutil.app("pts", [@proofutil.app("val", [src]), xs])],
        fp,
        s,
      ),
    ]),
  )
  let fixed_subst = @list.List(
    c_reg_pairs +
    [
      (
        @quote.elab_term(@quote.q("MAP(enc_token_word,ts)"), ctx~),
        ws,
      ),
      (@quote.elab_term(@quote.q("enc_passes(ts)"), ctx~), k),
      (
        @quote.elab_term(
          @quote.q("APPEND(token_stream(ts),[(7,0)])"),
          ctx~,
        ),
        fields,
      ),
      (stop, last),
      (wire, prefix),
      (@quote.elab_term(@quote.q("rembits+3"), ctx~), n),
      (hand_bits_tm, x),
      (p_bytes, wire),
      (y, carry),
      (s_num, rembits),
      (fixed_bind_fp, fp),
    ],
  )
  let yes_commit = {
    safe: @equal.conv_rule(beta(), @kernel.inst_rule(fixed_subst, fixed_full_arm.safe)),
    term: @equal.conv_rule(beta(), @kernel.inst_rule(fixed_subst, fixed_full_arm.term)),
  }
    .src_post(
      commit_exit_st,
      seq([
        rw(norm_st),
        strip(),
        arw([l("LENGTH_MAP"), @wasm.thm("wasm_bool")]),
        src_exs_term(fixed_plan_out),
        both([l("LENGTH_MAP")] + star_rules()),
        arw([]),
      ]),
    )
    .src_hide([p_bytes, y, s_num])
    .src_pre(
      commit_before,
      seq([
        rw(norm_st),
        strip(),
        src_get_fact_q(
          "enc_writer_target",
          [
            @quote.q("hist"),
            @quote.q("xs"),
            @quote.q("wire"),
            @quote.q("carry"),
            @quote.q("rembits"),
            @quote.q("stop"),
            @quote.q("ts"),
            @quote.q("LENGTH(buf)"),
            @quote.q("v27"),
          ],
          ctx~,
          tac=seq([
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first_assum(t => @tactics.accept_tac(t)),
          ]),
        ),
        src_exs_term([p_bytes, y, s_num]),
        both([l("LENGTH_MAP"), thm("enc_feed_end")] + star_rules()),
        arw([@wasm.thm("wasm_bool"), thm("enc_feed_end")]),
        @int.asm_arith_tac,
      ]),
      assuming=fast_choice_tm,
    )

  let store_wire_plan = @quote.elab_term(
    @quote.q(
      "APPEND(enc_padded(wire,rembits,carry+EXP(2,rembits)*(if stop { 1 } else { 0 })),APPEND(store_le16(LENGTH(xs)),APPEND(store_le16(65535-LENGTH(xs)),xs)))",
    ),
    ctx~,
  )
  let stored_plan_out = [store_wire_plan, @proofutil.nat(0), @proofutil.nat(0)]
  let no_choice_tm = @bool.mk_neg(fast_choice_tm)
  let stored_bind_fp = @basics.list_mk_abs(
    @list.List([s.gs, s.ms, s.h]),
    src_conjs([
      no_choice_tm,
      @proofutil.app(
        "enc_plan",
        [hist, xs, wire, carry, rembits, stop, ts] + stored_plan_out,
      ),
      src_stars_h([block_tape_tm], fp, s),
    ]),
  )
  let stored_subst = @list.List(
    c_reg_pairs +
    [
      (wire, prefix),
      (rembits, r),
      (store_joined_tm, x),
      (stored_bind_fp, fp),
    ],
  )
  let cost_eq_tac = @proofutil.have_tm(
    @quote.elab_term(
      @quote.q(
        "FST(fast_cost(stop,rembits,LENGTH(xs),enc_price(ts))) == fast_stored_size(rembits,LENGTH(xs))",
      ),
      ctx~,
    ),
    arw([thm("fast_cost"), @pair.thm("FST")]),
  )
  let no_commit = {
    safe: @equal.conv_rule(beta(), @kernel.inst_rule(stored_subst, stored_full_arm.safe)),
    term: @equal.conv_rule(beta(), @kernel.inst_rule(stored_subst, stored_full_arm.term)),
  }
    .src_post(
      commit_exit_st,
      seq([
        rw(norm_st),
        strip(),
        cost_eq_tac,
        arw([@wasm.thm("wasm_bool")]),
        src_exs_term(stored_plan_out),
        both(
          [
            thm("enc_padded"),
            @equal.gsym(l("APPEND_ASSOC")),
            l("APPEND"),
            l("LENGTH_MAP"),
          ] + star_rules(),
        ),
        arw([]),
      ]),
    )
    .src_pre(
      commit_before,
      seq([
        rw(norm_st),
        strip(),
        src_get_fact_q(
          "enc_fallback_nonempty",
          [@quote.q("hist"), @quote.q("xs"), @quote.q("ts"), @quote.q("rembits")],
          ctx~,
          tac=seq([
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first_assum(t => @tactics.accept_tac(t)),
          ]),
        ),
        src_get_fact_q(
          "enc_store_header",
          [@quote.q("rembits"), @quote.q("carry"), @quote.q("stop")],
          ctx~,
          tac=seq([
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first_assum(t => @tactics.accept_tac(t)),
          ]),
        ),
        cost_eq_tac,
        @tactics.undisch_tac(block_room_tm),
        @tactics.undisch_tac(
          @proofutil.app("<", [
            block_tag_tm,
            @quote.elab_term(@quote.q("EXP(2,rembits+3)"), ctx~),
          ]),
        ),
        both(star_rules()),
        arw([
          @wasm.thm("wasm_bool"),
          thm("enc_plan"),
          @equal.gsym(l("APPEND_ASSOC")),
        ]),
        strip(),
        arw([]),
        @int.asm_arith_tac,
      ]),
      assuming=no_choice_tm,
    )
  let commit_plan = src_combine_cases(fast_choice_tm, yes_commit, no_commit)

  // --------------------------------------------------------------------------
  // 2f. Pricing + capacity preflight + 3-bit header (`fast_arm[20:71]`) +
  //     `commit_plan` + `Return` (`fast_arm[97]`)
  // --------------------------------------------------------------------------
  let sel_regs = (
    r9 : @kernel.Term,
    r10 : @kernel.Term,
    r11 : @kernel.Term,
    r28 : @kernel.Term,
    r29 : @kernel.Term,
    r30 : @kernel.Term,
  ) => {
    let regs = v_vars.copy()
    regs[3] = @proofutil.word32(n)
    regs[5] = @proofutil.word32(avail)
    regs[7] = @proofutil.app("wasm_bool", [last])
    regs[9] = r9
    regs[10] = r10
    regs[11] = r11
    regs[28] = r28
    regs[29] = r29
    regs[30] = r30
    regs
  }
  let sel_req = @quote.elab_term(
    @quote.q(
      "n <= 32768 && r < 8 && b <= 1048586 && x < EXP(2,r) && avail < 4294967296",
    ),
    ctx~,
  )
  let needed_nb = @quote.elab_term(@quote.q("FST(fast_cost(last,r,n,b))"), ctx~)
  let fixed_nb = @quote.elab_term(@quote.q("fast_use_fixed(r,n,b)"), ctx~)
  let sel_failed = s.join_stack(
    [full_w],
    sel_regs(
      @proofutil.word32(needed_nb),
      @proofutil.word32(x),
      @proofutil.word32(r),
      @quote.elab_term(@quote.q("(word(r+b) : Word[32])"), ctx~),
      @proofutil.app("wasm_bool", [fixed_nb]),
      v_vars[30],
    ),
    @quote.elab_term(@quote.q("avail < FST(fast_cost(last,r,n,b))"), ctx~),
    @basics.list_mk_comb(fp, @list.List([s.gs, s.ms, s.h])),
  )
  let sel_other_vs = Array::makei(38, idx => idx)
    .filter(
      idx =>
        idx != 3 &&
        idx != 5 &&
        idx != 7 &&
        idx != 9 &&
        idx != 10 &&
        idx != 11 &&
        idx != 28 &&
        idx != 29 &&
        idx != 30,
    )
    .map(idx => v_vars[idx])
  let sel_vars = [n, r, b, last, x, avail, fp, labs_v, v_vars[9], v_vars[29], v_vars[30]] +
    sel_other_vs
  let price_norm = [
    @equal.gsym(w("WORD_ADD")),
    @equal.gsym(w("WORD_MUL")),
    thm("enc_scale_8"),
    thm("enc_choose_bool"),
    thm("enc_bool_add"),
    thm("wasm_bool_zero"),
    thm("val_ult"),
    thm("val_ugt"),
    @logic.arith_q(@quote.q("∀ r0 : Num, (r0 > 5) == (5 < r0)")),
  ]
  let price_shr = [
    thm("enc_shift_3"),
    a("MULT_CLAUSES"),
    a("ADD_CLAUSES"),
    @pair.thm("FST"),
  ]
  let choose_vc = seq([
    both(price_norm),
    val_words_tac(),
    both(price_norm + [a("ADD_SYM")]),
    val_words_tac(),
    both(price_norm),
    @logic.split_conjs(),
    arw([thm("fast_cost"), thm("fast_use_fixed"), thm("fast_stored_size")] + price_shr),
    @class.asm_cases_tac(last),
    arw([@wasm.thm("wasm_bool"), a("ADD_SYM")] + price_norm + price_shr),
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q("7+(b+r) < 4294967296 && b+r+7 < 4294967296 && b+r < 4294967296 && r+b+7 < 4294967296 && r+b < 4294967296"),
        ctx~,
      ),
      @int.asm_arith_tac,
    ),
    @logic.split_conjs(),
    asimp([a("ADD_SYM")] + price_shr),
  ])
  let sel_price = src_fragment(
    "src_bb_price",
    sel_vars,
    sel_failed,
    s.join(
      sel_regs(
        v_vars[9],
        @proofutil.word32(x),
        @proofutil.word32(r),
        @proofutil.word32(b),
        v_vars[29],
        v_vars[30],
      ),
      sel_req,
      @basics.list_mk_comb(fp, @list.List([s.gs, s.ms, s.h])),
    ),
    fast_arm[20:50].to_owned(),
    s.join(
      sel_regs(
        @proofutil.word32(needed_nb),
        @proofutil.word32(x),
        @proofutil.word32(r),
        @quote.elab_term(@quote.q("(word(r+b) : Word[32])"), ctx~),
        @proofutil.app("wasm_bool", [fixed_nb]),
        v_vars[30],
      ),
      sel_req,
      @basics.list_mk_comb(fp, @list.List([s.gs, s.ms, s.h])),
    ),
    [],
    [choose_vc, choose_vc],
    labs_tail=labs_v,
  )
  let preflight_check = seq([
    src_get_fact_q(
      "enc_cost_word",
      [@quote.q("n"), @quote.q("r"), @quote.q("b"), @quote.q("last")],
      ctx~,
      tac=arw([]),
    ),
    both([thm("wasm_bool_zero"), thm("val_ugt")]),
    val_words_tac(),
    arw([]),
    @int.asm_arith_tac,
  ])
  let sel_ok = src_conjs([
    sel_req,
    @quote.elab_term(@quote.q("FST(fast_cost(last,r,n,b)) <= avail"), ctx~),
  ])
  let sel_preflight = src_fragment(
    "src_bb_preflight",
    [n, r, b, last, x, avail, fp, labs_v, v_vars[30]] + sel_other_vs,
    sel_failed,
    s.join(
      sel_regs(
        @proofutil.word32(needed_nb),
        @proofutil.word32(x),
        @proofutil.word32(r),
        @quote.elab_term(@quote.q("(word(r+b) : Word[32])"), ctx~),
        @proofutil.app("wasm_bool", [fixed_nb]),
        v_vars[30],
      ),
      sel_req,
      @basics.list_mk_comb(fp, @list.List([s.gs, s.ms, s.h])),
    ),
    fast_arm[50:54].to_owned(),
    s.join(
      sel_regs(
        @proofutil.word32(needed_nb),
        @proofutil.word32(x),
        @proofutil.word32(r),
        @quote.elab_term(@quote.q("(word(r+b) : Word[32])"), ctx~),
        @proofutil.app("wasm_bool", [fixed_nb]),
        v_vars[30],
      ),
      sel_ok,
      @basics.list_mk_comb(fp, @list.List([s.gs, s.ms, s.h])),
    ),
    [],
    [seq([src_return_value(), preflight_check]), preflight_check],
    labs_tail=labs_v,
  )
  let take_hdr_bits = @quote.elab_term(
    @quote.q(
      "x+EXP(2,r)*((if last { 1 } else { 0 })+2*(if fast_use_fixed(r,n,b) { 1 } else { 0 }))",
    ),
    ctx~,
  )
  let sel_header = src_fragment(
    "src_bb_header_tag",
    [n, r, b, last, x, avail, fp, labs_v, v_vars[30]] + sel_other_vs,
    sel_failed,
    s.join(
      sel_regs(
        @proofutil.word32(needed_nb),
        @proofutil.word32(x),
        @proofutil.word32(r),
        @quote.elab_term(@quote.q("(word(r+b) : Word[32])"), ctx~),
        @proofutil.app("wasm_bool", [fixed_nb]),
        v_vars[30],
      ),
      sel_ok,
      @basics.list_mk_comb(fp, @list.List([s.gs, s.ms, s.h])),
    ),
    fast_arm[54:71].to_owned(),
    s.join_stack(
      [@proofutil.app("wasm_bool", [fixed_nb])],
      sel_regs(
        @proofutil.word32(needed_nb),
        @proofutil.word32(take_hdr_bits),
        @quote.elab_term(@quote.q("(word(r+3) : Word[32])"), ctx~),
        @quote.elab_term(@quote.q("(word(r+b) : Word[32])"), ctx~),
        @proofutil.app("wasm_bool", [fixed_nb]),
        v_vars[4],
      ),
      src_conjs([
        sel_ok,
        @proofutil.app("<", [
          take_hdr_bits,
          @quote.elab_term(@quote.q("EXP(2,r+3)"), ctx~),
        ]),
      ]),
      @basics.list_mk_comb(fp, @list.List([s.gs, s.ms, s.h])),
    ),
    [],
    [
      seq([
        src_get_fact_q(
          "enc_tag_bits",
          [
            @quote.q("x"),
            @quote.q("r"),
            @quote.q("last"),
            @quote.q("fast_use_fixed(r,n,b)"),
          ],
          ctx~,
          tac=arw([]),
        ),
        arw([@equal.gsym(w("WORD_ADD"))]),
      ]),
    ],
    labs_tail=labs_v,
  )
  let fast_select = sel_price.src_then(sel_preflight).src_then(sel_header)

  // Assemble `src_tx` (`fast_arm[20:98]`):
  let tx_valid = src_conjs([
    hand_ready_tm,
    @quote.elab_term(@quote.q("LENGTH(ts)+LENGTH(pool) == 32768"), ctx~),
  ])
  let tx_input = src_conjs([
    tx_valid,
    dest_bounds_tm,
    @quote.elab_term(
      @quote.q(
        "LENGTH(wire) <= LENGTH(buf) && val(tp)+131072 <= 4294967296 && val(src)+LENGTH(xs) <= 4294967296",
      ),
      ctx~,
    ),
  ])
  let tx_regs = () => {
    let regs = commit_regs()
    regs[4] = @quote.elab_term(
      @quote.q("word_add(dst,word(LENGTH(wire)))"),
      ctx~,
    )
    regs[5] = @quote.elab_term(
      @quote.q("(word(LENGTH(buf)-LENGTH(wire)) : Word[32])"),
      ctx~,
    )
    regs[9] = v_vars[9]
    regs[10] = @proofutil.word32(carry)
    regs[11] = @proofutil.word32(rembits)
    regs[28] = @quote.elab_term(@quote.q("(word(enc_price(ts)) : Word[32])"), ctx~)
    regs[29] = v_vars[29]
    regs[30] = v_vars[30]
    regs
  }
  let tx_exit = s.bind(
    src_exs(
      [ts, pool],
      src_conjs([
        tx_valid,
        @bool.mk_disj(
          src_conjs([
            @bool.mk_neg(block_room_tm),
            @basics.mk_eq(s.vs, @proofutil.values_term([full_w])),
            commit_mem_h(dirty_words, wire),
          ]),
          src_conjs([
            block_room_tm,
            @basics.mk_eq(
              s.vs,
              @proofutil.values_term([@proofutil.word32(block_charge_tm)]),
            ),
            src_exs(
              [next, y, s_num],
              src_conjs([fast_plan_tm, commit_mem_h(commit_words_out, next)]),
            ),
          ]),
        ),
      ]),
    ),
  )
  let t_regs = tx_regs()
  let tx_reg_pairs = Array::makei(38, idx => idx)
    .filter(idx => t_regs[idx] != v_vars[idx])
    .map(idx => (t_regs[idx], v_vars[idx]))
  let tx_extra_fp = @basics.list_mk_abs(
    @list.List([s.gs, s.ms, s.h]),
    src_conjs([tx_input, commit_mem_h(dirty_words, wire)]),
  )
  let selected_tx = {
    safe: @equal.conv_rule(
      beta(),
      @kernel.inst_rule(
        @list.List(
          tx_reg_pairs +
          [
            (@quote.elab_term(@quote.q("LENGTH(xs)"), ctx~), n),
            (@quote.elab_term(@quote.q("LENGTH(buf)-LENGTH(wire)"), ctx~), avail),
            (rembits, r),
            (@quote.elab_term(@quote.q("enc_price(ts)"), ctx~), b),
            (stop, last),
            (carry, x),
            (tx_extra_fp, fp),
          ],
        ),
        fast_select.safe,
      ),
    ),
    term: @equal.conv_rule(
      beta(),
      @kernel.inst_rule(
        @list.List(
          tx_reg_pairs +
          [
            (@quote.elab_term(@quote.q("LENGTH(xs)"), ctx~), n),
            (@quote.elab_term(@quote.q("LENGTH(buf)-LENGTH(wire)"), ctx~), avail),
            (rembits, r),
            (@quote.elab_term(@quote.q("enc_price(ts)"), ctx~), b),
            (stop, last),
            (carry, x),
            (tx_extra_fp, fp),
          ],
        ),
        fast_select.term,
      ),
    ),
  }
    .src_pre(
      s.join(t_regs, tx_input, commit_mem_h(dirty_words, wire)),
      seq([
        strip(),
        src_get_fact_q(
          "enc_scan_size",
          [@quote.q("hist"), @quote.q("xs"), @quote.q("LENGTH(xs)"), @quote.q("ts")],
          ctx~,
          tac=seq([
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first_assum(t => @tactics.accept_tac(t)),
          ]),
        ),
        arw([]),
        @int.asm_arith_tac,
      ]),
    )
    .src_returns(
      tx_exit,
      seq([
        strip(),
        src_exs_term([ts, pool]),
        arw([]),
        @tactics.disj1_tac,
        arw([]),
        @int.asm_arith_tac,
      ]),
    )
  let tx_keep_fp = @basics.list_mk_abs(
    @list.List([s.gs, s.ms, s.h]),
    src_conjs([
      tx_valid,
      block_room_tm,
      @basics.list_mk_comb(fp, @list.List([s.gs, s.ms, s.h])),
    ]),
  )
  let t_regs_after = tx_regs()
  t_regs_after[28] = @quote.elab_term(
    @quote.q("(word(rembits+enc_price(ts)) : Word[32])"),
    ctx~,
  )
  let tx_after_pairs = Array::makei(38, idx => idx)
    .filter(
      idx =>
        t_regs_after[idx] != v_vars[idx] &&
        idx != 9 &&
        idx != 10 &&
        idx != 11 &&
        idx != 29 &&
        idx != 30,
    )
    .map(idx => (t_regs_after[idx], v_vars[idx]))
  let commit_in_tx = {
    safe: @equal.conv_rule(
      beta(),
      @kernel.inst_rule(
        @list.List(tx_after_pairs + [(tx_exit, rp_var), (tx_keep_fp, fp)]),
        commit_plan.safe,
      ),
    ),
    term: @equal.conv_rule(
      beta(),
      @kernel.inst_rule(
        @list.List(tx_after_pairs + [(tx_exit, rp_var), (tx_keep_fp, fp)]),
        commit_plan.term,
      ),
    ),
  }.src_pre(
    @logic.triple_l_terms(@kernel.concl(selected_tx.safe)).2,
    seq([
      rw(norm_st[1:].to_owned()),
      strip(),
      @class.asm_cases_tac(fast_choice_tm),
      @tactics.first_x_assum(
        t => {
          if @logic.head_name(@kernel.concl(t)) == "<" {
            @tactics.mp_tac(t)
          } else {
            @tactics.no_tac
          }
        },
      ),
      arw([a("MULT_CLAUSES"), a("ADD_CLAUSES")]),
      strip(),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
  let norm_only = norm_st[1:].to_owned()
  let src_tx = selected_tx
    .src_then(commit_in_tx)
    .src_finish_return(
      seq([
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths(norm_only))),
        @logic.split_conjs(),
        src_exs_term([ts, pool]),
        arw([]),
        @tactics.try_tac(seq([@tactics.disj2_tac, arw([])])),
        src_exs_term([next, y, s_num]),
        both(star_rules()),
        arw([]),
      ]),
    )
  (src_tx, v_vars, t_vars)
}

///|
/// Mode 2 (`mode == word(2)`): standard fallback transaction after dynamic
/// rejection, reading `HD(scratch) == word(enc_price(ts))` at `work + 327744`
/// and `ncmd == word(LENGTH(ts))` in parameter 1.
fn prove_basic_block_standard_source(
  native_thm : @kernel.Thm,
  zeros_thm : @kernel.Thm,
  zeros_tm : @kernel.Term,
  src_tx : Fragment,
  v_vars : Array[@kernel.Term],
) -> @kernel.Thm raise {
  let s = src_state_vars()
  let l = @lists.thm
  let sassn_ty = @kernel.type_of(src_assertion("rp"))
  let labs_v = @kernel.mk_var(
    "labs",
    @kernel.mk_type("list", @list.List([sassn_ty])),
  )

  let hp = src_word_var("hp")
  let hist = src_bytes_var("hist")
  let src = src_word_var("src")
  let xs = src_bytes_var("xs")
  let dst = src_word_var("dst")
  let buf = src_bytes_var("buf")
  let work = src_word_var("work")
  let stop = src_bool_var("stop")
  let wire = src_bytes_var("wire")
  let carry = src_num_var("carry")
  let rembits = src_num_var("rembits")
  let m0 = src_word_var("m0")
  let m1 = src_word_var("m1")
  let m4 = src_word_var("m4")
  let m5 = src_word_var("m5")
  let zfact = src_bool_var("zfact")
  let ncmd = src_word_var("ncmd")
  let fp = src_frame_var()
  let args = src_value_var("args")

  let ts = src_tokens_var("ts")
  let pool = src_words_var("pool")
  let slots = src_words_var("slots")
  let scratch = src_words_var("scratch")
  let tape = src_words_var("tape")
  let rate = src_num_var("rate")
  let next = src_bytes_var("next")
  let y = src_num_var("y")
  let s_num = src_num_var("s")
  let tcount = src_word_var("tcount")
  let btag = src_word_var("btag")

  let domain_vars = [
    hp, hist, src, xs, dst, buf, work, stop, wire, carry, rembits, m0, m1, m4,
    m5, zfact, ncmd, fp,
  ]
  let ctx = [
    s.vs, s.lc, s.gs, s.ms, s.h, labs_v, args, ts, pool, slots, scratch, tape,
    rate, next, y, s_num, tcount, btag,
  ] + domain_vars + v_vars

  let zero_w = @proofutil.word32(@proofutil.nat(0))
  let one_w = @proofutil.word32(@proofutil.nat(1))
  let two_w = @proofutil.word32(@proofutil.nat(2))
  let params = [
    hp,
    ncmd,
    src,
    @quote.elab_term(@quote.q("(word(LENGTH(xs)) : Word[32])"), ctx~),
    @quote.elab_term(@quote.q("word_add(dst,word(LENGTH(wire)))"), ctx~),
    @quote.elab_term(@quote.q("(word(LENGTH(buf)-LENGTH(wire)) : Word[32])"), ctx~),
    two_w,
    @proofutil.app("wasm_bool", [stop]),
    work,
  ]
  let lc0 = params + Array::make(29, zero_w)

  let std_ready_tm = @quote.elab_term(
    @quote.q(
      (
        #|zfact &&
        #|LENGTH(buf) < 2147483648 && val(dst)+LENGTH(buf) <= 4294967296 && val(work)+64 <= 4294967296 &&
        #|LENGTH(wire) <= LENGTH(buf) && rembits < 8 && carry < EXP(2,rembits) &&
        #|LENGTH(hist) <= 32768 && LENGTH(xs) <= 32768 &&
        #|val(hp)+LENGTH(hist) <= 4294967296 && val(src)+LENGTH(xs) <= 4294967296 &&
        #|val(work)+360512 <= 4294967296
      ),
    ),
    ctx~,
  )
  let block_old = [
    m0,
    m1,
    @proofutil.word32(carry),
    @proofutil.word32(rembits),
    m4,
    m5,
  ]
  let tape_ptr = @quote.elab_term(@quote.q("word_add(work,word(64))"), ctx~)
  let heads_ptr = @quote.elab_term(@quote.q("word_add(work,word(131136))"), ctx~)
  let tree_ptr = @quote.elab_term(@quote.q("word_add(work,word(327744))"), ctx~)

  let cand_tape_tm = @quote.elab_term(
    @quote.q("APPEND(MAP(enc_token_word,ts),pool)"),
    ctx~,
  )
  let pre_mem_h = src_exs(
    [ts, pool, slots, scratch],
    src_conjs([
      @quote.elab_term(
        @quote.q(
          (
            #|ncmd == word(LENGTH(ts)) &&
            #|enc_scan(hist,xs,LENGTH(xs),ts) &&
            #|LENGTH(ts)+LENGTH(pool) == 32768 &&
            #|LENGTH(slots) == 16384 &&
            #|LENGTH(scratch) == 8192 &&
            #|HD(scratch) == word(enc_price(ts))
          ),
        ),
        ctx~,
      ),
      src_stars_h(
        src_controls_array(work, block_old) +
        [
          @proofutil.app("pts", [@proofutil.app("val", [hp]), hist]),
          @proofutil.app("pts", [@proofutil.app("val", [src]), xs]),
          @proofutil.app("enc_out", [dst, buf, wire]),
          @proofutil.app("arr", [@proofutil.app("val", [tape_ptr]), cand_tape_tm]),
          @proofutil.app("arr", [@proofutil.app("val", [heads_ptr]), slots]),
          @proofutil.app("arr", [@proofutil.app("val", [tree_ptr]), scratch]),
        ],
        fp,
        s,
      ),
    ]),
  )
  let pre = src_body_pre(s, args, params, zeros_tm, std_ready_tm, pre_mem_h)

  let std_room_tm = @quote.elab_term(
    @quote.q("LENGTH(wire)+FST(fast_cost(stop,rembits,LENGTH(xs),rate)) <= LENGTH(buf)"),
    ctx~,
  )
  let std_res_w = @quote.elab_term(
    @quote.q(
      "(if LENGTH(wire)+FST(fast_cost(stop,rembits,LENGTH(xs),rate)) <= LENGTH(buf) { (word(FST(fast_cost(stop,rembits,LENGTH(xs),rate))) : Word[32]) } else { word(4294967294) })",
    ),
    ctx~,
  )
  let std_changed = [
    @quote.elab_term(@quote.q("word_add(m0,word(LENGTH(xs)))"), ctx~),
    @quote.elab_term(
      @quote.q("word_add(m1,word(FST(fast_cost(stop,rembits,LENGTH(xs),rate))))"),
      ctx~,
    ),
    @proofutil.word32(y),
    @proofutil.word32(s_num),
    tcount,
    btag,
  ]
  let keep_std_mem = (out_tm : @kernel.Term, ws_ctrl : Array[@kernel.Term]) => {
    src_stars_h(
      src_controls_array(work, ws_ctrl) +
      [
        @proofutil.app("pts", [@proofutil.app("val", [hp]), hist]),
        @proofutil.app("pts", [@proofutil.app("val", [src]), xs]),
        @proofutil.app("enc_out", [dst, buf, out_tm]),
        @proofutil.app("arr", [@proofutil.app("val", [tape_ptr]), tape]),
        @proofutil.app("arr", [@proofutil.app("val", [heads_ptr]), slots]),
        @proofutil.app("arr", [@proofutil.app("val", [tree_ptr]), scratch]),
      ],
      fp,
      s,
    )
  }
  let post = s.bind(
    src_exs(
      [rate, tape, slots, scratch, next, y, s_num, tcount, btag],
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.values_term([std_res_w])),
        zfact,
        @quote.elab_term(
          @quote.q(
            "LENGTH(tape) == 32768 && LENGTH(slots) == 16384 && LENGTH(scratch) == 8192",
          ),
          ctx~,
        ),
        @proofutil.app("COND", [
          std_room_tm,
          src_conjs([
            @quote.elab_term(
              @quote.q("enc_std_plan(hist,xs,wire,carry,rembits,stop,rate,next,y,s)"),
              ctx~,
            ),
            keep_std_mem(next, std_changed),
          ]),
          keep_std_mem(wire, block_old),
        ]),
      ]),
    ),
  )

  let ops = @basics.dest_list(basic_block_func.code_term()).to_array()
  let fast_arm = src_if_then_ops(ops[1])
  let mode2_then = src_if_then_ops(fast_arm[19])

  let req_split = src_conjs([
    std_ready_tm,
    @quote.elab_term(
      @quote.q(
        (
          #|ncmd == word(LENGTH(ts)) &&
          #|enc_scan(hist,xs,LENGTH(xs),ts) &&
          #|LENGTH(ts)+LENGTH(pool) == 32768 &&
          #|LENGTH(slots) == 16384 &&
          #|LENGTH(scratch) == 8192 &&
          #|HD(scratch) == word(enc_price(ts))
        ),
      ),
      ctx~,
    ),
  ])
  let mem_split_h = src_stars_h(
    src_controls_array(work, block_old) +
    [
      @proofutil.app("pts", [@proofutil.app("val", [hp]), hist]),
      @proofutil.app("pts", [@proofutil.app("val", [src]), xs]),
      @proofutil.app("enc_out", [dst, buf, wire]),
      @proofutil.app("arr", [@proofutil.app("val", [tape_ptr]), cand_tape_tm]),
      @proofutil.app("arr", [@proofutil.app("val", [heads_ptr]), slots]),
      src_control_cell(work, 327744, @quote.elab_term(@quote.q("HD(scratch)"), ctx~)),
      @quote.elab_term(
        @quote.q("arr(val(word_add(work,word(327744)))+4,TL(scratch))"),
        ctx~,
      ),
    ],
    fp,
    s,
  )
  let lc_loaded = lc0.copy()
  lc_loaded[10] = @proofutil.word32(carry)
  lc_loaded[11] = @proofutil.word32(rembits)
  lc_loaded[13] = heads_ptr
  lc_loaded[14] = tape_ptr
  lc_loaded[28] = @proofutil.word32(@proofutil.nat(10))

  let lc_ready = lc_loaded.copy()
  lc_ready[12] = ncmd
  lc_ready[28] = @quote.elab_term(@quote.q("(word(enc_price(ts)) : Word[32])"), ctx~)
  let ready_st = s.join(lc_ready, req_split, mem_split_h)

  let c_vars = domain_vars + [ts, pool, slots, scratch, labs_v]
  let loads = src_fragment(
    "src_bb_std_loads",
    c_vars,
    post,
    s.join(lc0, req_split, mem_split_h),
    fast_arm[:19].to_owned(),
    s.join_stack([one_w], lc_loaded, req_split, mem_split_h),
    [],
    [
      seq([
        take_star(),
        both(star_rules() + [@wasm.thm("wasm_bool")]),
        @tactics.conv_tac(@words.word_reduce_conv),
        arw([]),
      ]),
    ],
    rules=store_rules,
    labs_tail=labs_v,
  )
  let read_tape = src_fragment(
    "src_bb_std_tape",
    c_vars,
    post,
    s.join(lc_loaded, req_split, mem_split_h),
    mode2_then,
    ready_st,
    [ready_st],
    [
      seq([take_star(), arw(star_rules())]),
    ],
    rules=store_rules,
    labs_tail=labs_v,
  )
    .src_if_const(
      s.exact_st(lc_loaded, req_split, mem_split_h),
      fast_arm[19],
      1,
      seq([rw([thm("st")]), src_enter(), arw([])]),
    )
    .src_pre(
      s.join_stack([one_w], lc_loaded, req_split, mem_split_h),
      seq([rw([thm("st"), l("APPEND")]), src_enter(), arw([])]),
    )
  let init_std = loads.src_then(read_tape)

  let std_extra_fp = @basics.list_mk_abs(
    @list.List([s.gs, s.ms, s.h]),
    src_conjs([
      zfact,
      @quote.elab_term(
        @quote.q("LENGTH(slots) == 16384 && LENGTH(scratch) == 8192"),
        ctx~,
      ),
      src_stars_h(
        [
          @proofutil.app("pts", [@proofutil.app("val", [hp]), hist]),
          @proofutil.app("arr", [@proofutil.app("val", [heads_ptr]), slots]),
          @proofutil.app("arr", [@proofutil.app("val", [tree_ptr]), scratch]),
        ],
        fp,
        s,
      ),
    ]),
  )
  let std_tx_pairs = Array::makei(38, idx => idx)
    .filter(idx => lc_ready[idx] != v_vars[idx])
    .map(idx => (lc_ready[idx], v_vars[idx]))
  let norm_only = [
    @equal.gsym(thm("star_assoc")),
    thm("star_pure_r"),
    @class.thm("ETA_AX"),
  ]
  let close_std_case = (tail_tms : Array[@kernel.Term]) => {
    seq([
      src_exs_term(
        [
          @quote.elab_term(@quote.q("enc_price(ts)"), ctx~),
          cand_tape_tm,
          slots,
          scratch,
        ] + tail_tms,
      ),
      @tactics.try_tac(
        src_get_fact_q(
          "enc_std_fallback",
          [
            @quote.q("hist"),
            @quote.q("xs"),
            @quote.q("wire"),
            @quote.q("carry"),
            @quote.q("rembits"),
            @quote.q("stop"),
            @quote.q("ts"),
            @quote.q("next"),
            @quote.q("y"),
            @quote.q("s"),
          ],
          ctx~,
          tac=seq([
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first_assum(t => @tactics.accept_tac(t)),
          ]),
        ),
      ),
      both(star_rules()),
      arw([l("LENGTH_APPEND"), l("LENGTH_MAP")]),
    ])
  }
  let tx_in_std = {
    safe: @equal.conv_rule(
      beta(),
      @kernel.inst_rule(
        @list.List(
          std_tx_pairs +
          [
            (tape_ptr, src_word_var("tp")),
            (@proofutil.word32(carry), src_word_var("m2")),
            (@proofutil.word32(rembits), src_word_var("m3")),
            (std_extra_fp, fp),
          ],
        ),
        src_tx.safe,
      ),
    ),
    term: @equal.conv_rule(
      beta(),
      @kernel.inst_rule(
        @list.List(
          std_tx_pairs +
          [
            (tape_ptr, src_word_var("tp")),
            (@proofutil.word32(carry), src_word_var("m2")),
            (@proofutil.word32(rembits), src_word_var("m3")),
            (std_extra_fp, fp),
          ],
        ),
        src_tx.term,
      ),
    ),
  }
    .src_pre(
      ready_st,
      seq([
        rw(norm_only),
        strip(),
        src_get_fact_q(
          "enc_std_scratch_head",
          [@quote.q("work"), @quote.q("scratch")],
          ctx~,
          tac=seq([arw([]), @int.asm_arith_tac]),
        ),
        src_get_fact_q(
          "enc_dest",
          [@quote.q("work"), @quote.q("64")],
          ctx~,
          tac=@int.asm_arith_tac,
        ),
        take_star(),
        arw(star_rules()),
        strip(),
        arw([]),
        @int.asm_arith_tac,
      ]),
    )
    .src_returns(
      post,
      @tactics.thenl(
        seq([rw(norm_only), strip()]),
        @list.List([
          close_std_case([
            @quote.elab_term(@quote.q("(NIL : List[Word[8]])")),
            @proofutil.nat(0),
            @proofutil.nat(0),
            m4,
            m5,
          ]),
          close_std_case([
            next,
            y,
            s_num,
            @quote.elab_term(@quote.q("(word(LENGTH(ts)) : Word[32])"), ctx~),
            @quote.elab_term(
              @quote.q("wasm_bool(fast_use_fixed(rembits,LENGTH(xs),enc_price(ts)))"),
              ctx~,
            ),
          ]),
        ]),
      ),
    )

  let false_st = s.bind(@quote.elab_term(@quote.q("false")))
  let active_std = init_std.src_then(tx_in_std)
  let outer_if_std = {
    safe: @kernel.inst_rule(
      @list.List([(@lists.mk_cons(false_st, labs_v), labs_v)]),
      active_std.safe,
    ),
    term: @kernel.inst_rule(
      @list.List([(@lists.mk_cons(false_st, labs_v), labs_v)]),
      active_std.term,
    ),
  }.src_if_const(
    s.exact_st(lc0, req_split, mem_split_h),
    ops[1],
    2,
    seq([rw([thm("st")]), src_enter(), arw([])]),
  )
  let get_mode_std = src_fragment(
    "src_bb_std_mode",
    c_vars,
    post,
    s.join(lc0, req_split, mem_split_h),
    [ops[0]],
    s.join_stack([two_w], lc0, req_split, mem_split_h),
    [],
    [],
    labs_tail=labs_v,
  )
  let body_std = get_mode_std
    .src_then(
      outer_if_std.src_pre(
        s.join_stack([two_w], lc0, req_split, mem_split_h),
        seq([rw([thm("st"), l("APPEND")]), strip(), arw([])]),
      ),
    )
    .src_unreachable_tail(ops[2:].to_owned())
    .src_hide([ts, pool, slots, scratch])
    .src_pre(
      pre,
      seq([
        strip(),
        src_get_fact_q(
          "enc_std_scratch_head",
          [@quote.q("work"), @quote.q("scratch")],
          ctx~,
          tac=seq([arw([]), @int.asm_arith_tac]),
        ),
        src_exs_term([ts, pool, slots, scratch]),
        take_star(),
        arw([l("APPEND")] + star_rules()),
      ]),
    )
  let post_list = @lists.mk_list(@list.List([post]), sassn_ty)
  let closed_frag = {
    safe: @kernel.inst_rule(@list.List([(post_list, labs_v)]), body_std.safe),
    term: @kernel.inst_rule(@list.List([(post_list, labs_v)]), body_std.term),
  }
  close_source_body(
    "deflate_basic_block_source_code",
    native_thm,
    zeros_thm,
    pre,
    post,
    domain_vars,
    args,
    closed_frag,
  )
}

///|
/// Mode 1 (`mode == word(1)`): history seeding + greedy LZ77 tokenizer +
/// shared fixed/stored transaction.
fn prove_basic_block_fast_source(
  native_thm : @kernel.Thm,
  zeros_thm : @kernel.Thm,
  zeros_tm : @kernel.Term,
  src_tx : Fragment,
  v_vars : Array[@kernel.Term],
  t_vars : Array[@kernel.Term],
) -> @kernel.Thm raise {
  let s = src_state_vars()
  let l = @lists.thm
  let w = @words.thm
  let a = @arith.thm
  let sassn_ty = @kernel.type_of(src_assertion("rp"))
  let labs_v = @kernel.mk_var(
    "labs",
    @kernel.mk_type("list", @list.List([sassn_ty])),
  )
  let rp_var = src_assertion("rp")

  let hp = src_word_var("hp")
  let hist = src_bytes_var("hist")
  let src = src_word_var("src")
  let xs = src_bytes_var("xs")
  let dst = src_word_var("dst")
  let buf = src_bytes_var("buf")
  let work = src_word_var("work")
  let stop = src_bool_var("stop")
  let wire = src_bytes_var("wire")
  let carry = src_num_var("carry")
  let rembits = src_num_var("rembits")
  let tape0 = src_words_var("tape0")
  let heads0 = src_words_var("heads0")
  let m0 = src_word_var("m0")
  let m1 = src_word_var("m1")
  let m4 = src_word_var("m4")
  let m5 = src_word_var("m5")
  let zfact = src_bool_var("zfact")
  let fp = src_frame_var()
  let args = src_value_var("args")

  let heads = src_word_var("heads")
  let tp = src_word_var("tp")
  let slots = src_words_var("slots")
  let updated = src_words_var("updated")
  let pool = src_words_var("pool")
  let tape = src_words_var("tape")
  let ts = src_tokens_var("ts")
  let u_tok = @kernel.mk_var(
    "u",
    @quote.elab_type(@quote.qty("FixedToken")),
  )
  let i = src_num_var("i")
  let k = src_num_var("k")
  let n = src_num_var("n")
  let d = src_num_var("d")
  let from = src_num_var("from")
  let limit = src_num_var("limit")
  let r = src_num_var("r")
  let raw = src_word_var("raw")
  let key = src_word_var("key")
  let addr = src_word_var("addr")
  let temp = src_word_var("temp")
  let index = src_word_var("index")
  let next = src_bytes_var("next")
  let y = src_num_var("y")
  let s_num = src_num_var("s")

  let domain_vars = [
    hp, hist, src, xs, dst, buf, work, stop, wire, carry, rembits, tape0,
    heads0, m0, m1, m4, m5, zfact, fp,
  ]
  let ctx = [
    s.vs, s.lc, s.gs, s.ms, s.h, labs_v, rp_var, args, heads, tp, slots,
    updated, pool, tape, ts, u_tok, i, k, n, d, from, limit, r, raw, key, addr,
    temp, index, next, y, s_num,
  ] + domain_vars + v_vars + t_vars

  let zero_w = @proofutil.word32(@proofutil.nat(0))
  let one_w = @proofutil.word32(@proofutil.nat(1))
  let norm_st = [
    thm("st"),
    @equal.gsym(thm("star_assoc")),
    thm("star_pure_r"),
    @class.thm("ETA_AX"),
  ]
  let norm_only = norm_st[1:].to_owned()

  let ops = @basics.dest_list(basic_block_func.code_term()).to_array()
  let fast_arm = src_if_then_ops(ops[1])
  let fast_scan = @basics.dest_list(
    @basics.strip_comb(fast_arm[19]).1.to_array()[2],
  ).to_array()
  let seed_then = src_if_then_ops(fast_scan[3])
  let seed_loop_ops = src_block_loop_ops(seed_then[4])
  let greedy_loop_ops = src_block_loop_ops(fast_scan[6])
  let search_blk_ops = @basics.dest_list(@kernel.rand(greedy_loop_ops[14])).to_array()
  let cmp_loop_ops = @basics.dest_list(@kernel.rand(search_blk_ops[62])).to_array()
  let tok_if_arms = @basics.strip_comb(greedy_loop_ops[18]).1.to_array()
  let lit_arm_ops = @basics.dest_list(tok_if_arms[1]).to_array()
  let match_arm_ops = @basics.dest_list(tok_if_arms[2]).to_array()

  let fast_bounds_tm = @quote.elab_term(
    @quote.q(
      "LENGTH(hist) <= 32768 && LENGTH(xs) <= 32768 && val(hp)+LENGTH(hist) <= 4294967296 && val(src)+LENGTH(xs) <= 4294967296",
    ),
    ctx~,
  )
  let base_regs = () => {
    let regs = v_vars.copy()
    regs[0] = hp
    regs[1] = @quote.elab_term(@quote.q("(word(LENGTH(hist)) : Word[32])"), ctx~)
    regs[2] = src
    regs[3] = @quote.elab_term(@quote.q("(word(LENGTH(xs)) : Word[32])"), ctx~)
    regs[13] = heads
    regs
  }

  // --------------------------------------------------------------------------
  // 4a. History seeding (`fast_scan[0:4]`)
  // --------------------------------------------------------------------------
  let seed_temps = [16, 21, 30, 31]
  let seed_regs = (i_w : @kernel.Term, tvs : Array[@kernel.Term]) => {
    let regs = base_regs()
    regs[15] = i_w
    for idx in seed_temps {
      regs[idx] = tvs[idx]
    }
    regs
  }
  let seed_fixed_vs = Array::makei(38, idx => idx)
    .filter(idx => idx >= 4 && idx != 13 && idx != 15 && !seed_temps.contains(idx))
    .map(idx => v_vars[idx])
  let seed_mem_h = (ws_heads : @kernel.Term) => {
    src_stars_h(
      [
        @proofutil.app("pts", [@proofutil.app("val", [hp]), hist]),
        @proofutil.app("pts", [@proofutil.app("val", [src]), xs]),
        @proofutil.app("arr", [@proofutil.app("val", [heads]), ws_heads]),
      ],
      fp,
      s,
    )
  }
  let seed_ready_req = src_conjs([
    fast_bounds_tm,
    @quote.elab_term(
      @quote.q("val(heads)+65536 <= 4294967296 && LENGTH(slots) == 16384"),
      ctx~,
    ),
  ])
  let seed_active_req = src_conjs([
    seed_ready_req,
    @quote.elab_term(@quote.q("3 <= LENGTH(xs)"), ctx~),
  ])
  let seed_state = (extra_tm : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [i, slots] + seed_temps.map(idx => t_vars[idx]),
          src_conjs([
            seed_active_req,
            @quote.elab_term(@quote.q("i <= LENGTH(hist)"), ctx~),
            extra_tm,
            @basics.mk_eq(
              s.lc,
              @proofutil.values_term(seed_regs(@proofutil.word32(i), t_vars)),
            ),
            seed_mem_h(slots),
          ]),
        ),
      ]),
    )
  }
  let seed_done = seed_state(
    @quote.elab_term(@quote.q("i == LENGTH(hist)"), ctx~),
  )
  let seed_dec = seed_state(
    @quote.elab_term(@quote.q("LENGTH(hist)-i < r"), ctx~),
  )
  let seed_test = seq([
    both([thm("val_uge"), thm("wasm_bool_zero"), @equal.gsym(w("WORD_ADD"))]),
    val_words_tac(),
  ])
  let seed_read = seq([seed_test, arw([]), @int.asm_arith_tac])
  let seed_body = src_fragment(
    "src_bb_seed_body",
    [hp, hist, src, xs, heads, r, rp_var, fp, labs_v] + seed_fixed_vs,
    rp_var,
    seed_state(@quote.elab_term(@quote.q("LENGTH(hist)-i == r"), ctx~)),
    seed_loop_ops,
    seed_done,
    [seed_dec, seed_done],
    [
      @int.arith_tac,
      seq([
        seed_test,
        src_exs_term(
          [i, slots] + seed_temps.map(idx => t_vars[idx]),
        ),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("i == LENGTH(hist)"), ctx~),
          @int.asm_arith_tac,
        ),
        @logic.subst_only("i"),
        arw([a("LE_REFL")]),
      ]),
      seed_read,
      seed_read,
      seed_read,
      @int.arith_tac,
      seq([
        seed_test,
        src_exs_term([@quote.elab_term(@quote.q("i+1"), ctx~)]),
        g => {
          for (_, asm_th) in g.0 {
            if @logic.head_name(@kernel.concl(asm_th)) == "star" {
              let tbl = @basics.find_term(
                t => @logic.args_of(t, "list_update", 3) is Some(_),
                @kernel.concl(asm_th),
              )
              return @tactics.exists_tac(tbl)(g)
            }
          }
          raise Failure("missing seed hash store")
        },
        arw([thm("enc_update_length")]),
        @int.asm_arith_tac,
      ]),
    ],
    rules=["src_seed_byte", "src_heads_store", "enc_select"] + store_rules,
    labs_tail=labs_v,
  )
  let seed_proj = seq([
    strip(),
    arw([]),
    src_exs_term([@quote.elab_term(@quote.q("LENGTH(hist)-i"), ctx~)]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([
          src_exs_term(
            [i, slots] + seed_temps.map(idx => t_vars[idx]),
          ),
          arw([]),
        ]),
      ]),
    ),
  ])
  let seed_loop_blk = seed_body
    .src_ranked(
      "src_bb_seed_loop",
      r,
      @quote.elab_term(@quote.q("LENGTH(hist)"), ctx~),
      seed_state(@quote.elab_term(@quote.q("true"))),
      seed_proj,
      seed_proj,
    )
    .src_block()
  let after_seed_st = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [slots, t_vars[15]] + seed_temps.map(idx => t_vars[idx]),
        src_conjs([
          seed_ready_req,
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term(seed_regs(t_vars[15], t_vars)),
          ),
          seed_mem_h(slots),
        ]),
      ),
    ]),
  )
  let seed_clear = src_fragment(
    "src_bb_seed_clear",
    [hp, hist, src, xs, heads, slots, rp_var, fp, labs_v] +
      seed_temps.map(idx => v_vars[idx]) +
      seed_fixed_vs,
    rp_var,
    s.join(seed_regs(zero_w, v_vars), seed_active_req, seed_mem_h(slots)),
    seed_then[:4].to_owned(),
    seed_state(@quote.elab_term(@quote.q("true"))),
    [after_seed_st],
    [
      seq([
        src_exs_term([
          @proofutil.nat(0),
          @quote.elab_term(
            @quote.q("REPLICATE(16384,(word(0) : Word[32]))"),
          ),
        ]),
        arw([l("LENGTH_REPLICATE")]),
        @int.arith_tac,
      ]),
    ],
    rules=["enc_clear_heads"] + store_rules,
    labs_tail=labs_v,
  )
  let seeded_yes = seed_clear
    .src_then(
      {
        safe: @kernel.inst_rule(
          @list.List([(@lists.mk_cons(after_seed_st, labs_v), labs_v)]),
          seed_loop_blk.safe,
        ),
        term: @kernel.inst_rule(
          @list.List([(@lists.mk_cons(after_seed_st, labs_v), labs_v)]),
          seed_loop_blk.term,
        ),
      },
    )
    .src_post(
      after_seed_st,
      seq([
        strip(),
        arw([]),
        src_exs_term(
          [
            slots,
            @quote.elab_term(@quote.q("(word(LENGTH(hist)) : Word[32])"), ctx~),
          ] + seed_temps.map(idx => t_vars[idx]),
        ),
        arw([]),
      ]),
    )
  let seed_cond_w = @quote.elab_term(
    @quote.q("wasm_bool(LENGTH(xs) >= 3)"),
    ctx~,
  )
  let seed_cond_if = src_guarded_if(
    seeded_yes,
    seeded_yes.src_skip(),
    s.exact_st(seed_regs(zero_w, v_vars), seed_ready_req, seed_mem_h(slots)),
    seed_cond_w,
    seq([
      both([thm("st"), thm("wasm_bool_zero")]),
      src_enter(),
      arw([]),
      @int.asm_arith_tac,
    ]),
    seq([
      rw([thm("st")]),
      src_enter(),
      arw([]),
      src_exs_term(
        [slots, zero_w] + seed_temps.map(idx => v_vars[idx]),
      ),
      arw([]),
    ]),
  )

  // --------------------------------------------------------------------------
  // 4b. Candidate probe & match-length loop (`greedy_loop_ops[14]`)
  // --------------------------------------------------------------------------
  let search_temps = [16, 17, 18, 20, 21, 31]
  let search_in_regs = () => {
    let regs = base_regs()
    regs[15] = @proofutil.word32(i)
    regs[19] = zero_w
    regs[20] = @quote.elab_term(
      @quote.q("(word(LENGTH(xs)-i) : Word[32])"),
      ctx~,
    )
    regs[30] = @quote.elab_term(@quote.q("word_add(src,word(i))"), ctx~)
    regs
  }
  let search_fixed_vs = Array::makei(38, idx => idx)
    .filter(
      idx =>
        idx >= 4 &&
        idx != 13 &&
        idx != 15 &&
        idx != 19 &&
        idx != 20 &&
        idx != 30 &&
        !search_temps.contains(idx),
    )
    .map(idx => v_vars[idx])
  let search_req_upd = src_conjs([
    fast_bounds_tm,
    @quote.elab_term(
      @quote.q("i < LENGTH(xs) && val(heads)+65536 <= 4294967296 && LENGTH(updated) == 16384"),
      ctx~,
    ),
  ])
  let search_exit = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [updated, k] + search_temps.map(idx => t_vars[idx]),
        src_conjs([
          search_req_upd,
          @quote.elab_term(
            @quote.q(
              (
                #|k <= 258 && i+k <= LENGTH(xs) &&
                #|(3 <= k → (∃ from : Num, from < LENGTH(hist)+i && (LENGTH(hist)+i)-from <= 32768 &&
                #|  t18 == word((LENGTH(hist)+i)-from) && enc_matched(hist,xs,i,from,k)))
              ),
            ),
            ctx~,
          ),
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term({
              let regs = search_in_regs()
              regs[19] = @proofutil.word32(k)
              for idx in search_temps {
                regs[idx] = t_vars[idx]
              }
              regs
            }),
          ),
          seed_mem_h(updated),
        ]),
      ),
    ]),
  )
  let cmp_regs = () => {
    let regs = search_in_regs()
    regs[16] = addr
    regs[17] = @proofutil.word32(from)
    regs[18] = @quote.elab_term(
      @quote.q("(word((LENGTH(hist)+i)-from) : Word[32])"),
      ctx~,
    )
    regs[19] = @proofutil.word32(k)
    regs[20] = @proofutil.word32(limit)
    regs[21] = temp
    regs[31] = index
    regs
  }
  let search_ready = (cond_tm : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [updated, k, from, limit, temp, index, addr],
          src_conjs([
            search_req_upd,
            @quote.elab_term(
              @quote.q(
                "from < LENGTH(hist)+i && (LENGTH(hist)+i)-from <= 32768 && k < limit && limit <= 258 && i+limit <= LENGTH(xs) && enc_matched(hist,xs,i,from,k)",
              ),
              ctx~,
            ),
            cond_tm,
            @basics.mk_eq(s.lc, @proofutil.values_term(cmp_regs())),
            seed_mem_h(updated),
          ]),
        ),
      ]),
    )
  }
  let cmp_rws = [
    @equal.gsym(w("WORD_ADD")),
    thm("val_ult"),
    thm("wasm_bool_zero"),
    thm("enc_zx_eq"),
  ]
  let cmp_after = seq([both(cmp_rws), val_words_tac(), both(cmp_rws)])
  let cmp_equal = seq([
    cmp_after,
    src_get_fact_q(
      "enc_matched_next",
      [
        @quote.q("hist"),
        @quote.q("xs"),
        @quote.q("i"),
        @quote.q("from"),
        @quote.q("k"),
      ],
      ctx~,
      tac=seq([
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("k+from == from+k"), ctx~),
          @int.arith_tac,
        ),
        arw([]),
      ]),
    ),
  ])
  let cmp_close = (ok : Bool) => {
    let k_out = if ok {
      @quote.elab_term(@quote.q("k+1"), ctx~)
    } else {
      k
    }
    seq([
      if ok { cmp_equal } else { cmp_after },
      src_exs_term([
        updated,
        k_out,
        addr,
        @proofutil.word32(from),
        @quote.elab_term(
          @quote.q("(word((LENGTH(hist)+i)-from) : Word[32])"),
          ctx~,
        ),
        @proofutil.word32(limit),
        @quote.elab_term(
          @quote.q(
            "(if wasm_bool(word_ult((word(from+k) : Word[32]),word(LENGTH(hist)))) == word(0) { word_add(src,word_sub(word(from+k),word(LENGTH(hist)))) } else { word_add(hp,word(from+k)) })",
          ),
          ctx~,
        ),
        @quote.elab_term(@quote.q("(word(from+k) : Word[32])"), ctx~),
      ]),
      arw(cmp_rws),
      val_words_tac(),
      rw(cmp_rws),
      arw([]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          @int.asm_arith_tac,
          seq([@tactics.disch_tac, src_exs_term([from]), arw([])]),
        ]),
      ),
    ])
  }
  let cmp_dec = search_ready(@quote.elab_term(@quote.q("limit-k < r"), ctx~))
  let cmp_body = src_fragment(
    "src_bb_cmp_body",
    [hp, hist, src, xs, heads, i, r, rp_var, fp, labs_v] + search_fixed_vs,
    rp_var,
    search_ready(@quote.elab_term(@quote.q("limit-k == r"), ctx~)),
    cmp_loop_ops,
    search_exit,
    [cmp_dec, search_exit],
    [
      seq([rw(cmp_rws), val_words_tac(), arw([]), @int.asm_arith_tac]),
      seq([rw(cmp_rws), val_words_tac(), arw([]), @int.asm_arith_tac]),
      @int.arith_tac,
      cmp_close(false),
      @int.arith_tac,
      seq([
        cmp_equal,
        src_exs_term([
          updated,
          @quote.elab_term(@quote.q("k+1"), ctx~),
          from,
          limit,
          @quote.elab_term(
            @quote.q(
              "(if wasm_bool(word_ult((word(from+k) : Word[32]),word(LENGTH(hist)))) == word(0) { word_add(src,word_sub(word(from+k),word(LENGTH(hist)))) } else { word_add(hp,word(from+k)) })",
            ),
            ctx~,
          ),
          @quote.elab_term(@quote.q("(word(from+k) : Word[32])"), ctx~),
          addr,
        ]),
        arw(cmp_rws),
        val_words_tac(),
        arw(cmp_rws),
        @int.asm_arith_tac,
      ]),
      cmp_close(true),
    ],
    rules=["src_window_load", "enc_src_load", "enc_select"] + store_rules,
    labs_tail=labs_v,
  )
  let cmp_proj = seq([
    strip(),
    arw([]),
    src_exs_term([@quote.elab_term(@quote.q("limit-k"), ctx~)]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([
          src_exs_term([updated, k, from, limit, temp, index, addr]),
          arw([]),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  ])
  let cmp_ranked = cmp_body.src_ranked(
    "src_bb_cmp_loop",
    r,
    @proofutil.nat(258),
    search_ready(@quote.elab_term(@quote.q("true"))),
    cmp_proj,
    cmp_proj,
  )

  let probe_ok_regs = () => {
    let regs = search_in_regs()
    regs[16] = addr
    regs[17] = raw
    regs[21] = key
    regs[31] = @quote.elab_term(
      @quote.q("(word(LENGTH(hist)+i) : Word[32])"),
      ctx~,
    )
    regs
  }
  let probe_ok_st = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [updated, key, raw, addr],
        src_conjs([
          search_req_upd,
          @quote.elab_term(
            @quote.q("3 <= LENGTH(xs)-i && LENGTH(hist)+i < 65536"),
            ctx~,
          ),
          @basics.mk_eq(s.lc, @proofutil.values_term(probe_ok_regs())),
          seed_mem_h(updated),
        ]),
      ),
    ]),
  )
  let probe_check = seq([
    both([thm("val_ult"), thm("wasm_bool_zero")]),
    val_words_tac(),
  ])
  let probe_frag = src_fragment(
    "src_bb_search_probe",
    [hp, hist, src, xs, heads, slots, i, rp_var, fp, labs_v] +
      [16, 17, 18, 21, 31].map(idx => v_vars[idx]) +
      search_fixed_vs,
    rp_var,
    s.join(
      {
        let regs = search_in_regs()
        for idx in [16, 17, 18, 21, 31] {
          regs[idx] = v_vars[idx]
        }
        regs
      },
      src_conjs([seed_ready_req, @quote.elab_term(@quote.q("i < LENGTH(xs)"), ctx~)]),
      seed_mem_h(slots),
    ),
    search_blk_ops[:36].to_owned(),
    probe_ok_st,
    [search_exit],
    [
      @int.arith_tac,
      seq([
        probe_check,
        src_exs_term([
          slots,
          @proofutil.nat(0),
          v_vars[16],
          v_vars[17],
          v_vars[18],
          @quote.elab_term(@quote.q("(word(LENGTH(xs)-i) : Word[32])"), ctx~),
          v_vars[21],
          v_vars[31],
        ]),
        arw([thm("enc_empty_stack"), a("ADD_CLAUSES")]),
        calc(),
        arw([]),
        @int.asm_arith_tac,
      ]),
      seq([probe_check, arw([]), @int.asm_arith_tac]),
      seq([probe_check, arw([]), @int.asm_arith_tac]),
      seq([
        probe_check,
        g => {
          for (_, asm_th) in g.0 {
            if @logic.head_name(@kernel.concl(asm_th)) == "star" {
              let tbl = @basics.find_term(
                t => @logic.args_of(t, "list_update", 3) is Some(_),
                @kernel.concl(asm_th),
              )
              return @tactics.exists_tac(tbl)(g)
            }
          }
          raise Failure("missing probe candidate update")
        },
        take_star(),
        rw([@equal.gsym(w("WORD_ADD")), thm("enc_update_length")] + star_rules()),
        @tactics.disch_tac,
        arw([]),
        @int.asm_arith_tac,
      ]),
    ],
    rules=["enc_probe16", "enc_probe8", "src_heads_load", "src_heads_store"] +
      store_rules,
    labs_tail=labs_v,
  )
  let guard_checks = [
    thm("wasm_bool_zero"),
    thm("val_ule"),
    thm("val_ugt"),
    thm("val_uge"),
    thm("val_ult"),
  ]
  let guard_reject = (
    r17 : @kernel.Term,
    r18 : @kernel.Term,
  ) => {
    seq([
      src_exs_term([
        updated,
        @proofutil.nat(0),
        addr,
        r17,
        r18,
        @quote.elab_term(@quote.q("(word(LENGTH(xs)-i) : Word[32])"), ctx~),
        key,
        @quote.elab_term(@quote.q("(word(LENGTH(hist)+i) : Word[32])"), ctx~),
      ]),
      arw([thm("enc_empty_stack"), a("ADD_CLAUSES")]),
      calc(),
      arw([]),
      @int.asm_arith_tac,
    ])
  }
  let guard_frag = src_fragment(
    "src_bb_search_guard",
    [hp, hist, src, xs, heads, i, rp_var, fp, labs_v, v_vars[18]] +
      search_fixed_vs,
    rp_var,
    probe_ok_st,
    search_blk_ops[36:62].to_owned(),
    search_ready(@quote.elab_term(@quote.q("true"))),
    [search_exit],
    [
      @int.arith_tac,
      guard_reject(raw, v_vars[18]),
      @int.arith_tac,
      guard_reject(
        @quote.elab_term(@quote.q("word_sub(raw,word(1))"), ctx~),
        v_vars[18],
      ),
      @int.arith_tac,
      guard_reject(
        @quote.elab_term(@quote.q("word_sub(raw,word(1))"), ctx~),
        @quote.elab_term(
          @quote.q("word_sub(word(LENGTH(hist)+i),word_sub(raw,word(1)))"),
          ctx~,
        ),
      ),
      seq([
        both(guard_checks + [@equal.gsym(w("VAL_EQ"))]),
        val_words_tac(),
        @tactics.mp_tac(
          @proofutil.at_q(
            "enc_sub",
            [@quote.q("val(raw)"), @quote.q("1")],
            ctx~,
          ),
        ),
        rw([w("WORD_VAL")]),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            @int.asm_arith_tac,
            @tactics.disch_then(t => both([t] + guard_checks)),
          ]),
        ),
        val_words_tac(),
        @tactics.mp_tac(@bool.ispec(raw, w("VAL_BOUND"))),
        rw([w("DIMINDEX_32")]),
        calc(),
        @tactics.disch_tac,
        val_words_tac(),
        src_get_fact_q(
          "enc_sub",
          [@quote.q("LENGTH(hist)+i"), @quote.q("val(raw)-1")],
          ctx~,
          tac=@int.asm_arith_tac,
        ),
        @tactics.pop_assum(t => both([t] + guard_checks)),
        val_words_tac(),
        src_exs_term([
          updated,
          @proofutil.nat(0),
          @quote.elab_term(@quote.q("val(raw)-1"), ctx~),
          @quote.elab_term(
            @quote.q("(if LENGTH(xs)-i < 258 { LENGTH(xs)-i } else { 258 })"),
            ctx~,
          ),
          key,
          @quote.elab_term(@quote.q("(word(LENGTH(hist)+i) : Word[32])"), ctx~),
          addr,
        ]),
        arw([thm("enc_matched"), a("LT")]),
        val_words_tac(),
        arw(guard_checks),
        @class.cond_cases_tac,
        arw([]),
        val_words_tac(),
        @int.asm_arith_tac,
      ]),
    ],
    rules=["enc_select"] + store_rules,
    labs_tail=labs_v,
  )
  let search_blk_frag = probe_frag
    .src_then(guard_frag)
    .src_then(cmp_ranked)
    .src_block()

  // --------------------------------------------------------------------------
  // 4c. Greedy tokenizer iteration & loop (`fast_scan[4:7]`)
  // --------------------------------------------------------------------------
  let greedy_temps = [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31]
  let greedy_regs = (tvs : Array[@kernel.Term]) => {
    let regs = base_regs()
    regs[12] = @quote.elab_term(@quote.q("(word(LENGTH(ts)) : Word[32])"), ctx~)
    regs[14] = tp
    regs[15] = @proofutil.word32(i)
    regs[28] = @quote.elab_term(@quote.q("(word(enc_price(ts)) : Word[32])"), ctx~)
    for idx in greedy_temps {
      regs[idx] = tvs[idx]
    }
    regs
  }
  let greedy_fixed_vs = Array::makei(38, idx => idx)
    .filter(
      idx =>
        idx >= 4 &&
        idx != 12 &&
        idx != 13 &&
        idx != 14 &&
        idx != 15 &&
        idx != 28 &&
        !greedy_temps.contains(idx),
    )
    .map(idx => v_vars[idx])
  let greedy_ok = src_conjs([
    seed_ready_req,
    @quote.elab_term(
      @quote.q(
        "val(tp)+131072 <= 4294967296 && LENGTH(ts)+LENGTH(pool) == 32768 && enc_scan(hist,xs,i,ts)",
      ),
      ctx~,
    ),
  ])
  let greedy_tape_tm = @quote.elab_term(
    @quote.q("arr(val(tp),APPEND(MAP(enc_token_word,ts),pool))"),
    ctx~,
  )
  let greedy_mem_h = (ws_heads : @kernel.Term) => {
    src_stars_h(
      [
        @proofutil.app("pts", [@proofutil.app("val", [hp]), hist]),
        @proofutil.app("pts", [@proofutil.app("val", [src]), xs]),
        @proofutil.app("arr", [@proofutil.app("val", [heads]), ws_heads]),
        greedy_tape_tm,
      ],
      fp,
      s,
    )
  }
  let greedy_state = (cond_tm : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [i, ts, pool, slots] + greedy_temps.map(idx => t_vars[idx]),
          src_conjs([
            greedy_ok,
            cond_tm,
            @basics.mk_eq(s.lc, @proofutil.values_term(greedy_regs(t_vars))),
            greedy_mem_h(slots),
          ]),
        ),
      ]),
    )
  }
  let greedy_done = greedy_state(
    @quote.elab_term(@quote.q("i == LENGTH(xs)"), ctx~),
  )
  let greedy_dec = greedy_state(
    @quote.elab_term(@quote.q("LENGTH(xs)-i < r"), ctx~),
  )
  let greedy_labs = [greedy_dec, greedy_done]
  let greedy_scope = [hp, hist, src, xs, heads, tp, r, rp_var, fp, labs_v] +
    greedy_fixed_vs
  let greedy_active_req = src_conjs([
    greedy_ok,
    @quote.elab_term(@quote.q("i < LENGTH(xs) && LENGTH(xs)-i == r"), ctx~),
  ])

  // `greedy_loop_ops[0:14]`: check `i >= LENGTH(xs)` (`BrIf(1)` to `greedy_done`),
  // else set `local 30 := src + i`, `local 20 := LENGTH(xs) - i`, `local 19 := 0`:
  let gd_cursor_regs = () => {
    let regs = greedy_regs(v_vars)
    regs[19] = zero_w
    regs[20] = @quote.elab_term(
      @quote.q("(word(LENGTH(xs)-i) : Word[32])"),
      ctx~,
    )
    regs[30] = @quote.elab_term(@quote.q("word_add(src,word(i))"), ctx~)
    regs
  }
  let gd_start = src_fragment(
    "src_bb_greedy_start",
    greedy_scope + [i, ts, pool, slots] + greedy_temps.map(idx => v_vars[idx]),
    rp_var,
    s.join(
      greedy_regs(v_vars),
      src_conjs([
        greedy_ok,
        @quote.elab_term(@quote.q("LENGTH(xs)-i == r"), ctx~),
      ]),
      greedy_mem_h(slots),
    ),
    greedy_loop_ops[:14].to_owned(),
    s.join(gd_cursor_regs(), greedy_active_req, greedy_mem_h(slots)),
    greedy_labs,
    [
      @int.arith_tac,
      seq([
        src_get_fact_q(
          "enc_scan_size",
          [@quote.q("hist"), @quote.q("xs"), @quote.q("i"), @quote.q("ts")],
          ctx~,
          tac=arw([]),
        ),
        both([thm("wasm_bool_zero"), thm("val_uge")]),
        val_words_tac(),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("i == LENGTH(xs)"), ctx~),
          @int.asm_arith_tac,
        ),
        @logic.subst_only("i"),
        src_exs_term(
          [ts, pool, slots] + greedy_temps.map(idx => v_vars[idx]),
        ),
        arw([]),
      ]),
      seq([
        src_get_fact_q(
          "enc_scan_size",
          [@quote.q("hist"), @quote.q("xs"), @quote.q("i"), @quote.q("ts")],
          ctx~,
          tac=arw([]),
        ),
        both([thm("wasm_bool_zero"), thm("val_uge")]),
        val_words_tac(),
        src_get_fact_q(
          "enc_sub",
          [@quote.q("LENGTH(xs)"), @quote.q("i")],
          ctx~,
          tac=@int.asm_arith_tac,
        ),
        arw([]),
        @int.asm_arith_tac,
      ]),
    ],
    labs_tail=labs_v,
  )

  // Instantiate `search_blk_frag` on `greedy_loop_ops[14]`:
  let search_in_gd_fp = @basics.list_mk_abs(
    @list.List([s.gs, s.ms, s.h]),
    src_conjs([
      @quote.elab_term(
        @quote.q(
          "enc_scan(hist,xs,i,ts) && val(tp)+131072 <= 4294967296 && LENGTH(ts)+LENGTH(pool) == 32768 && LENGTH(xs)-i == r",
        ),
        ctx~,
      ),
      src_stars_h([greedy_tape_tm], fp, s),
    ]),
  )
  let gd_search = {
    safe: @equal.conv_rule(
      beta(),
      @kernel.inst_rule(
        @list.List([
          (@quote.elab_term(@quote.q("(word(LENGTH(ts)) : Word[32])"), ctx~), v_vars[12]),
          (tp, v_vars[14]),
          (@quote.elab_term(@quote.q("(word(enc_price(ts)) : Word[32])"), ctx~), v_vars[28]),
          (search_in_gd_fp, fp),
          (@lists.mk_cons(greedy_dec, @lists.mk_cons(greedy_done, labs_v)), labs_v),
        ]),
        search_blk_frag.safe,
      ),
    ),
    term: @equal.conv_rule(
      beta(),
      @kernel.inst_rule(
        @list.List([
          (@quote.elab_term(@quote.q("(word(LENGTH(ts)) : Word[32])"), ctx~), v_vars[12]),
          (tp, v_vars[14]),
          (@quote.elab_term(@quote.q("(word(enc_price(ts)) : Word[32])"), ctx~), v_vars[28]),
          (search_in_gd_fp, fp),
          (@lists.mk_cons(greedy_dec, @lists.mk_cons(greedy_done, labs_v)), labs_v),
        ]),
        search_blk_frag.term,
      ),
    ),
  }.src_pre(
    s.join(gd_cursor_regs(), greedy_active_req, greedy_mem_h(slots)),
    seq([rw(norm_only), strip(), both(star_rules()), arw([])]),
  )

  // Token packing & tape store (`greedy_loop_ops[15:35]`):
  let tok_in_regs = () => {
    let regs = gd_cursor_regs()
    regs[18] = @proofutil.word32(d)
    regs[19] = @proofutil.word32(n)
    regs[20] = v_vars[20]
    regs
  }
  let greedy_valid_tm = @quote.elab_term(
    @quote.q(
      "1 <= d && d <= 32768 && LENGTH(take(n,drop(i,xs))) == n && enc_scan(hist,xs,i+n,APPEND(ts,[EmitMatch(take(n,drop(i,xs)),d)]))",
    ),
    ctx~,
  )
  let tok_pre_fact = src_conjs([
    greedy_active_req,
    @quote.elab_term(@quote.q("n <= 258"), ctx~),
    @bool.mk_imp(@quote.elab_term(@quote.q("3 <= n"), ctx~), greedy_valid_tm),
  ])
  let n_lt_3_w = @quote.elab_term(
    @quote.q("wasm_bool(word_ult((word(n) : Word[32]),word(3)))"),
    ctx~,
  )
  let gd_tok_test = src_fragment(
    "src_bb_greedy_tok_test",
    greedy_scope +
      [i, ts, pool, slots, n, d] +
      [16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 31].map(idx => v_vars[idx]),
    rp_var,
    s.join(tok_in_regs(), tok_pre_fact, greedy_mem_h(slots)),
    greedy_loop_ops[15:18].to_owned(),
    s.join_stack([n_lt_3_w], tok_in_regs(), tok_pre_fact, greedy_mem_h(slots)),
    greedy_labs,
    [],
    labs_tail=labs_v,
  )
  let priced_st = s.bind(
    src_exs(
      [u_tok, k] + [21, 22, 23, 24, 25, 26].map(idx => t_vars[idx]),
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        @basics.mk_eq(
          s.lc,
          @proofutil.values_term({
            let regs = tok_in_regs()
            regs[19] = @proofutil.word32(k)
            regs[27] = @quote.elab_term(@quote.q("enc_token_word(u)"), ctx~)
            regs[28] = @quote.elab_term(
              @quote.q("word_add((word(enc_price(ts)) : Word[32]),word(enc_token_cost(u)))"),
              ctx~,
            )
            for idx in [21, 22, 23, 24, 25, 26] {
              regs[idx] = t_vars[idx]
            }
            regs
          }),
        ),
        greedy_active_req,
        @quote.elab_term(
          @quote.q("0 < k && enc_scan(hist,xs,i+k,APPEND(ts,[u]))"),
          ctx~,
        ),
        greedy_mem_h(slots),
      ]),
    ),
  )
  let gd_lit_arm = src_fragment(
    "src_bb_greedy_lit",
    greedy_scope +
      [i, ts, pool, slots, n, d] +
      [16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 31].map(idx => v_vars[idx]),
    rp_var,
    s.join(
      tok_in_regs(),
      src_conjs([greedy_active_req, @quote.elab_term(@quote.q("n < 3"), ctx~)]),
      greedy_mem_h(slots),
    ),
    lit_arm_ops,
    priced_st,
    [priced_st] + greedy_labs,
    [
      seq([val_words_tac(), arw([]), @int.asm_arith_tac]),
      seq([
        src_get_fact_q(
          "enc_scan_literal",
          [@quote.q("hist"), @quote.q("xs"), @quote.q("i"), @quote.q("ts")],
          ctx~,
          tac=arw([]),
        ),
        src_exs_term([
          @quote.elab_term(@quote.q("EmitByte(EL(i,xs))"), ctx~),
          @proofutil.nat(1),
          v_vars[21],
          v_vars[22],
          v_vars[23],
          v_vars[24],
          v_vars[25],
          v_vars[26],
        ]),
        val_words_tac(),
        take_star(),
        arw(
          [thm("src_literal_price"), thm("enc_token_word"), a("ADD_CLAUSES")] +
          star_rules(),
        ),
        calc(),
        rw([]),
      ]),
    ],
    rules=["src_load_byte_offset_1"] + store_rules,
    labs_tail=labs_v,
  )
  let match_in_fact = src_conjs([
    greedy_active_req,
    @quote.elab_term(@quote.q("3 <= n && n <= 258"), ctx~),
    greedy_valid_tm,
  ])
  let lk_w = @quote.elab_term(
    @quote.q("(word(SND(length_formula(fixed_length_index(n)))) : Word[32])"),
    ctx~,
  )
  let dk_w = @quote.elab_term(
    @quote.q("(word(SND(distance_formula(fixed_distance_index(d)))) : Word[32])"),
    ctx~,
  )
  let sym_m_w = @quote.elab_term(
    @quote.q("(word(fixed_length_index(n)+257) : Word[32])"),
    ctx~,
  )
  let di_m_w = @quote.elab_term(
    @quote.q("(word(fixed_distance_index(d)) : Word[32])"),
    ctx~,
  )
  let lx_m_w = @quote.elab_term(
    @quote.q("(word(n-FST(length_formula(fixed_length_index(n)))) : Word[32])"),
    ctx~,
  )
  let dx_m_w = @quote.elab_term(
    @quote.q("(word(d-FST(distance_formula(fixed_distance_index(d)))) : Word[32])"),
    ctx~,
  )
  let match_cut_regs = () => {
    let regs = tok_in_regs()
    regs[21] = @quote.elab_term(@quote.q("(word(n-3) : Word[32])"), ctx~)
    regs[22] = @quote.elab_term(@quote.q("(word(d-1) : Word[32])"), ctx~)
    regs[23] = lk_w
    regs[24] = dk_w
    regs[25] = sym_m_w
    regs
  }
  let match_cut_fact = src_conjs([
    match_in_fact,
    @quote.elab_term(
      @quote.q(
        "word_and((word(n-3) : Word[32]),word_sub(word_jshl(word(1),word(SND(length_formula(fixed_length_index(n))))),word(1))) == word(n-FST(length_formula(fixed_length_index(n))))",
      ),
      ctx~,
    ),
  ])
  let mc_setup = seq([
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@equal.gsym(w("VAL_EQ"))]))),
    val_words_tac(),
    src_get_fact_q("enc_sub", [@quote.q("n"), @quote.q("3")], ctx~),
    src_get_fact_q("enc_sub", [@quote.q("d"), @quote.q("1")], ctx~),
    src_get_fact_q("src_distance_uint", [@quote.q("d")], ctx~, tac=arw([])),
  ])
  let gd_mc0 = src_fragment(
    "src_bb_greedy_match0",
    greedy_scope +
      [i, ts, pool, slots, n, d] +
      [16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 31].map(idx => v_vars[idx]),
    rp_var,
    s.join(tok_in_regs(), match_in_fact, greedy_mem_h(slots)),
    match_arm_ops[:36].to_owned(),
    s.join(match_cut_regs(), match_cut_fact, greedy_mem_h(slots)),
    [priced_st] + greedy_labs,
    [
      seq([
        mc_setup,
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("n == 258"), ctx~),
          @int.asm_arith_tac,
        ),
        @tactics.pop_assum(t => @tactics.subst_all_tac(t)),
        arw([]),
        rw([thm("fixed_length_index"), thm("length_formula")]),
        calc(),
        rw([@pair.thm("FST"), @pair.thm("SND")]),
        calc(),
        @tactics.conv_tac(@words.word_reduce_conv),
        calc(),
        arw([]),
      ]),
      seq([
        mc_setup,
        src_get_fact_q(
          "src_length_uint",
          [@quote.q("n")],
          ctx~,
          tac=@int.asm_arith_tac,
        ),
        arw([@equal.gsym(w("WORD_ADD")), a("ADD_SYM")]),
      ]),
    ],
    labs_tail=labs_v,
  )
  let gd_mc1 = src_fragment(
    "src_bb_greedy_match1",
    greedy_scope +
      [i, ts, pool, slots, n, d] +
      [16, 17, 20, 26, 27, 31].map(idx => v_vars[idx]),
    rp_var,
    s.join(match_cut_regs(), match_cut_fact, greedy_mem_h(slots)),
    match_arm_ops[36:].to_owned(),
    priced_st,
    [priced_st] + greedy_labs,
    [
      seq([
        src_get_fact_q("src_distance_uint", [@quote.q("d")], ctx~, tac=arw([])),
        src_get_fact_q(
          "fixed_length_index_range",
          [@quote.q("n")],
          ctx~,
          tac=arw([]),
        ),
        src_get_fact_q(
          "src_len_price",
          [@quote.q("fixed_length_index(n)")],
          ctx~,
          tac=arw([]),
        ),
        src_get_fact_q(
          "enc_match_cost",
          [@quote.q("take(n,drop(i,xs))"), @quote.q("d")],
          ctx~,
          tac=arw([]),
        ),
        src_exs_term([
          @quote.elab_term(@quote.q("EmitMatch(take(n,drop(i,xs)),d)"), ctx~),
          n,
          lx_m_w,
          dx_m_w,
          lk_w,
          dk_w,
          sym_m_w,
          di_m_w,
        ]),
        arw([thm("enc_token_word"), @equal.gsym(w("WORD_ADD"))]),
        rw([thm("enc_pack_token"), w("word_jshl"), w("DIMINDEX_32"), w("VAL_WORD")]),
        calc(),
        arw([@equal.gsym(w("WORD_ADD"))]),
        @int.asm_arith_tac,
      ]),
    ],
    labs_tail=labs_v,
  )
  let gd_pack_if = src_guarded_if(
    gd_lit_arm,
    gd_mc0.src_then(gd_mc1),
    s.exact_st(tok_in_regs(), tok_pre_fact, greedy_mem_h(slots)),
    n_lt_3_w,
    seq([
      rw([thm("st")]),
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      both([thm("val_ult"), thm("wasm_bool_zero")]),
      val_words_tac(),
      arw([]),
    ]),
    seq([
      rw([thm("st")]),
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      both([thm("val_ult"), thm("wasm_bool_zero")]),
      val_words_tac(),
      @proofutil.have_tm(
        @quote.elab_term(@quote.q("3 <= n"), ctx~),
        @int.asm_arith_tac,
      ),
      @tactics.first_x_assum(
        t => {
          if @basics.is_imp(@kernel.concl(t)) {
            @tactics.mp_tac(t)
          } else {
            @tactics.no_tac
          }
        },
      ),
      arw([]),
      strip(),
      arw([]),
    ]),
  ).src_pre(
    s.join_stack([n_lt_3_w], tok_in_regs(), tok_pre_fact, greedy_mem_h(slots)),
    seq([rw([thm("st"), l("APPEND")]), strip(), arw([])]),
  )

  let open_pool_tac = seq([
    src_get_fact_q(
      "enc_scan_size",
      [@quote.q("hist"), @quote.q("xs"), @quote.q("i"), @quote.q("ts")],
      ctx~,
      tac=arw([]),
    ),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("!(LENGTH(pool) == 0)"), ctx~),
      @int.asm_arith_tac,
    ),
  ])
  let gd_store_tok = src_fragment(
    "src_bb_greedy_store",
    greedy_scope +
      [i, ts, pool, slots, d] +
      [16, 17, 20, 31].map(idx => v_vars[idx]),
    rp_var,
    priced_st,
    greedy_loop_ops[19:].to_owned(),
    greedy_done,
    greedy_labs,
    [
      seq([
        open_pool_tac,
        rw([l("LENGTH_APPEND"), l("LENGTH_MAP")]),
        val_words_tac(),
        calc(),
        @int.asm_arith_tac,
      ]),
      @int.arith_tac,
      seq([
        open_pool_tac,
        src_get_fact_q(
          "enc_tape_snoc",
          [@quote.q("ts"), @quote.q("pool"), @quote.q("u")],
          ctx~,
          tac=arw([]),
        ),
        src_get_fact_q(
          "enc_scan_size",
          [
            @quote.q("hist"),
            @quote.q("xs"),
            @quote.q("i+k"),
            @quote.q("APPEND(ts,[u])"),
          ],
          ctx~,
          tac=arw([]),
        ),
        src_exs_term([
          @quote.elab_term(@quote.q("i+k"), ctx~),
          @quote.elab_term(@quote.q("APPEND(ts,[u])"), ctx~),
          @quote.elab_term(@quote.q("TL(pool)"), ctx~),
          slots,
          v_vars[16],
          v_vars[17],
          @proofutil.word32(d),
          @proofutil.word32(k),
          v_vars[20],
          t_vars[21],
          t_vars[22],
          t_vars[23],
          t_vars[24],
          t_vars[25],
          t_vars[26],
          @quote.elab_term(@quote.q("enc_token_word(u)"), ctx~),
          @quote.elab_term(@quote.q("word_add(src,word(i))"), ctx~),
          v_vars[31],
        ]),
        val_words_tac(),
        take_star(),
        arw(
          [
            thm("enc_empty_stack"),
            thm("enc_price_snoc"),
            @equal.gsym(w("WORD_ADD")),
            l("LENGTH_APPEND"),
            l("LENGTH"),
            a("ADD1"),
          ] + star_rules(),
        ),
        calc(),
        arw([a("ADD_CLAUSES")] + star_rules()),
        @tactics.try_tac(seq([@tactics.disch_tac, arw([])])),
        @int.asm_arith_tac,
      ]),
    ],
    rules=["src_arr_store_offset_3"] + store_rules,
    labs_tail=labs_v,
  )
  let gd_token_step = gd_tok_test
    .src_then(gd_pack_if)
    .src_then(gd_store_tok)
    .src_hide(
      [slots, n, d] + [16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 31].map(idx => v_vars[idx]),
    )
    .src_pre(
      @logic.triple_l_terms(@kernel.concl(gd_search.safe)).2,
      seq([
        rw(norm_st),
        gen(),
        @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
        src_exs_term([
          updated,
          k,
          @quote.elab_term(@quote.q("val(t18)"), ctx~),
          t_vars[16],
          t_vars[17],
          t_vars[20],
          t_vars[21],
          v_vars[22],
          v_vars[23],
          v_vars[24],
          v_vars[25],
          v_vars[26],
          v_vars[27],
          t_vars[31],
        ]),
        arw([w("WORD_VAL")]),
        both(star_rules()),
        arw([]),
        @tactics.disch_tac,
        @tactics.first_x_assum(
          t => {
            if @basics.is_imp(@kernel.concl(t)) {
              @tactics.mp_tac(
                @bool.mp(
                  t,
                  @kernel.assume_rule(@quote.elab_term(@quote.q("3 <= k"), ctx~)),
                ),
              )
            } else {
              @tactics.no_tac
            }
          },
        ),
        @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
        src_get_fact_q(
          "enc_scan_match",
          [
            @quote.q("hist"),
            @quote.q("xs"),
            @quote.q("i"),
            @quote.q("ts"),
            @quote.q("from"),
            @quote.q("k"),
          ],
          ctx~,
          tac=arw([]),
        ),
        arw([]),
        val_words_tac(),
        arw([]),
      ]),
    )
  let gd_iter = gd_start
    .src_then(gd_search)
    .src_then(gd_token_step)
    .src_hide([i, ts, pool, slots] + greedy_temps.map(idx => v_vars[idx]))
  let gd_proj = seq([
    strip(),
    src_get_fact_q(
      "enc_scan_size",
      [@quote.q("hist"), @quote.q("xs"), @quote.q("i"), @quote.q("ts")],
      ctx~,
      tac=arw([]),
    ),
    arw([]),
    src_exs_term([@quote.elab_term(@quote.q("LENGTH(xs)-i"), ctx~)]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([
          src_exs_term(
            [i, ts, pool, slots] + greedy_temps.map(idx => t_vars[idx]),
          ),
          arw([]),
        ]),
      ]),
    ),
  ])
  let gd_loop_blk = gd_iter
    .src_ranked(
      "src_bb_greedy_loop",
      r,
      @quote.elab_term(@quote.q("LENGTH(xs)"), ctx~),
      greedy_state(@quote.elab_term(@quote.q("true"))),
      gd_proj,
      gd_proj,
    )
    .src_block()

  // Assemble `fast_scan` (`fast_scan[0:7]`):
  let scan_in_regs = () => {
    let regs = base_regs()
    regs[8] = work
    regs[12] = zero_w
    regs[14] = tp
    regs[15] = zero_w
    regs[28] = @proofutil.word32(@proofutil.nat(10))
    regs
  }
  let scan_keep_req = @quote.elab_term(
    @quote.q(
      "val(tp)+131072 <= 4294967296 && LENGTH(pool) == 32768 && tp == word_add(work,word(64))",
    ),
    ctx~,
  )
  let scan_req = src_conjs([seed_ready_req, scan_keep_req])
  let scan_mem_h = (ws_heads : @kernel.Term) => {
    src_stars_h(
      [
        @proofutil.app("pts", [@proofutil.app("val", [hp]), hist]),
        @proofutil.app("pts", [@proofutil.app("val", [src]), xs]),
        @proofutil.app("arr", [@proofutil.app("val", [heads]), ws_heads]),
        @proofutil.app("arr", [@proofutil.app("val", [tp]), pool]),
      ],
      fp,
      s,
    )
  }
  let scan_fixed_vs = Array::makei(38, idx => idx)
    .filter(
      idx =>
        idx >= 4 &&
        idx != 8 &&
        idx != 12 &&
        idx != 13 &&
        idx != 14 &&
        idx != 15 &&
        idx != 28 &&
        !greedy_temps.contains(idx),
    )
    .map(idx => v_vars[idx])
  let scan_seed_test = src_fragment(
    "src_bb_seed_test",
    [hp, hist, src, xs, heads, slots, tp, pool, work, rp_var, fp, labs_v] +
      greedy_temps.map(idx => v_vars[idx]) +
      scan_fixed_vs,
    rp_var,
    s.join(scan_in_regs(), scan_req, scan_mem_h(slots)),
    fast_scan[:3].to_owned(),
    s.join_stack([seed_cond_w], scan_in_regs(), scan_req, scan_mem_h(slots)),
    [],
    [seq([arw([thm("val_uge")]), val_words_tac(), arw([])])],
    labs_tail=labs_v,
  )
  let after_seed_keep = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [slots, t_vars[15]] + seed_temps.map(idx => t_vars[idx]),
        src_conjs([
          scan_req,
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term({
              let regs = scan_in_regs()
              regs[15] = t_vars[15]
              for idx in seed_temps {
                regs[idx] = t_vars[idx]
              }
              regs
            }),
          ),
          scan_mem_h(slots),
        ]),
      ),
    ]),
  )
  let seed_extra_fp = @basics.list_mk_abs(
    @list.List([s.gs, s.ms, s.h]),
    src_conjs([
      scan_keep_req,
      src_stars_h(
        [@proofutil.app("arr", [@proofutil.app("val", [tp]), pool])],
        fp,
        s,
      ),
    ]),
  )
  let seed_in_scan = {
    safe: @equal.conv_rule(
      beta(),
      @kernel.inst_rule(
        @list.List([
          (work, v_vars[8]),
          (zero_w, v_vars[12]),
          (tp, v_vars[14]),
          (@proofutil.word32(@proofutil.nat(10)), v_vars[28]),
          (seed_extra_fp, fp),
        ]),
        seed_cond_if.safe,
      ),
    ),
    term: @equal.conv_rule(
      beta(),
      @kernel.inst_rule(
        @list.List([
          (work, v_vars[8]),
          (zero_w, v_vars[12]),
          (tp, v_vars[14]),
          (@proofutil.word32(@proofutil.nat(10)), v_vars[28]),
          (seed_extra_fp, fp),
        ]),
        seed_cond_if.term,
      ),
    ),
  }
    .src_pre(
      s.join_stack([seed_cond_w], scan_in_regs(), scan_req, scan_mem_h(slots)),
      seq([rw(norm_st + [l("APPEND")]), strip(), arw([])]),
    )
    .src_post(
      after_seed_keep,
      seq([
        rw(norm_st),
        strip(),
        @logic.subst_only("tp"),
        arw([]),
        src_exs_term(
          [slots, t_vars[15]] + seed_temps.map(idx => t_vars[idx]),
        ),
        both(star_rules()),
        arw([]),
      ]),
    )
  let gd_ready_work = @basics.subst(
    @list.List([(work, v_vars[8])]),
    greedy_state(@quote.elab_term(@quote.q("true"))),
  )
  let scan_init = src_fragment(
    "src_bb_scan_init",
    [hp, hist, src, xs, heads, tp, pool, work, rp_var, fp, labs_v] +
      [17, 18, 19, 20, 22, 23, 24, 25, 26, 27].map(idx => v_vars[idx]) +
      scan_fixed_vs,
    rp_var,
    after_seed_keep,
    fast_scan[4:6].to_owned(),
    gd_ready_work,
    [],
    [
      seq([
        src_exs_term([
          @proofutil.nat(0),
          @quote.elab_term(@quote.q("(NIL : List[FixedToken])")),
          pool,
          slots,
          t_vars[16],
          v_vars[17],
          v_vars[18],
          v_vars[19],
          v_vars[20],
          t_vars[21],
          v_vars[22],
          v_vars[23],
          v_vars[24],
          v_vars[25],
          v_vars[26],
          v_vars[27],
          t_vars[30],
          t_vars[31],
        ]),
        arw([
          thm("enc_scan_init"),
          thm("enc_price_nil"),
          l("MAP"),
          l("APPEND"),
          l("LENGTH"),
          a("ADD_CLAUSES"),
        ]),
      ]),
    ],
    labs_tail=labs_v,
  )
  let gd_in_scan = {
    safe: @kernel.inst_rule(@list.List([(work, v_vars[8])]), gd_loop_blk.safe),
    term: @kernel.inst_rule(@list.List([(work, v_vars[8])]), gd_loop_blk.term),
  }
  let fast_scan_frag = scan_seed_test
    .src_then(seed_in_scan)
    .src_then(scan_init)
    .src_then(gd_in_scan)

  // --------------------------------------------------------------------------
  // 4d. Assemble full Fast mode (`mode == word(1)`) contract
  // --------------------------------------------------------------------------
  let params = [
    hp,
    @quote.elab_term(@quote.q("(word(LENGTH(hist)) : Word[32])"), ctx~),
    src,
    @quote.elab_term(@quote.q("(word(LENGTH(xs)) : Word[32])"), ctx~),
    @quote.elab_term(@quote.q("word_add(dst,word(LENGTH(wire)))"), ctx~),
    @quote.elab_term(@quote.q("(word(LENGTH(buf)-LENGTH(wire)) : Word[32])"), ctx~),
    one_w,
    @proofutil.app("wasm_bool", [stop]),
    work,
  ]
  let lc0 = params + Array::make(29, zero_w)
  let tape_ptr = @quote.elab_term(@quote.q("word_add(work,word(64))"), ctx~)
  let heads_ptr = @quote.elab_term(@quote.q("word_add(work,word(131136))"), ctx~)
  let block_old = [
    m0,
    m1,
    @proofutil.word32(carry),
    @proofutil.word32(rembits),
    m4,
    m5,
  ]
  let fast_req = @quote.elab_term(
    @quote.q(
      (
        #|zfact &&
        #|LENGTH(buf) < 2147483648 && val(dst)+LENGTH(buf) <= 4294967296 && val(work)+64 <= 4294967296 &&
        #|LENGTH(wire) <= LENGTH(buf) && rembits < 8 && carry < EXP(2,rembits) &&
        #|LENGTH(hist) <= 32768 && LENGTH(xs) <= 32768 &&
        #|val(hp)+LENGTH(hist) <= 4294967296 && val(src)+LENGTH(xs) <= 4294967296 &&
        #|val(work)+196672 <= 4294967296 &&
        #|LENGTH(tape0) == 32768 && LENGTH(heads0) == 16384
      ),
    ),
    ctx~,
  )
  let pre_mem_h = src_stars_h(
    src_controls_array(work, block_old) +
    [
      @proofutil.app("pts", [@proofutil.app("val", [hp]), hist]),
      @proofutil.app("pts", [@proofutil.app("val", [src]), xs]),
      @proofutil.app("enc_out", [dst, buf, wire]),
      @proofutil.app("arr", [@proofutil.app("val", [tape_ptr]), tape0]),
      @proofutil.app("arr", [@proofutil.app("val", [heads_ptr]), heads0]),
    ],
    fp,
    s,
  )
  let pre = src_body_pre(s, args, params, zeros_tm, fast_req, pre_mem_h)

  let fast_room_tm = @quote.elab_term(
    @quote.q(
      "LENGTH(wire)+FST(fast_cost(stop,rembits,LENGTH(xs),enc_price(ts))) <= LENGTH(buf)",
    ),
    ctx~,
  )
  let fast_res_w = @quote.elab_term(
    @quote.q(
      "(if LENGTH(wire)+FST(fast_cost(stop,rembits,LENGTH(xs),enc_price(ts))) <= LENGTH(buf) { (word(FST(fast_cost(stop,rembits,LENGTH(xs),enc_price(ts)))) : Word[32]) } else { word(4294967294) })",
    ),
    ctx~,
  )
  let fast_changed = [
    @quote.elab_term(@quote.q("word_add(m0,word(LENGTH(xs)))"), ctx~),
    @quote.elab_term(
      @quote.q("word_add(m1,word(FST(fast_cost(stop,rembits,LENGTH(xs),enc_price(ts)))))"),
      ctx~,
    ),
    @proofutil.word32(y),
    @proofutil.word32(s_num),
    @quote.elab_term(@quote.q("(word(LENGTH(ts)) : Word[32])"), ctx~),
    @quote.elab_term(
      @quote.q("wasm_bool(fast_use_fixed(rembits,LENGTH(xs),enc_price(ts)))"),
      ctx~,
    ),
  ]
  let keep_fast_mem = (out_tm : @kernel.Term, ws_ctrl : Array[@kernel.Term]) => {
    src_stars_h(
      src_controls_array(work, ws_ctrl) +
      [
        @proofutil.app("pts", [@proofutil.app("val", [hp]), hist]),
        @proofutil.app("pts", [@proofutil.app("val", [src]), xs]),
        @proofutil.app("enc_out", [dst, buf, out_tm]),
        @proofutil.app("arr", [@proofutil.app("val", [tape_ptr]), tape]),
        @proofutil.app("arr", [@proofutil.app("val", [heads_ptr]), slots]),
      ],
      fp,
      s,
    )
  }
  let post = s.bind(
    src_exs(
      [ts, tape, slots, next, y, s_num],
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.values_term([fast_res_w])),
        zfact,
        @quote.elab_term(
          @quote.q(
            "enc_scan(hist,xs,LENGTH(xs),ts) && LENGTH(tape) == 32768 && LENGTH(slots) == 16384",
          ),
          ctx~,
        ),
        @proofutil.app("COND", [
          fast_room_tm,
          src_conjs([
            @quote.elab_term(
              @quote.q("enc_plan(hist,xs,wire,carry,rembits,stop,ts,next,y,s)"),
              ctx~,
            ),
            keep_fast_mem(next, fast_changed),
          ]),
          keep_fast_mem(wire, block_old),
        ]),
      ]),
    ),
  )

  let lc_loaded = lc0.copy()
  lc_loaded[10] = @proofutil.word32(carry)
  lc_loaded[11] = @proofutil.word32(rembits)
  lc_loaded[13] = heads_ptr
  lc_loaded[14] = tape_ptr
  lc_loaded[28] = @proofutil.word32(@proofutil.nat(10))

  let fast_loads = src_fragment(
    "src_bb_fast_loads",
    domain_vars + [labs_v],
    post,
    s.join(lc0, fast_req, pre_mem_h),
    fast_arm[:19].to_owned(),
    s.join_stack([zero_w], lc_loaded, fast_req, pre_mem_h),
    [],
    [
      seq([
        take_star(),
        both(star_rules() + [@wasm.thm("wasm_bool")]),
        @tactics.conv_tac(@words.word_reduce_conv),
        arw([]),
      ]),
    ],
    rules=store_rules,
    labs_tail=labs_v,
  )
  let scan_frame_fp = @basics.list_mk_abs(
    @list.List([s.gs, s.ms, s.h]),
    src_conjs([
      zfact,
      @quote.elab_term(
        @quote.q(
          "LENGTH(buf) < 2147483648 && val(dst)+LENGTH(buf) <= 4294967296 && val(work)+196672 <= 4294967296 && LENGTH(wire) <= LENGTH(buf) && rembits < 8 && carry < EXP(2,rembits)",
        ),
        ctx~,
      ),
      src_stars_h(
        src_controls_array(work, block_old) +
        [@proofutil.app("enc_out", [dst, buf, wire])],
        fp,
        s,
      ),
    ]),
  )
  let scan_pairs = Array::makei(38, idx => idx)
    .filter(
      idx =>
        idx >= 4 &&
        idx != 8 &&
        idx != 12 &&
        idx != 13 &&
        idx != 14 &&
        idx != 15 &&
        idx != 28,
    )
    .map(idx => (lc_loaded[idx], v_vars[idx]))
  let scan_in_fast0 = {
    safe: @equal.conv_rule(
      beta(),
      @kernel.inst_rule(
        @list.List(
          scan_pairs +
          [
            (tape_ptr, tp),
            (heads_ptr, heads),
            (tape0, pool),
            (heads0, slots),
            (post, rp_var),
            (scan_frame_fp, fp),
          ],
        ),
        fast_scan_frag.safe,
      ),
    ),
    term: @equal.conv_rule(
      beta(),
      @kernel.inst_rule(
        @list.List(
          scan_pairs +
          [
            (tape_ptr, tp),
            (heads_ptr, heads),
            (tape0, pool),
            (heads0, slots),
            (post, rp_var),
            (scan_frame_fp, fp),
          ],
        ),
        fast_scan_frag.term,
      ),
    ),
  }
  let scan_after_st = @logic.triple_l_terms(@kernel.concl(scan_in_fast0.safe)).2
  let scan_if_fast = {
    safe: @kernel.inst_rule(
      @list.List([(@lists.mk_cons(scan_after_st, labs_v), labs_v)]),
      scan_in_fast0.safe,
    ),
    term: @kernel.inst_rule(
      @list.List([(@lists.mk_cons(scan_after_st, labs_v), labs_v)]),
      scan_in_fast0.term,
    ),
  }
    .src_if_const(
      s.exact_st(lc_loaded, fast_req, pre_mem_h),
      fast_arm[19],
      0,
      seq([
        rw(norm_st),
        src_enter(),
        src_get_fact_q(
          "enc_dest",
          [@quote.q("work"), @quote.q("64")],
          ctx~,
          tac=@int.asm_arith_tac,
        ),
        src_get_fact_q(
          "enc_dest",
          [@quote.q("work"), @quote.q("131136")],
          ctx~,
          tac=@int.asm_arith_tac,
        ),
        both(star_rules()),
        arw([]),
        @int.asm_arith_tac,
      ]),
    )
    .src_pre(
      s.join_stack([zero_w], lc_loaded, fast_req, pre_mem_h),
      seq([rw([thm("st"), l("APPEND")]), src_enter(), arw([])]),
    )

  let lc_tx_fast = lc_loaded.copy()
  lc_tx_fast[15] = @quote.elab_term(@quote.q("(word(LENGTH(xs)) : Word[32])"), ctx~)
  for idx in greedy_temps {
    lc_tx_fast[idx] = v_vars[idx]
  }
  let tx_fast_pairs = Array::makei(38, idx => idx)
    .filter(
      idx =>
        lc_tx_fast[idx] != v_vars[idx] &&
        idx != 12 &&
        idx != 28,
    )
    .map(idx => (lc_tx_fast[idx], v_vars[idx]))
  let tx_fast_fp = @basics.list_mk_abs(
    @list.List([s.gs, s.ms, s.h]),
    src_conjs([
      zfact,
      @quote.elab_term(@quote.q("LENGTH(slots) == 16384"), ctx~),
      src_stars_h(
        [
          @proofutil.app("pts", [@proofutil.app("val", [hp]), hist]),
          @proofutil.app("arr", [@proofutil.app("val", [heads_ptr]), slots]),
        ],
        fp,
        s,
      ),
    ]),
  )
  let close_fast_case = (tail_tms : Array[@kernel.Term]) => {
    seq([
      src_exs_term(
        [
          ts,
          @quote.elab_term(@quote.q("APPEND(MAP(enc_token_word,ts),pool)"), ctx~),
          slots,
        ] + tail_tms,
      ),
      both(star_rules()),
      arw([l("LENGTH_APPEND"), l("LENGTH_MAP")]),
    ])
  }
  let tx_in_fast = {
    safe: @equal.conv_rule(
      beta(),
      @kernel.inst_rule(
        @list.List(
          tx_fast_pairs +
          [
            (tape_ptr, tp),
            (@proofutil.word32(carry), src_word_var("m2")),
            (@proofutil.word32(rembits), src_word_var("m3")),
            (tx_fast_fp, fp),
          ],
        ),
        src_tx.safe,
      ),
    ),
    term: @equal.conv_rule(
      beta(),
      @kernel.inst_rule(
        @list.List(
          tx_fast_pairs +
          [
            (tape_ptr, tp),
            (@proofutil.word32(carry), src_word_var("m2")),
            (@proofutil.word32(rembits), src_word_var("m3")),
            (tx_fast_fp, fp),
          ],
        ),
        src_tx.term,
      ),
    ),
  }
    .src_returns(
      post,
      @tactics.thenl(
        seq([rw(norm_only), strip()]),
        @list.List([
          close_fast_case([
            @quote.elab_term(@quote.q("(NIL : List[Word[8]])")),
            @proofutil.nat(0),
            @proofutil.nat(0),
          ]),
          close_fast_case([next, y, s_num]),
        ]),
      ),
    )
    .src_hide([ts, pool, slots] + greedy_temps.map(idx => v_vars[idx]))
    .src_pre(
      scan_after_st,
      seq([
        rw(norm_st),
        strip(),
        @logic.subst_only("i"),
        src_exs_term(
          [ts, pool, slots] + greedy_temps.map(idx => t_vars[idx]),
        ),
        src_get_fact_q(
          "enc_dest",
          [@quote.q("work"), @quote.q("64")],
          ctx~,
          tac=@int.asm_arith_tac,
        ),
        both(star_rules()),
        arw([]),
        @int.asm_arith_tac,
      ]),
    )

  let false_st = s.bind(@quote.elab_term(@quote.q("false")))
  let active_fast = fast_loads.src_then(scan_if_fast).src_then(tx_in_fast)
  let outer_if_fast = {
    safe: @kernel.inst_rule(
      @list.List([(@lists.mk_cons(false_st, labs_v), labs_v)]),
      active_fast.safe,
    ),
    term: @kernel.inst_rule(
      @list.List([(@lists.mk_cons(false_st, labs_v), labs_v)]),
      active_fast.term,
    ),
  }.src_if_const(
    s.exact_st(lc0, fast_req, pre_mem_h),
    ops[1],
    1,
    seq([rw([thm("st")]), src_enter(), arw([])]),
  )
  let get_mode_fast = src_fragment(
    "src_bb_fast_mode",
    domain_vars + [labs_v],
    post,
    s.join(lc0, fast_req, pre_mem_h),
    [ops[0]],
    s.join_stack([one_w], lc0, fast_req, pre_mem_h),
    [],
    [],
    labs_tail=labs_v,
  )
  let body_fast = get_mode_fast
    .src_then(
      outer_if_fast.src_pre(
        s.join_stack([one_w], lc0, fast_req, pre_mem_h),
        seq([rw([thm("st"), l("APPEND")]), strip(), arw([])]),
      ),
    )
    .src_unreachable_tail(ops[2:].to_owned())
    .src_pre(
      pre,
      seq([strip(), arw([l("APPEND")])]),
    )
  let post_list = @lists.mk_list(@list.List([post]), sassn_ty)
  let closed_frag = {
    safe: @kernel.inst_rule(@list.List([(post_list, labs_v)]), body_fast.safe),
    term: @kernel.inst_rule(@list.List([(post_list, labs_v)]), body_fast.term),
  }
  close_source_body(
    "deflate_basic_block_source_code",
    native_thm,
    zeros_thm,
    pre,
    post,
    domain_vars,
    args,
    closed_frag,
  )
}

///|
fn prove_source_block() -> Unit raise {
  prove_source_block_helpers()
  let prefix = "deflate_basic_block_source"
  let code = basic_block_func.code_term()
  let named = @logic.program_term(
    prefix + "_code",
    code,
    doc="Inline basic_block from zlib.wasm/raw/deflate/deflate.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
  )
  let env = src_module_env()
  let inst = env[3]
  let sig = basic_block_func.signature_term()
  let locals = basic_block_func.locals_term()
  src_define_body(
    prefix + "_native",
    [inst],
    @proofutil.app("Func_native", [inst, sig, locals, named]),
  )
  let zeros_tm = src_zeros_term(29)
  let zeros_thm = @logic.lemma_term(
    prefix + "_zeros",
    @basics.mk_eq(
      @proofutil.app("n_zeros", [locals]),
      @proofutil.app("SOME", [zeros_tm]),
    ),
    zeros_tac(),
  )
  let native_thm = thm(prefix + "_native")

  let store_total = prove_basic_block_store_source(
    native_thm, zeros_thm, zeros_tm,
  )
  @logic.record(
    "deflate_basic_block_store_source_total",
    store_total,
    kind="theorem",
    doc="Store-mode (mode == 0) total correctness for inline basic_block.",
  )

  let (src_tx, v_vars, t_vars) = build_source_fast_transaction()
  let std_total = prove_basic_block_standard_source(
    native_thm, zeros_thm, zeros_tm, src_tx, v_vars,
  )
  @logic.record(
    "deflate_basic_block_standard_source_total",
    std_total,
    kind="theorem",
    doc="Standard fallback-mode (mode == 2) total correctness for inline basic_block.",
  )

  let fast_total = prove_basic_block_fast_source(
    native_thm, zeros_thm, zeros_tm, src_tx, v_vars, t_vars,
  )
  @logic.record(
    "deflate_basic_block_fast_source_total",
    fast_total,
    kind="theorem",
    doc="Fast-mode (mode == 1) total correctness for inline basic_block.",
  )

  @logic.record(
    prefix + "_total",
    @bool.conj(store_total, @bool.conj(fast_total, std_total)),
    kind="theorem",
    doc="Inline basic_block total correctness across Store (mode == 0), Fast (mode == 1), and Standard fallback (mode == 2) modes.",
  )
}
