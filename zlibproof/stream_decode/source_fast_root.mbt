// Total-correctness proof for the `#hol.wat` source inline-WAT root-table
// builder `fast_root` in `zlib.wasm/raw/stream_decode/fast.wasm.mbt`.
// Pure typed `@wasm.WasmFunc` and `@quote` elaboration; reuses `sd_root_valid`,
// `sd_root_zero`, `sd_root_write`, `sd_rev_step`, `sd_rev_word_step`, and
// `sd_pack_ent`.

///|
fn prove_fast_root_source() -> Unit raise {
  let s = src_state_vars()
  let p = src_word_var("p")
  let roff = src_word_var("roff")
  let toff = src_word_var("toff")
  let rbits = src_word_var("rbits")
  let root = src_bytes_var("root")
  let rows = src_bytes_var("rows")
  let lens = src_nums_var("lens")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let rp = src_assertion("rp")
  let drank = src_num_var("drank")
  let krank = src_num_var("krank")
  let brank = src_num_var("brank")
  let frank = src_num_var("frank")

  let root1 = src_bytes_var("root1")
  let maxd = src_word_var("maxd")
  let d = src_word_var("d")
  let idx = src_word_var("idx")
  let cnt = src_word_var("cnt")
  let fc = src_word_var("fc")
  let off = src_word_var("off")
  let stride = src_word_var("stride")
  let k = src_word_var("k")
  let sym = src_word_var("sym")
  let ent = src_word_var("ent")
  let code = src_word_var("code")
  let rev = src_word_var("rev")
  let b = src_word_var("b")
  let z16 = src_zeros_term(16)

  let ctx = s.args() +
    [
      p, roff, toff, rbits, root, rows, lens, fp, args, drank, krank, brank,
      frank, root1, maxd, d, idx, cnt, fc, off, stride, k, sym, ent, code, rev,
      b,
    ]

  let fr_guard = @quote.elab_term(
    @quote.q(
      (
        #|1 <= val(rbits) && val(rbits) <= 9 &&
        #|val(p)+val(roff)+2*EXP(2,val(rbits)) <= 4294967296 &&
        #|val(p)+val(toff)+LENGTH(rows) <= 4294967296 &&
        #|LENGTH(root) == 2*EXP(2,val(rbits)) &&
        #|192+2*LENGTH(lens) <= LENGTH(rows) && LENGTH(lens) <= 288 &&
        #|sd_alphabet(lens,15) && sd_canonical(rows,0,lens,15)
      ),
    ),
    ctx~,
  )
  let fg_v = @kernel.mk_var("fg_v", @kernel.bool_ty)
  let z16_v = src_value_var("z16_v")
  let pre0 = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,z16_v) &&
          #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(roff)),V_num(ConstInt32(toff)),V_num(ConstInt32(rbits))] &&
          #|fg_v &&
          #|star(pts(val(word_add(p,roff)),root),star(pts(val(word_add(p,toff)),rows),fp(gs,ms)),h)
        ),
      ),
      ctx=ctx + [z16_v, fg_v],
    ),
  )
  let pre = @kernel.vsubst(
    @list.List([(z16, z16_v), (fr_guard, fg_v)]),
    pre0,
  )
  let post = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL &&
          #|(∃ root1 : List[Word[8]],
          #|  sd_root_valid(root1,lens,val(rbits)) &&
          #|  star(pts(val(word_add(p,roff)),root1),star(pts(val(word_add(p,toff)),rows),fp(gs,ms)),h))
        ),
      ),
      ctx~,
    ),
  )

  // Reflected bit step with `(rev << 1) | (code & 1)` order matching source `fast.wasm.mbt`.
  let bit_ctx = [src_word_var("x"), src_word_var("y")]
  let or_sym = @tactics.prove(
    @quote.elab_term(
      @quote.q("∀ x : Word[32], ∀ y : Word[32], word_or(x,y) == word_or(y,x)"),
    ),
    seq([
      gen,
      @tactics.accept_tac(
        @words.bitblast_rule(
          @quote.elab_term(
            @quote.q("word_or(x,y) == word_or(y,x)"),
            ctx=bit_ctx,
          ),
        ),
      ),
    ]),
  )
  let src_rev_word_step = @logic.lemma_q(
    "sd_src_rev_word_step",
    @quote.q(
      (
        #|∀ rev : Word[32], ∀ code : Word[32],
        #|  val(rev) < 1024 →
        #|  val(word_or(word_jshl(rev,word(1)),word_and(code,word(1)))) == 2*val(rev)+MOD(val(code),2) &&
        #|  val(word_jushr(code,word(1))) == DIV(val(code),2)
      ),
    ),
    seq([
      gen,
      @tactics.disch_tac,
      @tactics.conv_tac(@equal.once_depth_conv(@simp.rewr_conv(or_sym))),
      @tactics.match_mp_tac(thm("sd_rev_word_step")),
      arw([]),
    ]),
  )

  let fr_rws = [
    thm("sd_shl1_val"),
    thm("sd_shl_1"),
    thm("sd_shl_2"),
    thm("sd_pack_ent"),
    src_rev_word_step,
    thm("wasm_bool_zero"),
    thm("val_add_nowrap"),
    thm("val_sub_nowrap"),
    @words.thm("WORD_VAL"),
    @words.thm("VAL_WORD_0"),
    @arith.thm("ADD_CLAUSES"),
    @arith.thm("MULT_CLAUSES"),
  ]
  let fr_rules = [
    "sd_select",
    "sd_fr_load0",
    "sd_fr_load32",
    "sd_fr_load16",
    "sd_table_store16",
    "st_memory_fill",
  ] +
  @logic.step_rules

  // In source `fast.wasm.mbt`, locals 4..19 (16 locals) are:
  // `[root_ptr, tab_ptr, rsize, maxd, d, idx, cnt, fc, off, stride, k, sym, ent, code, rev, b]`!
  let state_vars = [
    root1, maxd, d, idx, cnt, fc, off, stride, k, sym, ent, code, rev, b,
  ]
  let root_ptr = @quote.elab_term(@quote.q("word_add(p,roff)"), ctx~)
  let tab_ptr = @quote.elab_term(@quote.q("word_add(p,toff)"), ctx~)
  let rsize_tm = @quote.elab_term(@quote.q("(word(EXP(2,val(rbits))) : Word[32])"), ctx~)
  let std_locs = @proofutil.values_term([
    p, roff, toff, rbits, root_ptr, tab_ptr, rsize_tm, maxd, d, idx, cnt, fc,
    off, stride, k, sym, ent, code, rev, b,
  ])

  let mk_view = (locs_tm : @kernel.Term, fact_tm : @kernel.Term, r_tm : @kernel.Term) => {
    let lc_v = src_value_var("lc_v")
    let fc_v = @kernel.mk_var("fc_v", @kernel.bool_ty)
    let rt_v = src_bytes_var("rt_v")
    let body0 = @quote.elab_term(
      @quote.q(
        (
          #|(fg_v && fc_v) &&
          #|st(NIL,lc_v,
          #|  (gs1 : List[Value]) => (ms1 : Num) =>
          #|    star(pts(val(word_add(p,roff)),rt_v),star(pts(val(word_add(p,toff)),rows),fp(gs1,ms1))),
          #|  vs,lc,gs,ms,h)
        ),
      ),
      ctx=ctx + [fg_v, fc_v, lc_v, rt_v],
    )
    let body = @kernel.vsubst(
      @list.List([
        (fr_guard, fg_v),
        (fact_tm, fc_v),
        (locs_tm, lc_v),
        (r_tm, rt_v),
      ]),
      body0,
    )
    s.bind(body)
  }
  let mk_ex = (fact_tm : @kernel.Term) => {
    let view = mk_view(std_locs, fact_tm, root1)
    let (_, body) = @basics.strip_abs(view)
    s.bind(@bool.list_mk_exists(@list.List(state_vars), body))
  }

  let top_ops = @basics.dest_list(fast_root_func.code_term()).to_array()
  let clamp_if_idx = top_ops
    .search_by(op => @logic.head_name(op) == "If")
    .unwrap()
  let depth_blk_idx = top_ops.length() - 1
  assert_eq(@logic.head_name(top_ops[depth_blk_idx]), "Block")
  let depth_ops = @basics.dest_list(
    parts(@basics.dest_list(parts(top_ops[depth_blk_idx])[1]).to_array()[0])[1],
  ).to_array()
  let k_blk_idx = depth_ops
    .search_by(op => @logic.head_name(op) == "Block")
    .unwrap()
  let k_ops = @basics.dest_list(
    parts(@basics.dest_list(parts(depth_ops[k_blk_idx])[1]).to_array()[0])[1],
  ).to_array()
  let rev_idx = k_ops.search_by(op => @logic.head_name(op) == "Loop").unwrap()
  let fill_idx = rev_idx + 1
  assert_eq(@logic.head_name(k_ops[fill_idx]), "Loop")
  let rev_ops = @basics.dest_list(@kernel.rand(k_ops[rev_idx])).to_array()
  let fill_ops = @basics.dest_list(@kernel.rand(k_ops[fill_idx])).to_array()

  let rp_ls = src_labels_term(rp, [rp])
  let w0 = @proofutil.word32(@proofutil.nat(0))
  let clamped_tm = @quote.elab_term(
    @quote.q("if word_ugt(word(sd_at(rows,0)),rbits) { rbits } else { word(sd_at(rows,0)) }"),
    ctx~,
  )
  let zero_root_tm = @quote.elab_term(
    @quote.q("REPLICATE(2*EXP(2,val(rbits)),(word(0) : Word[8]))"),
    ctx~,
  )
  let after_clamp_locs = @proofutil.values_term(
    [p, roff, toff, rbits, root_ptr, tab_ptr, rsize_tm, clamped_tm] +
    Array::make(12, w0),
  )
  let after_clamp = mk_view(
    after_clamp_locs,
    @quote.elab_term(@quote.q("true")),
    zero_root_tm,
  )

  let depth_fact = @quote.elab_term(
    @quote.q(
      "1 <= val(d) && val(d) <= val(maxd)+1 && val(maxd) <= val(rbits) && sd_root_valid(root1,lens,val(rbits))",
    ),
    ctx~,
  )
  let df_v = @kernel.mk_var("df_v", @kernel.bool_ty)
  let with_df = (q_extra : @quote.Quote) => {
    @kernel.vsubst(
      @list.List([(depth_fact, df_v)]),
      @quote.elab_term(q_extra, ctx=ctx + [df_v]),
    )
  }
  let init_post = mk_ex(with_df(@quote.q("df_v && val(d) == 1")))
  let depth_back = mk_ex(
    with_df(@quote.q("df_v && val(maxd)+1-val(d) < drank")),
  )
  let depth_exit = mk_ex(depth_fact)

  let fr_init_prep = seq([
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q("EXP(2,val(rbits)) <= EXP(2,9) && 0 < EXP(2,val(rbits))"),
        ctx~,
      ),
      seq([
        rw([@arith.thm("LE_EXP")]),
        @tactics.mp_tac(
          @bool.ispecl(
            @list.List([
              @proofutil.nat(2),
              @proofutil.app("val", [rbits]),
            ]),
            @arith.thm("EXP_EQ_0"),
          ),
        ),
        @int.asm_arith_tac,
      ]),
    ),
    @tactics.pop_assum(t => @tactics.mp_tac(t)),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
    @tactics.mp_tac(
      @proofutil.at_q("sd_shl1_val", [@quote.q("rbits")], ctx~),
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
    ),
    @tactics.mp_tac(
      @proofutil.at_q("sd_shl_1", [@quote.q("word_jshl(word(1),rbits)")], ctx~),
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
    ),
  ])
  let fr_init_if_arm = seq([
    fr_init_prep,
    @tactics.repeat_tac(@tactics.conj_tac),
    @tactics.first(
      @list.List([
        @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
        @logic.solve(
          seq([
            rw([
              @equal.gsym(@words.thm("VAL_EQ")),
              @words.thm("VAL_WORD"),
              @words.thm("DIMINDEX_32"),
            ]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            arw([]),
            @tactics.conv_tac(@equal.sym_conv),
            @tactics.match_mp_tac(@arith.thm("MOD_LT")),
            @int.asm_arith_tac,
          ]),
        ),
        @logic.solve(
          seq([
            @tactics.first_x_assum(t => {
              guard @logic.head_name(@kernel.concl(t)) == "star" else {
                return @tactics.no_tac
              }
              @tactics.mp_tac(t)
            }),
            arw([@words.thm("WORD_ZX_0")]),
            @tactics.disch_then(t => @tactics.accept_tac(t)),
          ]),
        ),
      ]),
    ),
  ])

  let init_part1 = src_fragment(
    "sd_fr_source_clamp",
    rp,
    pre,
    top_ops[:clamp_if_idx + 1].to_owned(),
    after_clamp,
    rp_ls,
    rules=fr_rules,
    rws=fr_rws + [@lists.thm("APPEND")],
    vcs=[
      seq([
        fr_init_prep,
        @tactics.mp_tac(
          @proofutil.at_q("val_add_nowrap", [@quote.q("p"), @quote.q("roff")], ctx~),
        ),
        @int.asm_arith_tac,
      ]),
      seq([
        @tactics.mp_tac(
          @proofutil.at_q("val_add_nowrap", [@quote.q("p"), @quote.q("toff")], ctx~),
        ),
        @int.asm_arith_tac,
      ]),
      fr_init_if_arm,
      fr_init_if_arm,
    ],
  )
  let init_part2 = src_fragment(
    "sd_fr_source_set_d1",
    rp,
    after_clamp,
    top_ops[clamp_if_idx + 1:depth_blk_idx].to_owned(),
    init_post,
    rp_ls,
    rws=fr_rws,
    vcs=[
      seq([
        @tactics.exists_tac(zero_root_tm),
        rw([@words.thm("VAL_WORD_1"), thm("sd_root_zero")]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(
              seq([
                rw([thm("val_ugt")]),
                @class.cond_cases_tac,
                @int.asm_arith_tac,
              ]),
            ),
            @logic.solve(@int.asm_arith_tac),
          ]),
        ),
      ]),
    ],
  )
  let pre_fill = init_part1.then_(init_part2)

  // Inner loop invariants (`kloop`, `revloop`, `fill`)
  let k_base = @quote.elab_term(
    @quote.q(
      (
        #|1 <= val(d) && val(d) <= val(maxd) && val(maxd) <= val(rbits) &&
        #|val(maxd)+1-val(d) == drank &&
        #|val(cnt) == count(lens,val(d)) && val(fc) == first(lens,val(d)) &&
        #|val(off) == sd_rank_start(lens,val(d)) && val(stride) == EXP(2,val(d)) &&
        #|val(k) <= val(cnt) && sd_root_valid(root1,lens,val(rbits))
      ),
    ),
    ctx~,
  )
  let kb_v = @kernel.mk_var("kb_v", @kernel.bool_ty)
  let with_kb = (q_extra : @quote.Quote) => {
    @kernel.vsubst(
      @list.List([(k_base, kb_v)]),
      @quote.elab_term(q_extra, ctx=ctx + [kb_v]),
    )
  }
  let k_enter = mk_ex(with_kb(@quote.q("kb_v && val(k) == 0")))
  let k_back = mk_ex(with_kb(@quote.q("kb_v && val(cnt)-val(k) < krank")))
  let k_exit = mk_ex(with_kb(@quote.q("kb_v && val(k) == val(cnt)")))

  let rev_base = with_kb(
    @quote.q(
      "kb_v && val(cnt)-val(k) == krank && val(k) < val(cnt) && val(ent) == 16*symbol_at(lens,val(d),val(k),0)+val(d)",
    ),
  )
  let rb_v = @kernel.mk_var("rb_v", @kernel.bool_ty)
  let with_rb = (q_extra : @quote.Quote) => {
    @kernel.vsubst(
      @list.List([(rev_base, rb_v)]),
      @quote.elab_term(q_extra, ctx=ctx + [rb_v]),
    )
  }
  let rev_inv_fact = with_rb(
    @quote.q(
      (
        #|rb_v && 1 <= val(b) && val(b) <= val(d) && val(rev) < EXP(2,val(d)-val(b)) &&
        #|val(rev)*EXP(2,val(b))+reverse_bits(val(b),val(code)) == reverse_bits(val(d),first(lens,val(d))+val(k))
      ),
    ),
  )
  let ri_v = @kernel.mk_var("ri_v", @kernel.bool_ty)
  let with_ri = (q_extra : @quote.Quote) => {
    @kernel.vsubst(
      @list.List([(rev_inv_fact, ri_v)]),
      @quote.elab_term(q_extra, ctx=ctx + [ri_v]),
    )
  }
  let rev_enter = mk_ex(
    with_rb(
      @quote.q(
        "rb_v && val(b) == val(d) && val(rev) == 0 && val(code) == first(lens,val(d))+val(k)",
      ),
    ),
  )
  let rev_back = mk_ex(with_ri(@quote.q("ri_v && val(b)-1 < brank")))
  let rev_done = mk_ex(
    with_rb(
      @quote.q(
        "rb_v && val(rev) == reverse_bits(val(d),first(lens,val(d))+val(k)) && val(rev) < EXP(2,val(d))",
      ),
    ),
  )

  let depth_loop_ls = [depth_back, depth_exit, rp]
  let k_loop_ls = [k_back, k_exit] + depth_loop_ls

  // 1. `$revloop`
  let rev_raw = src_fragment(
    "sd_fr_source_rev_body",
    rp,
    mk_view(std_locs, with_ri(@quote.q("ri_v && val(b)-1 == brank")), root1),
    rev_ops,
    rev_done,
    src_labels_term(rp, [rev_back] + k_loop_ls),
    rws=fr_rws,
    vcs=[
      seq([
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("EXP(2,val(d)-val(b)) <= EXP(2,9)"), ctx~),
          seq([rw([@arith.thm("LE_EXP")]), @int.asm_arith_tac]),
        ),
        @tactics.pop_assum(t => @tactics.mp_tac(t)),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @tactics.disch_tac,
        @tactics.mp_tac(
          @proofutil.at_q("val_sub_nowrap", [@quote.q("b"), @quote.q("word(1)")], ctx~),
        ),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            seq([rw([@words.thm("VAL_WORD_1")]), @int.asm_arith_tac]),
            @tactics.disch_tac,
          ]),
        ),
        @tactics.rule_assum_tac(
          @simp.rewrite_rule(ths([@words.thm("VAL_WORD_1")])),
        ),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("!(val(b)-1 == 0)"), ctx~),
          seq([
            @tactics.undisch_tac(
              @quote.elab_term(@quote.q("!(word_sub(b,word(1)) == word(0))"), ctx~),
            ),
            rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]),
            arw([]),
            @int.asm_arith_tac,
          ]),
        ),
        @tactics.mp_tac(
          @proofutil.at_q("sd_src_rev_word_step", [@quote.q("rev"), @quote.q("code")], ctx~),
        ),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
        ),
        @tactics.mp_tac(
          @proofutil.at_q(
            "sd_rev_step",
            [
              @quote.q("val(b)"),
              @quote.q("val(rev)"),
              @quote.q("val(code)"),
              @quote.q("reverse_bits(val(d),first(lens,val(d))+val(k))"),
            ],
            ctx~,
          ),
        ),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
        ),
        @proofutil.exs_term([@proofutil.value_list([]), @proofutil.value_list([])]),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            rw([@lists.thm("APPEND")]),
            seq([
              @tactics.exists_tac(root1),
              @proofutil.have_tm(
                @quote.elab_term(@quote.q("val(d) - brank == SUC(val(d) - val(b))"), ctx~),
                @int.asm_arith_tac,
              ),
              @tactics.mp_tac(
                @bool.ispecl(
                  @list.List([
                    @proofutil.app("val", [code]),
                    @proofutil.nat(2),
                  ]),
                  @arith.thm("DIVISION"),
                ),
              ),
              @tactics.disch_tac,
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.first(
                @list.List([
                  @logic.solve(@tactics.refl_tac),
                  @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                  @logic.solve(@int.asm_arith_tac),
                  @logic.solve(
                    seq([
                      @tactics.undisch_tac(
                        @quote.elab_term(
                          @quote.q(
                            "(2*val(rev)+MOD(val(code),2))*EXP(2,val(b)-1)+reverse_bits(val(b)-1,DIV(val(code),2)) == reverse_bits(val(d),first(lens,val(d))+val(k))",
                          ),
                          ctx~,
                        ),
                      ),
                      arw([]),
                    ]),
                  ),
                  @logic.solve(
                    seq([
                      arw([
                        @arith.thm("EXP"),
                        @arith.thm("MULT_CLAUSES"),
                        @arith.thm("ADD_CLAUSES"),
                      ]),
                      @int.asm_arith_tac,
                    ]),
                  ),
                ]),
              ),
            ]),
          ]),
        ),
      ]),
      seq([
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("EXP(2,val(d)-val(b)) <= EXP(2,9)"), ctx~),
          seq([rw([@arith.thm("LE_EXP")]), @int.asm_arith_tac]),
        ),
        @tactics.pop_assum(t => @tactics.mp_tac(t)),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @tactics.disch_tac,
        @tactics.mp_tac(
          @proofutil.at_q("val_sub_nowrap", [@quote.q("b"), @quote.q("word(1)")], ctx~),
        ),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            seq([rw([@words.thm("VAL_WORD_1")]), @int.asm_arith_tac]),
            @tactics.disch_tac,
          ]),
        ),
        @tactics.rule_assum_tac(
          @simp.rewrite_rule(ths([@words.thm("VAL_WORD_1")])),
        ),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("val(b) == 1"), ctx~),
          seq([
            @tactics.undisch_tac(
              @quote.elab_term(@quote.q("word_sub(b,word(1)) == word(0)"), ctx~),
            ),
            rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]),
            arw([]),
            @int.asm_arith_tac,
          ]),
        ),
        @tactics.mp_tac(
          @proofutil.at_q("sd_src_rev_word_step", [@quote.q("rev"), @quote.q("code")], ctx~),
        ),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
        ),
        @tactics.mp_tac(
          @proofutil.at_q(
            "sd_rev_step",
            [
              @quote.q("1"),
              @quote.q("val(rev)"),
              @quote.q("val(code)"),
              @quote.q("reverse_bits(val(d),first(lens,val(d))+val(k))"),
            ],
            ctx~,
          ),
        ),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            seq([
              @tactics.undisch_tac(
                @quote.elab_term(
                  @quote.q(
                    "val(rev)*EXP(2,val(b))+reverse_bits(val(b),val(code)) == reverse_bits(val(d),first(lens,val(d))+val(k))",
                  ),
                  ctx~,
                ),
              ),
              arw([]),
              @int.asm_arith_tac,
            ]),
            @tactics.disch_tac,
          ]),
        ),
        @tactics.rule_assum_tac(
          @simp.rewrite_rule(
            ths([
              @arith.thm("SUB_REFL"),
              @arith.thm("EXP"),
              thm("reverse_bits"),
              @arith.thm("MULT_CLAUSES"),
              @arith.thm("ADD_CLAUSES"),
            ]),
          ),
        ),
        @tactics.exists_tac(root1),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("val(d) == SUC(val(d) - 1)"), ctx~),
          @int.asm_arith_tac,
        ),
        @tactics.mp_tac(
          @bool.ispecl(
            @list.List([@proofutil.app("val", [code]), @proofutil.nat(2)]),
            @arith.thm("DIVISION"),
          ),
        ),
        @tactics.disch_tac,
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(arw([])),
            @logic.solve(
              seq([
                @tactics.undisch_tac(
                  @quote.elab_term(@quote.q("val(d) == SUC(val(d) - 1)"), ctx~),
                ),
                @tactics.disch_then(deq => {
                  seq([
                    @proofutil.have_tm(
                      @quote.elab_term(@quote.q("EXP(2,val(d)) == 2*EXP(2,val(d)-1)"), ctx~),
                      seq([
                        @tactics.conv_tac(
                          @equal.land_conv(@equal.rand_conv(_ => deq)),
                        ),
                        rw([@arith.thm("EXP")]),
                      ]),
                    ),
                    @tactics.undisch_tac(
                      @quote.elab_term(@quote.q("val(rev) < EXP(2,val(d)-val(b))"), ctx~),
                    ),
                    arw([]),
                    @int.asm_arith_tac,
                  ])
                }),
              ]),
            ),
          ]),
        ),
      ]),
    ],
  )
  let rev_rank_tac = seq([
    rw([thm("st")]),
    strip,
    arw([]),
    @proofutil.exs_term([
      @quote.elab_term(@quote.q("val(b) - 1"), ctx~),
    ]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([@proofutil.exs_term(state_vars), arw([]), @int.asm_arith_tac]),
      ]),
    ),
  ])
  let rev_piece = rev_raw.hide_vars(state_vars).ranked(
    "sd_fr_source_rev_loop",
    brank,
    @proofutil.nat(9),
    rev_enter,
    rev_rank_tac,
    seq([
      rw([thm("st")]),
      strip,
      arw([]),
      @proofutil.exs_term([
        @quote.elab_term(@quote.q("val(d) - 1"), ctx~),
      ]),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          @int.asm_arith_tac,
          seq([
            @proofutil.exs_term(state_vars),
            arw([
              @arith.thm("SUB_REFL"),
              @arith.thm("EXP"),
              @arith.thm("MULT_CLAUSES"),
              @arith.thm("ADD_CLAUSES"),
            ]),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )

  // 2. `$fill` loop
  let fill_inv_fact = with_rb(
    @quote.q(
      "rb_v && val(rev) < EXP(2,val(rbits)) && MOD(val(rev),EXP(2,val(d))) == reverse_bits(val(d),first(lens,val(d))+val(k))",
    ),
  )
  let fi_v = @kernel.mk_var("fi_v", @kernel.bool_ty)
  let with_fi = (q_extra : @quote.Quote) => {
    @kernel.vsubst(
      @list.List([(fill_inv_fact, fi_v)]),
      @quote.elab_term(q_extra, ctx=ctx + [fi_v]),
    )
  }
  let fill_back = mk_ex(
    with_fi(@quote.q("fi_v && EXP(2,val(rbits))-1-val(rev) < frank")),
  )
  let fill_done = mk_ex(
    with_kb(@quote.q("kb_v && val(cnt)-val(k) == krank && val(k) < val(cnt)")),
  )

  let fill_prep = seq([
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q(
          "EXP(2,val(rbits)) <= EXP(2,9) && EXP(2,val(d)) <= EXP(2,val(rbits)) && 0 < EXP(2,val(d))",
        ),
        ctx~,
      ),
      seq([
        rw([@arith.thm("LE_EXP")]),
        @tactics.mp_tac(
          @bool.ispecl(
            @list.List([@proofutil.nat(2), @proofutil.app("val", [d])]),
            @arith.thm("EXP_EQ_0"),
          ),
        ),
        @int.asm_arith_tac,
      ]),
    ),
    @tactics.pop_assum(t => @tactics.mp_tac(t)),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("LENGTH(root1) == 2*EXP(2,val(rbits))"), ctx~),
      seq([
        @tactics.undisch_tac(
          @quote.elab_term(@quote.q("sd_root_valid(root1,lens,val(rbits))"), ctx~),
        ),
        rw([thm("sd_root_valid")]),
        @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
        arw([]),
      ]),
    ),
    @tactics.mp_tac(@proofutil.at_q("sd_shl_1", [@quote.q("rev")], ctx~)),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
    ),
    @tactics.mp_tac(
      @proofutil.at_q("val_add_nowrap", [@quote.q("p"), @quote.q("roff")], ctx~),
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
    ),
  ])
  let fill_write_prep = seq([
    fill_prep,
    @tactics.mp_tac(
      @proofutil.at_q(
        "sd_root_write",
        [
          @quote.q("root1"),
          @quote.q("lens"),
          @quote.q("val(rbits)"),
          @quote.q("val(d)"),
          @quote.q("val(k)"),
          @quote.q("val(rev)"),
        ],
        ctx~,
      ),
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
    ),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("ent == word(16*symbol_at(lens,val(d),val(k),0)+val(d))"), ctx~),
      seq([
        rw([
          @equal.gsym(@words.thm("VAL_EQ")),
          @words.thm("VAL_WORD"),
          @words.thm("DIMINDEX_32"),
        ]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @tactics.mp_tac(
          @proofutil.at_q(
            "sd_symbol_bound",
            [@quote.q("lens"), @quote.q("val(d)"), @quote.q("val(k)"), @quote.q("0")],
            ctx~,
          ),
        ),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
        ),
        arw([]),
        @tactics.conv_tac(@equal.sym_conv),
        @tactics.match_mp_tac(@arith.thm("MOD_LT")),
        @int.asm_arith_tac,
      ]),
    ),
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q("sd_root_valid(sd_write16(root1,2*val(rev),ent),lens,val(rbits))"),
        ctx~,
      ),
      arw([]),
    ),
  ])
  let next_root1_tm = @quote.elab_term(
    @quote.q("sd_write16(root1,2*val(rev),ent)"),
    ctx~,
  )
  let fill_raw = src_fragment(
    "sd_fr_source_fill_body",
    rp,
    mk_view(
      std_locs,
      with_fi(@quote.q("fi_v && EXP(2,val(rbits))-1-val(rev) == frank")),
      root1,
    ),
    fill_ops,
    fill_done,
    src_labels_term(rp, [fill_back] + k_loop_ls),
    rules=fr_rules,
    rws=fr_rws,
    vcs=[
      seq([fill_prep, @int.asm_arith_tac]),
      seq([
        fill_write_prep,
        @tactics.mp_tac(
          @proofutil.at_q("val_add_nowrap", [@quote.q("rev"), @quote.q("stride")], ctx~),
        ),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
        ),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("val(word_add(rev,stride)) < EXP(2,val(rbits))"), ctx~),
          seq([
            @tactics.first_x_assum(t => {
              guard @logic.head_name(@kernel.concl(t)) == "word_ult" else {
                return @tactics.no_tac
              }
              @tactics.mp_tac(t)
            }),
            rw([
              thm("val_ult"),
              @words.thm("VAL_WORD"),
              @words.thm("DIMINDEX_32"),
            ]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @proofutil.have_tm(
              @quote.elab_term(
                @quote.q("MOD(EXP(2,val(rbits)),4294967296) == EXP(2,val(rbits))"),
                ctx~,
              ),
              seq([@tactics.match_mp_tac(@arith.thm("MOD_LT")), @int.asm_arith_tac]),
            ),
            arw([]),
          ]),
        ),
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q("MOD(val(rev)+EXP(2,val(d)),EXP(2,val(d))) == MOD(val(rev),EXP(2,val(d)))"),
            ctx~,
          ),
          seq([
            @tactics.mp_tac(
              @bool.ispecl(
                @list.List([
                  @quote.elab_term(@quote.q("val(rev)"), ctx~),
                  @quote.elab_term(@quote.q("EXP(2,val(d))"), ctx~),
                  @quote.elab_term(@quote.q("EXP(2,val(d))"), ctx~),
                ]),
                @arith.thm("MOD_ADD_MOD"),
              ),
            ),
            rw([
              @arith.thm("MOD_REFL"),
              @arith.thm("ADD_CLAUSES"),
              @arith.thm("MOD_MOD_REFL"),
            ]),
            @int.asm_arith_tac,
          ]),
        ),
        @proofutil.exs_term([@proofutil.value_list([]), @proofutil.value_list([])]),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            rw([@lists.thm("APPEND")]),
            seq([
              @tactics.exists_tac(next_root1_tm),
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.first(
                @list.List([
                  @logic.solve(seq([rw([@lists.thm("APPEND")]), @tactics.refl_tac])),
                  @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                  @logic.solve(@int.asm_arith_tac),
                  @logic.solve(arw([])),
                  @logic.solve(
                    seq([
                      @tactics.first_x_assum(t => {
                        guard @logic.head_name(@kernel.concl(t)) == "star" else {
                          return @tactics.no_tac
                        }
                        @tactics.mp_tac(t)
                      }),
                      arw([
                        @arith.thm("ADD_CLAUSES"),
                        @equal.gsym(thm("sd_write16")),
                      ]),
                      @tactics.disch_then(t => @tactics.accept_tac(t)),
                    ]),
                  ),
                ]),
              ),
            ]),
          ]),
        ),
      ]),
      seq([
        fill_write_prep,
        @tactics.exists_tac(next_root1_tm),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(
              seq([
                @tactics.first_x_assum(t => {
                  guard @logic.head_name(@kernel.concl(t)) == "star" else {
                    return @tactics.no_tac
                  }
                  @tactics.mp_tac(t)
                }),
                arw([
                  @arith.thm("ADD_CLAUSES"),
                  @equal.gsym(thm("sd_write16")),
                ]),
                @tactics.disch_then(t => @tactics.accept_tac(t)),
              ]),
            ),
          ]),
        ),
      ]),
    ],
  )
  let fill_rank_tac = seq([
    rw([thm("st")]),
    strip,
    arw([]),
    @proofutil.exs_term([
      @quote.elab_term(@quote.q("EXP(2,val(rbits))-1-val(rev)"), ctx~),
    ]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([@proofutil.exs_term(state_vars), arw([]), @int.asm_arith_tac]),
      ]),
    ),
  ])
  let fill_piece = fill_raw.hide_vars(state_vars).ranked(
    "sd_fr_source_fill_loop",
    frank,
    @proofutil.nat(512),
    rev_done,
    fill_rank_tac,
    seq([
      rw([thm("st")]),
      strip,
      arw([]),
      @proofutil.have_tm(
        @quote.elab_term(
          @quote.q("EXP(2,val(d)) <= EXP(2,val(rbits)) && EXP(2,val(rbits)) <= EXP(2,9)"),
          ctx~,
        ),
        seq([rw([@arith.thm("LE_EXP")]), @int.asm_arith_tac]),
      ),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      strip,
      @proofutil.have_tm(
        @quote.elab_term(@quote.q("MOD(val(rev),EXP(2,val(d))) == val(rev)"), ctx~),
        seq([@tactics.match_mp_tac(@arith.thm("MOD_LT")), @int.asm_arith_tac]),
      ),
      @proofutil.exs_term([
        @quote.elab_term(@quote.q("EXP(2,val(rbits))-1-val(rev)"), ctx~),
      ]),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          @int.asm_arith_tac,
          seq([@proofutil.exs_term(state_vars), arw([]), @int.asm_arith_tac]),
        ]),
      ),
    ]),
  )

  // 3. `$kloop`
  let k_ls_tm = src_labels_term(rp, k_loop_ls)
  let k_prep_ctx = seq([
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("val(k) < val(cnt)"), ctx~),
      seq([
        @tactics.first_x_assum(t => {
          guard @logic.show(@kernel.concl(t)).contains("word_uge") else {
            return @tactics.no_tac
          }
          @tactics.mp_tac(t)
        }),
        rw([thm("wasm_bool_zero"), thm("val_uge")]),
        @int.asm_arith_tac,
      ]),
    ),
    @tactics.assume_tac(
      @proofutil.at_q("sd_rank_bound", [@quote.q("lens"), @quote.q("val(d)")], ctx~),
    ),
    @tactics.mp_tac(
      @proofutil.at_q("val_add_nowrap", [@quote.q("p"), @quote.q("toff")], ctx~),
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
    ),
    @tactics.mp_tac(
      @proofutil.at_q("val_add_nowrap", [@quote.q("off"), @quote.q("k")], ctx~),
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
    ),
    @tactics.mp_tac(
      @proofutil.at_q("sd_shl_1", [@quote.q("word_add(off,k)")], ctx~),
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
    ),
  ])
  let k_prep = src_fragment(
    "sd_fr_source_k_prep",
    rp,
    mk_view(std_locs, with_kb(@quote.q("kb_v && val(cnt)-val(k) == krank")), root1),
    k_ops[:rev_idx].to_owned(),
    rev_enter,
    k_ls_tm,
    rules=fr_rules,
    rws=fr_rws,
    vcs=[
      // VC 1: BrIf(1) exit (k >= cnt => k == cnt)
      seq([
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("val(k) == val(cnt)"), ctx~),
          seq([
            @tactics.first_x_assum(t => {
              guard @logic.show(@kernel.concl(t)).contains("word_uge") else {
                return @tactics.no_tac
              }
              @tactics.mp_tac(t)
            }),
            rw([thm("wasm_bool_zero"), thm("val_uge")]),
            @int.asm_arith_tac,
          ]),
        ),
        @proofutil.exs_term([@proofutil.value_list([]), @proofutil.value_list([])]),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            rw([@lists.thm("APPEND")]),
            seq([
              @tactics.exists_tac(root1),
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.first(
                @list.List([
                  @logic.solve(@tactics.refl_tac),
                  @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                  @logic.solve(@int.asm_arith_tac),
                ]),
              ),
            ]),
          ]),
        ),
      ]),
      // VC 2: sd_fr_load16 side-condition
      seq([k_prep_ctx, @int.asm_arith_tac]),
      // VC 3: rev_enter postcondition
      seq([
        k_prep_ctx,
        @tactics.mp_tac(
          @proofutil.at_q(
            "sd_fast_code_space",
            [@quote.q("lens"), @quote.q("val(d)"), @quote.q("val(k)")],
            ctx~,
          ),
        ),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
        ),
        @tactics.mp_tac(
          @proofutil.at_q(
            "sd_symbol_bound",
            [@quote.q("lens"), @quote.q("val(d)"), @quote.q("val(k)"), @quote.q("0")],
            ctx~,
          ),
        ),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
        ),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("EXP(2,val(d)) <= EXP(2,9)"), ctx~),
          seq([rw([@arith.thm("LE_EXP")]), @int.asm_arith_tac]),
        ),
        @tactics.pop_assum(t => @tactics.mp_tac(t)),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @tactics.disch_tac,
        @tactics.undisch_tac(
          @quote.elab_term(@quote.q("sd_canonical(rows,0,lens,15)"), ctx~),
        ),
        @tactics.disch_then(t => {
          @tactics.strip_assume_tac(
            @simp.rewrite_rule(ths([@arith.thm("ADD_CLAUSES")]))(
              @simp.pure_once_rewrite_rule(ths([thm("sd_canonical")]))(t),
            ),
          )
        }),
        @tactics.first_x_assum(t => {
          guard @basics.is_forall(@kernel.concl(t)) else {
            return @tactics.no_tac
          }
          @tactics.mp_tac(@bool.spec(@proofutil.app("val", [d]), t))
        }),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            @int.asm_arith_tac,
            @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
          ]),
        ),
        @tactics.first_x_assum(t => {
          guard @basics.is_forall(@kernel.concl(t)) else {
            return @tactics.no_tac
          }
          @tactics.mp_tac(@bool.spec(@proofutil.app("val", [k]), t))
        }),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
        ),
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q(
              "8*(val(word_jshl(word_add(off,k),word(1)))+192) == 8*(192+2*(sd_rank_start(lens,val(d))+val(k)))",
            ),
            ctx~,
          ),
          @int.asm_arith_tac,
        ),
        @tactics.mp_tac(
          @proofutil.at_q(
            "sd_pack_ent",
            [@quote.q("symbol_at(lens,val(d),val(k),0)"), @quote.q("val(d)")],
            ctx~,
          ),
        ),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
        ),
        @tactics.rule_assum_tac(
          @simp.rewrite_rule(ths([@words.thm("WORD_VAL")])),
        ),
        @tactics.mp_tac(
          @proofutil.at_q("val_add_nowrap", [@quote.q("fc"), @quote.q("k")], ctx~),
        ),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
        ),
        @tactics.exists_tac(root1),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(@int.asm_arith_tac),
            @logic.solve(
              seq([
                arw([
                  @words.thm("WORD_VAL"),
                  @words.thm("VAL_WORD"),
                  @words.thm("DIMINDEX_32"),
                ]),
                @tactics.conv_tac(@calc_num.num_reduce_conv),
                @tactics.match_mp_tac(@arith.thm("MOD_LT")),
                @int.asm_arith_tac,
              ]),
            ),
          ]),
        ),
      ]),
    ],
  ).hide_vars(state_vars)

  let k_inc = src_fragment(
    "sd_fr_source_k_inc",
    rp,
    mk_view(
      std_locs,
      with_kb(@quote.q("kb_v && val(cnt)-val(k) == krank && val(k) < val(cnt)")),
      root1,
    ),
    k_ops[fill_idx + 1:].to_owned(),
    k_exit,
    k_ls_tm,
    rws=fr_rws,
    vcs=[
      seq([
        @tactics.assume_tac(
          @proofutil.at_q("sd_rank_bound", [@quote.q("lens"), @quote.q("val(d)")], ctx~),
        ),
        @tactics.mp_tac(
          @proofutil.at_q("val_add_nowrap", [@quote.q("k"), @quote.q("word(1)")], ctx~),
        ),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            seq([rw([@words.thm("VAL_WORD_1")]), @int.asm_arith_tac]),
            @tactics.disch_tac,
          ]),
        ),
        @tactics.rule_assum_tac(
          @simp.rewrite_rule(ths([@words.thm("VAL_WORD_1")])),
        ),
        @proofutil.exs_term([@proofutil.value_list([]), @proofutil.value_list([])]),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            rw([@lists.thm("APPEND")]),
            seq([
              @tactics.exists_tac(root1),
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.first(
                @list.List([
                  @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                  @logic.solve(
                    seq([rw([@words.thm("VAL_WORD_1")]), @int.asm_arith_tac]),
                  ),
                  @logic.solve(@tactics.refl_tac),
                ]),
              ),
            ]),
          ]),
        ),
      ]),
    ],
  ).hide_vars(state_vars)

  let k_rank_tac = seq([
    rw([thm("st")]),
    strip,
    arw([]),
    @proofutil.exs_term([
      @quote.elab_term(@quote.q("val(cnt) - val(k)"), ctx~),
    ]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([@proofutil.exs_term(state_vars), arw([]), @int.asm_arith_tac]),
      ]),
    ),
  ])
  let k_blk = k_prep
    .then_(rev_piece)
    .then_(fill_piece)
    .then_(k_inc)
    .ranked(
      "sd_fr_source_k_loop",
      krank,
      @proofutil.nat(288),
      k_enter,
      k_rank_tac,
      seq([
        rw([thm("st")]),
        strip,
        arw([]),
        @tactics.assume_tac(
          @proofutil.at_q("sd_rank_bound", [@quote.q("lens"), @quote.q("val(d)")], ctx~),
        ),
        @proofutil.exs_term([@proofutil.app("val", [cnt])]),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            @int.asm_arith_tac,
            seq([@proofutil.exs_term(state_vars), arw([]), @int.asm_arith_tac]),
          ]),
        ),
      ]),
    )
    .block()

  // 4. `$depth` loop
  let depth_ls_tm = src_labels_term(rp, depth_loop_ls)
  let d_prep_ctx = seq([
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("val(d) <= val(maxd)"), ctx~),
      seq([
        @tactics.first_x_assum(t => {
          guard @logic.show(@kernel.concl(t)).contains("word_ugt") else {
            return @tactics.no_tac
          }
          @tactics.mp_tac(t)
        }),
        rw([thm("wasm_bool_zero"), thm("val_ugt")]),
        @int.asm_arith_tac,
      ]),
    ),
    @tactics.mp_tac(@proofutil.at_q("sd_shl_2", [@quote.q("d")], ctx~)),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
    ),
    @tactics.mp_tac(
      @proofutil.at_q("val_add_nowrap", [@quote.q("p"), @quote.q("toff")], ctx~),
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
    ),
  ])
  let d_prep = src_fragment(
    "sd_fr_source_d_prep",
    rp,
    mk_view(
      std_locs,
      with_df(@quote.q("df_v && val(maxd)+1-val(d) == drank")),
      root1,
    ),
    depth_ops[:k_blk_idx].to_owned(),
    k_enter,
    depth_ls_tm,
    rules=fr_rules,
    rws=fr_rws,
    vcs=[
      // VC 1: BrIf(1) exit (d > maxd)
      seq([
        @proofutil.exs_term([@proofutil.value_list([]), @proofutil.value_list([])]),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            rw([@lists.thm("APPEND")]),
            seq([
              @tactics.exists_tac(root1),
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.first(
                @list.List([
                  @logic.solve(@tactics.refl_tac),
                  @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                  @logic.solve(@int.asm_arith_tac),
                ]),
              ),
            ]),
          ]),
        ),
      ]),
      seq([d_prep_ctx, @int.asm_arith_tac]),
      seq([d_prep_ctx, @int.asm_arith_tac]),
      seq([d_prep_ctx, @int.asm_arith_tac]),
      seq([
        d_prep_ctx,
        @tactics.mp_tac(@proofutil.at_q("sd_shl1_val", [@quote.q("d")], ctx~)),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
        ),
        @tactics.assume_tac(
          @proofutil.at_q("sd_rank_bound", [@quote.q("lens"), @quote.q("val(d)")], ctx~),
        ),
        @tactics.assume_tac(
          @proofutil.at_q(
            "sd_at_bound",
            [@quote.q("rows"), @quote.q("64+4*val(d)")],
            ctx~,
          ),
        ),
        @tactics.undisch_tac(
          @quote.elab_term(@quote.q("sd_canonical(rows,0,lens,15)"), ctx~),
        ),
        @tactics.disch_then(t => {
          @tactics.strip_assume_tac(
            @simp.rewrite_rule(ths([@arith.thm("ADD_CLAUSES")]))(
              @simp.pure_once_rewrite_rule(ths([thm("sd_canonical")]))(t),
            ),
          )
        }),
        @tactics.first_x_assum(t => {
          guard @basics.is_forall(@kernel.concl(t)) else {
            return @tactics.no_tac
          }
          @tactics.mp_tac(@bool.spec(@proofutil.app("val", [d]), t))
        }),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            @int.asm_arith_tac,
            @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
          ]),
        ),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("EXP(2,val(d)) <= EXP(2,9)"), ctx~),
          seq([rw([@arith.thm("LE_EXP")]), @int.asm_arith_tac]),
        ),
        @tactics.pop_assum(t => @tactics.mp_tac(t)),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @tactics.disch_tac,
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q(
              "val(word_jshl(d,word(2)))+0 == 4*val(d) && val(word_jshl(d,word(2)))+64 == 64+4*val(d) && val(word_jshl(d,word(2)))+128 == 128+4*val(d)",
            ),
            ctx~,
          ),
          @int.asm_arith_tac,
        ),
        @logic.split_conjs(),
        @tactics.exists_tac(root1),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(@int.asm_arith_tac),
            @logic.solve(
              seq([
                arw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
                @tactics.conv_tac(@calc_num.num_reduce_conv),
                @tactics.match_mp_tac(@arith.thm("MOD_LT")),
                @int.asm_arith_tac,
              ]),
            ),
          ]),
        ),
      ]),
    ],
  ).hide_vars(state_vars)

  let d_inc = src_fragment(
    "sd_fr_source_d_inc",
    rp,
    mk_view(std_locs, with_kb(@quote.q("kb_v && val(k) == val(cnt)")), root1),
    depth_ops[k_blk_idx + 1:].to_owned(),
    depth_exit,
    depth_ls_tm,
    rws=fr_rws,
    vcs=[
      seq([
        @tactics.mp_tac(
          @proofutil.at_q("val_add_nowrap", [@quote.q("d"), @quote.q("word(1)")], ctx~),
        ),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            seq([rw([@words.thm("VAL_WORD_1")]), @int.asm_arith_tac]),
            @tactics.disch_tac,
          ]),
        ),
        @tactics.rule_assum_tac(
          @simp.rewrite_rule(ths([@words.thm("VAL_WORD_1")])),
        ),
        @proofutil.exs_term([@proofutil.value_list([]), @proofutil.value_list([])]),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            rw([@lists.thm("APPEND")]),
            seq([
              @tactics.exists_tac(root1),
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.first(
                @list.List([
                  @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                  @logic.solve(
                    seq([rw([@words.thm("VAL_WORD_1")]), @int.asm_arith_tac]),
                  ),
                  @logic.solve(@tactics.refl_tac),
                ]),
              ),
            ]),
          ]),
        ),
      ]),
    ],
  ).hide_vars(state_vars)

  let d_rank_tac = seq([
    rw([thm("st")]),
    strip,
    arw([]),
    @proofutil.exs_term([
      @quote.elab_term(@quote.q("val(maxd)+1-val(d)"), ctx~),
    ]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([@proofutil.exs_term(state_vars), arw([]), @int.asm_arith_tac]),
      ]),
    ),
  ])
  let depth_blk = d_prep
    .then_(k_blk)
    .then_(d_inc)
    .ranked(
      "sd_fr_source_depth_loop",
      drank,
      @proofutil.nat(10),
      init_post,
      d_rank_tac,
      seq([
        rw([thm("st")]),
        strip,
        arw([]),
        @proofutil.exs_term([@proofutil.app("val", [maxd])]),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            @int.asm_arith_tac,
            seq([@proofutil.exs_term(state_vars), arw([]), @int.asm_arith_tac]),
          ]),
        ),
      ]),
    )
    .block()

  let full = pre_fill
    .then_(depth_blk)
    .with_post(
      post,
      seq([
        rw([thm("st")]),
        strip,
        arw([]),
        @tactics.exists_tac(root1),
        arw([]),
      ]),
    )

  close_source_total(
    "sd_fast_root_source",
    fast_root_func,
    z16,
    pre,
    post,
    [p, roff, toff, rbits, root, rows, lens, fp],
    args,
    full,
    code_doc="Inline fast_root from zlib.wasm/raw/stream_decode/fast.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="Inline WAT fast_root populates an rbits-wide (1 <= rbits <= 9) LSB-first Huffman root lookup table at state + root_off from a canonical table at state + tab_off so that every nonzero u16 entry (sym << 4) | depth satisfies sd_root_valid.",
  )
}
