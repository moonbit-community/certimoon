// Total-correctness proofs for the `#hol.wat` source inline-WAT Huffman
// kernels `build` and `symbol` in `zlib.wasm/raw/stream_decode/huffman.wasm.mbt`.
// Pure typed `@wasm.WasmFunc` and `@quote` elaboration; reuses `sd_tally*`, `sd_range*`,
// `sd_scatter*`, `sd_accept*`, `sd_canonical`, `sd_search*`, and `sd_lookup`.

///|
fn prove_build_source() -> Unit raise {
  let s = src_state_vars()
  let p = src_word_var("p")
  let wid = src_word_var("wid")
  let n = src_word_var("n")
  let tab = src_word_var("tab")
  let lim = src_word_var("lim")
  let allow = src_word_var("allow")
  let old = src_bytes_var("old")
  let raw = src_bytes_var("raw")
  let lens = src_nums_var("lens")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let rank = src_num_var("rank")

  let rows = src_bytes_var("rows")
  let i = src_word_var("i")
  let d = src_word_var("d")
  let b = src_word_var("b")
  let slot_ = src_word_var("slot_")
  let z6 = src_zeros_term(6)
  let ctx = s.args() +
    [
      p, wid, n, tab, lim, allow, old, raw, lens, fp, args, rank, rows, i, d,
      b, slot_,
    ]

  let bguard = @quote.elab_term(
    @quote.q(
      (
        #|0 < val(n) && val(n) == LENGTH(lens) && LENGTH(lens) <= 288 &&
        #|LENGTH(raw) == LENGTH(lens) && sd_widths(raw,0,lens) &&
        #|ALL((v : Num) => v <= val(lim),lens) &&
        #|1 <= val(lim) && val(lim) <= 15 && val(allow) <= 1 &&
        #|val(word_add(p,wid))+LENGTH(raw) <= 4294967296 &&
        #|val(word_add(p,tab))+LENGTH(old) <= 4294967296 &&
        #|192+2*LENGTH(lens) <= LENGTH(old)
      ),
    ),
    ctx~,
  )

  let z6_v = src_value_var("z6_v")
  let bg_v = @kernel.mk_var("bg_v", @kernel.bool_ty)
  let pre0 = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,z6_v) &&
          #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(wid)),V_num(ConstInt32(n)),
          #|         V_num(ConstInt32(tab)),V_num(ConstInt32(lim)),V_num(ConstInt32(allow))] &&
          #|bg_v &&
          #|star(pts(val(word_add(p,tab)),old),star(pts(val(word_add(p,wid)),raw),fp(gs,ms)),h)
        ),
      ),
      ctx=ctx + [z6_v, bg_v],
    ),
  )
  let pre = @kernel.vsubst(
    @list.List([(z6, z6_v), (bguard, bg_v)]),
    pre0,
  )
  let post = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == [V_num(ConstInt32(wasm_bool(sd_accept(lens,val(lim),allow))))] &&
          #|(∃ built : List[Word[8]],
          #|  LENGTH(built) == LENGTH(old) &&
          #|  (sd_accept(lens,val(lim),allow) → sd_canonical(built,0,lens,val(lim))) &&
          #|  star(pts(val(word_add(p,tab)),built),star(pts(val(word_add(p,wid)),raw),fp(gs,ms)),h))
        ),
      ),
      ctx~,
    ),
  )

  let rp = post
  // In source `huffman.wasm.mbt`, locals 6..11 are `[i, d, b, occupied, total, slot_]`!
  let mk_bstate = (
    ex_words : Array[@kernel.Term],
    loc_6_11 : Array[@kernel.Term],
    fact : @kernel.Term,
  ) => {
    let all_locs = @proofutil.values_term(
      [
        p,
        @quote.elab_term(@quote.q("word_add(p,wid)"), ctx~),
        n,
        @quote.elab_term(@quote.q("word_add(p,tab)"), ctx~),
        lim,
        allow,
      ] +
      loc_6_11,
    )
    let lc_v = src_value_var("lc_v")
    let fc_v = @kernel.mk_var("fc_v", @kernel.bool_ty)
    let body0 = @quote.elab_term(
      @quote.q(
        (
          #|lc == lc_v && bg_v && LENGTH(rows) == LENGTH(old) && fc_v &&
          #|star(pts(val(word_add(p,tab)),rows),star(pts(val(word_add(p,wid)),raw),fp(gs,ms)),h)
        ),
      ),
      ctx=ctx + [lc_v, bg_v, fc_v],
    )
    let body = @kernel.vsubst(
      @list.List([(all_locs, lc_v), (bguard, bg_v), (fact, fc_v)]),
      body0,
    )
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        @bool.list_mk_exists(@list.List([rows] + ex_words), body),
      ]),
    )
  }

  let w0 = @proofutil.word32(@proofutil.nat(0))
  let mk_tally_inv = (check : @kernel.Term, read : Bool, exit_ : Bool) => {
    let idx = if exit_ { n } else { i }
    let d_tm = if read {
      @quote.elab_term(@quote.q("(word_zx(EL(val(i),raw)) : Word[32])"), ctx~)
    } else {
      d
    }
    let vars = (if exit_ { [] } else { [i] }) +
      (if read { [] } else { [d] }) +
      [b]
    let ck_v = @kernel.mk_var("ck_v", @kernel.bool_ty)
    let idx_v = src_word_var("idx_v")
    let fact0 = if exit_ {
      @quote.elab_term(
        @quote.q("ck_v && sd_tally(rows,lens,val(lim),val(idx_v))"),
        ctx=ctx + [ck_v, idx_v],
      )
    } else {
      @quote.elab_term(
        @quote.q(
          "val(i) < val(n) && ck_v && sd_tally(rows,lens,val(lim),val(idx_v))",
        ),
        ctx=ctx + [ck_v, idx_v],
      )
    }
    let fact = @kernel.vsubst(
      @list.List([(check, ck_v), (idx, idx_v)]),
      fact0,
    )
    mk_bstate(vars, [idx, d_tm, b, w0, w0, w0], fact)
  }

  let true_tm = @quote.elab_term(@quote.q("true"))
  let tally_start = mk_tally_inv(
    @quote.elab_term(@quote.q("val(n) - val(i) < val(n) + 1"), ctx~),
    false,
    false,
  )
  let tally_here = mk_tally_inv(
    @quote.elab_term(@quote.q("val(n) - val(i) == rank"), ctx~),
    false,
    false,
  )
  let tally_read = mk_tally_inv(
    @quote.elab_term(@quote.q("val(n) - val(i) == rank"), ctx~),
    true,
    false,
  )
  let tally_back = mk_tally_inv(
    @quote.elab_term(@quote.q("val(n) - val(i) < rank"), ctx~),
    false,
    false,
  )
  let tally_leave = mk_tally_inv(true_tm, false, true)

  let top_ops = @basics.dest_list(build_func.code_term()).to_array()
  let rp_ls = src_labels_term(rp, [rp])

  // Phase 1: zero counts + tally loop (`top_ops[:12]` + `top_ops[12]`)
  let zero_frag = src_fragment(
    "sd_build_source_zero",
    rp,
    pre,
    top_ops[:12].to_owned(),
    tally_start,
    rp_ls,
    rules=["sd_zero_counts"] + @logic.step_rules,
    rws=[@lists.thm("APPEND")],
    vcs=[
      @int.asm_arith_tac,
      seq([
        @tactics.exists_tac(
          @quote.elab_term(
            @quote.q("APPEND(REPLICATE(64,(word(0) : Word[8])),drop(64,old))"),
            ctx~,
          ),
        ),
        @tactics.mp_tac(
          @proofutil.at_q(
            "sd_tally_initial",
            [@quote.q("old"), @quote.q("lens"), @quote.q("val(lim)")],
            ctx~,
          ),
        ),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
        ),
        arw([@words.thm("VAL_WORD_0")]),
        @int.asm_arith_tac,
      ]),
    ],
  )

  let tally_ops = @basics.dest_list(@kernel.rand(top_ops[12])).to_array()
  let tally_ls = src_labels_term(rp, [tally_back, rp])
  let read_width = (j_tm : @kernel.Term) => {
    let j_v = src_word_var("j_v")
    let bw = @kernel.vsubst(
      @list.List([(j_tm, j_v)]),
      @quote.elab_term(
        @quote.q(
          "val((word_zx(EL(val(j_v),raw)) : Word[32])) == EL(val(j_v),lens) && val((word_zx(EL(val(j_v),raw)) : Word[32])) <= val(lim) && !word_ugt((word_zx(EL(val(j_v),raw)) : Word[32]),lim)",
        ),
        ctx=ctx + [j_v],
      ),
    )
    @proofutil.have_tm(
      bw,
      seq([
        @tactics.match_mp_tac(thm("sd_build_width")),
        arw([]),
        @int.asm_arith_tac,
      ]),
    )
  }
  let tally_part1 = src_fragment(
    "sd_build_source_tally_check",
    rp,
    tally_here,
    tally_ops[:9].to_owned(),
    tally_read,
    tally_ls,
    rules=["sd_symbol_load"] + @logic.step_rules,
    vcs=[
      @int.asm_arith_tac,
      seq([read_width(i), @tactics.pop_assum(t => @tactics.mp_tac(t)), arw([])]),
      seq([@proofutil.exs_term([rows]), arw([])]),
    ],
  )
  let next_tally_rows = @quote.elab_term(
    @quote.q(
      "sd_write(rows,val(word_jshl((word_zx(EL(val(i),raw)) : Word[32]),word(2)))+0,word_add(word(sd_at(rows,val(word_jshl((word_zx(EL(val(i),raw)) : Word[32]),word(2)))+0)),word(1)))",
    ),
    ctx~,
  )
  let room_tac = seq([
    read_width(i),
    @tactics.mp_tac(
      @proofutil.at_q(
        "sd_row_stride_2",
        [@quote.q("(word_zx(EL(val(i),raw)) : Word[32])")],
        ctx~,
      ),
    ),
    @int.asm_arith_tac,
  ])
  let bump_tac = seq([
    @proofutil.exs_term([next_tally_rows]),
    read_width(i),
    @tactics.mp_tac(
      @proofutil.at_q(
        "sd_tally_store",
        [
          @quote.q("rows"),
          @quote.q("lens"),
          @quote.q("val(lim)"),
          @quote.q("val(i)"),
          @quote.q("(word_zx(EL(val(i),raw)) : Word[32])"),
        ],
        ctx~,
      ),
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([seq([arw([]), @int.asm_arith_tac]), @tactics.disch_tac]),
    ),
    @tactics.mp_tac(
      @proofutil.at_q("val_add_one", [@quote.q("i"), @quote.q("n")], ctx~),
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([arw([]), @tactics.disch_tac]),
    ),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("val_ult")]))),
  ])
  let tally_part2 = src_fragment(
    "sd_build_source_tally_bump",
    rp,
    tally_read,
    tally_ops[9:].to_owned(),
    tally_leave,
    tally_ls,
    rules=["sd_table_load32", "sd_table_store32"] + @logic.step_rules,
    vcs=[
      room_tac,
      room_tac,
      seq([bump_tac, arw([]), @int.asm_arith_tac]),
      seq([
        bump_tac,
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q(
              "val(i)+1 == LENGTH(lens) && word_add(i,word(1)) == n",
            ),
            ctx~,
          ),
          seq([rw([@equal.gsym(@words.thm("VAL_EQ"))]), @int.asm_arith_tac]),
        ),
        @logic.split_conjs(),
        @tactics.first_x_assum(th => {
          if @logic.head_name(@kernel.concl(th)) == "sd_tally" &&
            @logic.show(@kernel.concl(th)).contains("sd_write") {
            @tactics.mp_tac(th)
          } else {
            @tactics.no_tac
          }
        }),
        arw([]),
      ]),
    ],
  )
  let tally_rank = seq([
    strip,
    arw([]),
    @proofutil.exs_term([
      @quote.elab_term(@quote.q("val(n) - val(i)"), ctx~),
    ]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([
          @proofutil.exs_term([rows, i, d, b]),
          arw([]),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  ])
  let count_piece = zero_frag.then_(
    tally_part1
      .then_(tally_part2)
      .ranked(
        "sd_build_source_count_loop",
        rank,
        @proofutil.app("val", [n]),
        tally_start,
        tally_rank,
        tally_rank,
      ),
  )

  // Phase 2: cumulative ranges (`top_ops[13:15]` + `top_ops[15]`)
  let mk_range_inv = (check : @kernel.Term, exit_ : Bool) => {
    let d_tm = if exit_ { lim } else { d }
    let vars = if exit_ { [b] } else { [d, b] }
    let d_v = src_word_var("d_v")
    let occ_tm = @kernel.vsubst(
      @list.List([(d_tm, d_v)]),
      @quote.elab_term(@quote.q("(word(code_space(lens,val(d_v))) : Word[32])"), ctx=ctx + [d_v]),
    )
    let tot_tm = @kernel.vsubst(
      @list.List([(d_tm, d_v)]),
      @quote.elab_term(@quote.q("(word(sd_rank_start(lens,val(d_v)+1)) : Word[32])"), ctx=ctx + [d_v]),
    )
    let ck_v = @kernel.mk_var("ck_v", @kernel.bool_ty)
    let fact0 = if exit_ {
      @quote.elab_term(
        @quote.q("ck_v && sd_ranges(rows,lens,val(lim),val(d_v))"),
        ctx=ctx + [ck_v, d_v],
      )
    } else {
      @quote.elab_term(
        @quote.q("val(d) < val(lim) && ck_v && sd_ranges(rows,lens,val(lim),val(d_v))"),
        ctx=ctx + [ck_v, d_v],
      )
    }
    let fact = @kernel.vsubst(
      @list.List([(check, ck_v), (d_tm, d_v)]),
      fact0,
    )
    mk_bstate(vars, [n, d_tm, b, occ_tm, tot_tm, w0], fact)
  }

  let range_start = mk_range_inv(
    @quote.elab_term(@quote.q("val(lim) - val(d) < val(lim) + 1"), ctx~),
    false,
  )
  let range_here = mk_range_inv(
    @quote.elab_term(@quote.q("val(lim) - val(d) == rank"), ctx~),
    false,
  )
  let range_back = mk_range_inv(
    @quote.elab_term(@quote.q("val(lim) - val(d) < rank"), ctx~),
    false,
  )
  let range_leave = mk_range_inv(true_tm, true)

  let range_pre = src_fragment(
    "sd_build_source_range_start",
    rp,
    tally_leave,
    top_ops[13:15].to_owned(),
    range_start,
    rp_ls,
    vcs=[
      seq([
        @proofutil.exs_term([rows]),
        @tactics.mp_tac(
          @proofutil.at_q(
            "sd_range_initial",
            [@quote.q("rows"), @quote.q("lens"), @quote.q("val(lim)")],
            ctx~,
          ),
        ),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            seq([
              @tactics.first_x_assum(th => {
                if @logic.head_name(@kernel.concl(th)) == "sd_tally" {
                  @tactics.mp_tac(th)
                } else {
                  @tactics.no_tac
                }
              }),
              arw([]),
            ]),
            @tactics.disch_tac,
          ]),
        ),
        arw([@words.thm("VAL_WORD_0"), thm("sd_rank_zero")]),
        @int.asm_arith_tac,
      ]),
    ],
  )

  let range_ops = @basics.dest_list(@kernel.rand(top_ops[15])).to_array()
  let range_step_facts = seq([
    @tactics.mp_tac(
      @proofutil.at_q("val_add_one", [@quote.q("d"), @quote.q("lim")], ctx~),
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([arw([]), @tactics.disch_tac]),
    ),
    @tactics.mp_tac(
      @proofutil.at_q("sd_row_stride_2", [@quote.q("word_add(d,word(1))")], ctx~),
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
    ),
  ])
  let range_room = seq([
    range_step_facts,
    @tactics.mp_tac(
      @proofutil.at_q(
        "sd_write_view",
        [
          @quote.q("rows"),
          @quote.q("val(word_jshl(word_add(d,word(1)),word(2)))+64"),
          @quote.q("word_jshl(word(code_space(lens,val(d))),word(1))"),
        ],
        ctx~,
      ),
    ),
    @int.asm_arith_tac,
  ])
  let both_rows_tm = @quote.elab_term(
    @quote.q(
      (
        #|sd_write(
        #|  sd_write(rows,val(word_jshl(word_add(d,word(1)),word(2)))+64,
        #|    word_jshl(word(code_space(lens,val(d))),word(1))),
        #|  val(word_jshl(word_add(d,word(1)),word(2)))+128,
        #|  word_add(
        #|    word(sd_rank_start(lens,val(d)+1)),
        #|    word(sd_at(
        #|      sd_write(rows,val(word_jshl(word_add(d,word(1)),word(2)))+64,
        #|        word_jshl(word(code_space(lens,val(d))),word(1))),
        #|      val(word_jshl(word_add(d,word(1)),word(2)))+0))))
      ),
    ),
    ctx~,
  )
  let lim_eq_d1 = @quote.elab_term(@quote.q("val(lim) == val(d) + 1"), ctx~)
  let run_range_vc = (done_ : Bool) => {
    seq([
      @proofutil.exs_term([both_rows_tm]),
      range_step_facts,
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("val_ult")]))),
      if done_ {
        seq([
          @tactics.conj_tac,
          @tactics.try_tac(
            @logic.solve(
              seq([rw([@equal.gsym(@words.thm("VAL_EQ"))]), @int.asm_arith_tac]),
            ),
          ),
          @proofutil.have_tm(lim_eq_d1, @int.asm_arith_tac),
        ])
      } else {
        @tactics.all_tac
      },
      @tactics.first_x_assum(t => {
        if @logic.head_name(@kernel.concl(t)) == "star" {
          @tactics.mp_tac(t)
        } else {
          @tactics.no_tac
        }
      }),
      arw([]),
      @tactics.disch_tac,
      arw([]),
      @tactics.mp_tac(
        @proofutil.at_q(
          "sd_range_store",
          [@quote.q("rows"), @quote.q("lens"), @quote.q("val(lim)"), @quote.q("val(d)")],
          ctx~,
        ),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first(
              @list.List([
                @tactics.first_assum(t => @tactics.accept_tac(t)),
                @int.asm_arith_tac,
              ]),
            ),
          ]),
          @tactics.disch_tac,
        ]),
      ),
      if done_ {
        @tactics.first_assum(t => {
          guard @basics.aconv(@kernel.concl(t), lim_eq_d1) else {
            return @tactics.no_tac
          }
          @tactics.rule_assum_tac(@simp.rewrite_rule(ths([t])))
        })
      } else {
        @tactics.all_tac
      },
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          @tactics.first_assum(t => @tactics.accept_tac(t)),
          @int.asm_arith_tac,
        ]),
      ),
    ])
  }
  let range_run = src_fragment(
    "sd_build_source_ranges",
    rp,
    range_here,
    range_ops,
    range_leave,
    src_labels_term(rp, [range_back, rp]),
    rules=["sd_table_load32", "sd_table_store32"] + @logic.step_rules,
    vcs=[
      seq([range_step_facts, @int.asm_arith_tac]),
      range_room,
      range_room,
      range_room,
      run_range_vc(false),
      run_range_vc(true),
    ],
  )
  let range_rank = seq([
    strip,
    arw([]),
    @proofutil.exs_term([
      @quote.elab_term(@quote.q("val(lim) - val(d)"), ctx~),
    ]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([
          @proofutil.exs_term([rows, d, b]),
          arw([]),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  ])
  let range_piece = range_pre.then_(
    range_run.ranked(
      "sd_build_source_range_loop",
      rank,
      @proofutil.app("val", [lim]),
      range_start,
      range_rank,
      range_rank,
    ),
  )

  // Phase 3: row-zero search bound (`top_ops[16:24]`)
  let occ_lim_tm = @quote.elab_term(
    @quote.q("(word(code_space(lens,val(lim))) : Word[32])"),
    ctx~,
  )
  let tot_lim_tm = @quote.elab_term(
    @quote.q("(word(sd_rank_start(lens,val(lim)+1)) : Word[32])"),
    ctx~,
  )
  let mk_marked = (extra : @kernel.Term) => {
    let ex_v = @kernel.mk_var("ex_v", @kernel.bool_ty)
    let fact0 = @quote.elab_term(
      @quote.q("sd_scatter(rows,lens,val(lim),LENGTH(lens)) && ex_v"),
      ctx=ctx + [ex_v],
    )
    let fact = @kernel.vsubst(@list.List([(extra, ex_v)]), fact0)
    mk_bstate([b], [n, lim, b, occ_lim_tm, tot_lim_tm, w0], fact)
  }
  let marked_true = mk_marked(true_tm)
  let mark_frag = src_fragment(
    "sd_build_source_mark",
    rp,
    range_leave,
    top_ops[16:24].to_owned(),
    marked_true,
    rp_ls,
    rules=["sd_table_mark", "sd_select"] + @logic.step_rules,
    vcs=[
      @int.asm_arith_tac,
      seq([
        @proofutil.exs_term([
          @quote.elab_term(
            @quote.q("sd_write(rows,0,word(sd_search_limit(lens,val(lim))))"),
            ctx~,
          ),
        ]),
        @tactics.mp_tac(
          @proofutil.at_q("sd_build_limit", [@quote.q("lens"), @quote.q("lim")], ctx~),
        ),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([arw([]), @tactics.disch_tac]),
        ),
        @tactics.mp_tac(
          @proofutil.at_q(
            "sd_scatter_begin",
            [@quote.q("rows"), @quote.q("lens"), @quote.q("val(lim)")],
            ctx~,
          ),
        ),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([seq([arw([]), @int.asm_arith_tac]), @tactics.disch_tac]),
        ),
        @tactics.first_x_assum(t => {
          if @logic.head_name(@kernel.concl(t)) == "star" {
            @tactics.mp_tac(t)
          } else {
            @tactics.no_tac
          }
        }),
        arw([]),
      ]),
    ],
  )

  // Phase 4: Kraft / empty / singleton acceptance (`top_ops[24:29]`)
  let mk_sort_inv = (check : @kernel.Term, done_ : Bool) => {
    let i_tm = if done_ { w0 } else { i }
    let vars = (if done_ { [] } else { [i] }) + [d, b, slot_]
    let ck_v = @kernel.mk_var("ck_v", @kernel.bool_ty)
    let i_v = src_word_var("i_v")
    let fact0 = if done_ {
      @quote.elab_term(
        @quote.q(
          "ck_v && sd_accept(lens,val(lim),allow) && sd_scatter(rows,lens,val(lim),val(i_v))",
        ),
        ctx=ctx + [ck_v, i_v],
      )
    } else {
      @quote.elab_term(
        @quote.q(
          "ck_v && (0 < val(i) && val(i) <= val(n)) && sd_accept(lens,val(lim),allow) && sd_scatter(rows,lens,val(lim),val(i_v))",
        ),
        ctx=ctx + [ck_v, i_v],
      )
    }
    let fact = @kernel.vsubst(
      @list.List([(check, ck_v), (i_tm, i_v)]),
      fact0,
    )
    mk_bstate(vars, [i_tm, d, b, occ_lim_tm, tot_lim_tm, slot_], fact)
  }

  let sort_start = mk_sort_inv(
    @quote.elab_term(@quote.q("val(i) < val(n) + 1"), ctx~),
    false,
  )
  let marked_not_full = mk_marked(
    @quote.elab_term(
      @quote.q("!((word(code_space(lens,val(lim))) : Word[32]) == word_jshl(word(1),lim))"),
      ctx~,
    ),
  )
  let marked_partial = mk_marked(
    @quote.elab_term(
      @quote.q(
        (
          #|!((word(code_space(lens,val(lim))) : Word[32]) == word_jshl(word(1),lim)) &&
          #|word_and(allow,wasm_bool((word(sd_rank_start(lens,val(lim)+1)) : Word[32]) == word(0))) == word(0)
        ),
      ),
      ctx~,
    ),
  )

  let decide_then_ops = @basics.dest_list(parts(top_ops[29])[1]).to_array()
  let decide_in_ls = src_labels_term(rp, [sort_start, rp])
  let bool_pq = [
    @kernel.mk_var("p_b", @kernel.bool_ty),
    @kernel.mk_var("q_b", @kernel.bool_ty),
  ]
  let flip_neg_eq = @bool.gen_all(
    @class.taut(
      @quote.elab_term(
        @quote.q("(p_b == !q_b) == (q_b == !p_b)"),
        ctx=bool_pq,
      ),
    ),
  )
  let full_fact = seq([
    @tactics.mp_tac(
      @proofutil.at_q("sd_build_full", [@quote.q("lens"), @quote.q("lim")], ctx~),
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([
        arw([]),
        @tactics.disch_then(t => @tactics.assume_tac(@equal.sym(t))),
      ]),
    ),
  ])
  let empty_fact = seq([
    @tactics.mp_tac(
      @proofutil.at_q(
        "sd_build_empty",
        [@quote.q("lens"), @quote.q("lim"), @quote.q("allow")],
        ctx~,
      ),
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([
        arw([]),
        @tactics.disch_then(t => {
          @tactics.assume_tac(
            @simp.pure_once_rewrite_rule(ths([flip_neg_eq]))(t),
          )
        }),
      ]),
    ),
  ])
  let accept_fact = seq([
    @tactics.mp_tac(
      @proofutil.at_q(
        "sd_accept_decision",
        [@quote.q("lens"), @quote.q("val(lim)"), @quote.q("allow")],
        ctx~,
      ),
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([seq([arw([]), @int.asm_arith_tac]), @tactics.disch_tac]),
    ),
  ])
  let want_tm = @quote.elab_term(
    @quote.q("sd_accept(lens,val(lim),allow)"),
    ctx~,
  )
  let not_want_tm = @quote.elab_term(
    @quote.q("!sd_accept(lens,val(lim),allow)"),
    ctx~,
  )
  let decide_have = (some_ : Bool) => {
    seq([
      @proofutil.have_tm(
        if some_ { want_tm } else { not_want_tm },
        arw([]),
      ),
      @tactics.first_x_assum(t => {
        if @basics.is_eq(@kernel.concl(t)) &&
          @logic.head_name(@equal.lhs(@kernel.concl(t))) == "sd_accept" {
          @tactics.all_tac
        } else {
          @tactics.no_tac
        }
      }),
    ])
  }
  let ret_rows = (r_tm : @kernel.Term) => {
    seq([
      @tactics.exists_tac(@proofutil.value_list([])),
      arw([@lists.thm("APPEND"), @wasm.thm("wasm_bool")]),
      @proofutil.exs_term([r_tm]),
      arw([]),
    ])
  }
  let ok_rows = (r_tm : @kernel.Term) => {
    seq([
      @proofutil.exs_term([r_tm]),
      arw([
        @arith.thm("LE_REFL"),
        @logic.arith_q(@quote.q("∀ m : Num, m < m + 1")),
      ]),
    ])
  }
  let decide_part1 = src_fragment(
    "sd_build_source_decide_empty",
    rp,
    marked_not_full,
    decide_then_ops[:5].to_owned(),
    marked_partial,
    decide_in_ls,
    vcs=[
      seq([
        empty_fact,
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q("allow == word(1) && sd_rank_start(lens,val(lim)+1) == 0"),
            ctx~,
          ),
          arw([]),
        ),
        @logic.split_conjs(),
        accept_fact,
        decide_have(true),
        @tactics.mp_tac(
          @proofutil.at_q(
            "sd_rank_start_full",
            [@quote.q("lens"), @quote.q("val(lim)")],
            ctx~,
          ),
        ),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            seq([arw([]), @int.asm_arith_tac]),
            @tactics.disch_then(t => @tactics.assume_tac(@equal.sym(t))),
          ]),
        ),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("ALL((x : Num) => x == 0,lens)"), ctx~),
          arw([]),
        ),
        ret_rows(rows),
        @tactics.match_mp_tac(thm("sd_scatter_empty")),
        arw([]),
      ]),
      seq([@proofutil.exs_term([rows]), arw([])]),
    ],
  )

  // Rotate `word_or(c, word_or(a, b))` in source `or(lim == 7, or(tot != 1, c1 != 1))`
  // into `word_or(word_or(a, b), c)` matching `sd_one_code`.
  let or3_rot = @bool.gen_all(
    @words.bitblast_rule(
      @quote.elab_term(
        @quote.q("word_or(z,word_or(x,y)) == word_or(word_or(x,y),z)"),
        ctx=[src_word_var("x"), src_word_var("y"), src_word_var("z")],
      ),
    ),
  )
  let single_fact = seq([
    @tactics.rule_assum_tac(@simp.pure_once_rewrite_rule(ths([or3_rot]))),
    @tactics.mp_tac(
      @proofutil.at_q(
        "sd_one_code",
        [@quote.q("rows"), @quote.q("lens"), @quote.q("lim")],
        ctx~,
      ),
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([
        arw([]),
        @tactics.disch_then(t => @tactics.assume_tac(@equal.sym(t))),
      ]),
    ),
  ])
  let decide_part2 = src_fragment(
    "sd_build_source_decide_single",
    rp,
    marked_partial,
    decide_then_ops[5:].to_owned(),
    sort_start,
    decide_in_ls,
    rules=["sd_table_count_one"] + @logic.step_rules,
    vcs=[
      @int.asm_arith_tac,
      seq([
        full_fact,
        empty_fact,
        single_fact,
        accept_fact,
        decide_have(false),
        ret_rows(rows),
      ]),
      seq([single_fact, accept_fact, decide_have(true), ok_rows(rows)]),
    ],
  )
  let decide_guarded = decide_part1.then_(decide_part2).guarded()
  let decide_cmp = src_fragment(
    "sd_build_source_decide_cmp",
    rp,
    marked_true,
    top_ops[24:29].to_owned(),
    src_guarded_pre(marked_not_full, sort_start),
    rp_ls,
    vcs=[
      seq([
        @class.cond_cases_tac,
        @tactics.first(
          @list.List([
            @logic.solve(
              seq([
                @tactics.rule_assum_tac(
                  @simp.rewrite_rule(ths([thm("wasm_bool_zero")])),
                ),
                @proofutil.exs_term([rows]),
                arw([]),
              ]),
            ),
            @logic.solve(
              seq([
                @tactics.rule_assum_tac(
                  @simp.rewrite_rule(ths([thm("wasm_bool_zero")])),
                ),
                full_fact,
                accept_fact,
                decide_have(true),
                ok_rows(rows),
              ]),
            ),
          ]),
        ),
      ]),
    ],
  )
  let decide_piece = decide_cmp.then_(decide_guarded)

  // Phase 5: backward scatter loop (`top_ops[29]` + `top_ops[30:]`)
  let sort_here = mk_sort_inv(
    @quote.elab_term(@quote.q("val(i) == rank"), ctx~),
    false,
  )
  let sort_back = mk_sort_inv(
    @quote.elab_term(@quote.q("val(i) < rank"), ctx~),
    false,
  )
  let sort_leave = mk_sort_inv(true_tm, true)
  let sort_after = mk_bstate(
    [i, d, b, slot_],
    [i, d, b, occ_lim_tm, tot_lim_tm, slot_],
    @quote.elab_term(
      @quote.q(
        "val(i)+1 == rank && val(i) < val(n) && sd_accept(lens,val(lim),allow) && sd_scatter(rows,lens,val(lim),val(i))",
      ),
      ctx~,
    ),
  )

  let sort_ops = @basics.dest_list(@kernel.rand(top_ops[30])).to_array()
  let sort_ls = src_labels_term(rp, [sort_back, rp])
  let sub_i_fact = seq([
    @tactics.mp_tac(
      @proofutil.at_q("sd_emit_decrement", [@quote.q("i")], ctx~),
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([arw([]), @tactics.disch_tac]),
    ),
  ])
  let sort_read_facts = seq([
    sub_i_fact,
    read_width(@quote.elab_term(@quote.q("word_sub(i,word(1))"), ctx~)),
    @tactics.mp_tac(
      @proofutil.at_q(
        "sd_row_stride_2",
        [@quote.q("(word_zx(EL(val(word_sub(i,word(1))),raw)) : Word[32])")],
        ctx~,
      ),
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
    ),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("val(word_sub(i,word(1))) + 1 == val(i)"), ctx~),
      @int.asm_arith_tac,
    ),
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q("sd_scatter(rows,lens,val(lim),val(word_sub(i,word(1)))+1)"),
        ctx~,
      ),
      seq([
        @tactics.pop_assum(t => rw([t])),
        @tactics.first_assum(t => @tactics.accept_tac(t)),
      ]),
    ),
  ])
  let sort_insert_facts = seq([
    sort_read_facts,
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q("1 <= val((word_zx(EL(val(word_sub(i,word(1))),raw)) : Word[32]))"),
        ctx~,
      ),
      seq([
        @tactics.undisch_tac(
          @quote.elab_term(
            @quote.q("!((word_zx(EL(val(word_sub(i,word(1))),raw)) : Word[32]) == word(0))"),
            ctx~,
          ),
        ),
        rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]),
        @int.arith_tac,
      ]),
    ),
    @tactics.mp_tac(
      @proofutil.at_q(
        "sd_scatter_store",
        [
          @quote.q("rows"),
          @quote.q("lens"),
          @quote.q("val(lim)"),
          @quote.q("word_sub(i,word(1))"),
          @quote.q("(word_zx(EL(val(word_sub(i,word(1))),raw)) : Word[32])"),
        ],
        ctx~,
      ),
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([
        seq([
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.first(
            @list.List([
              @tactics.first_assum(t => @tactics.accept_tac(t)),
              @int.asm_arith_tac,
            ]),
          ),
        ]),
        @tactics.disch_tac,
      ]),
    ),
  ])
  let placed_rows_tm = @quote.elab_term(
    @quote.q(
      (
        #|sd_write16(
        #|  sd_write(rows,
        #|    val(word_jshl((word_zx(EL(val(word_sub(i,word(1))),raw)) : Word[32]),word(2)))+128,
        #|    word_sub(word(sd_at(rows,val(word_jshl((word_zx(EL(val(word_sub(i,word(1))),raw)) : Word[32]),word(2)))+128)),word(1))),
        #|  val(word_jshl(
        #|    (word_sub(word(sd_at(rows,val(word_jshl((word_zx(EL(val(word_sub(i,word(1))),raw)) : Word[32]),word(2)))+128)),word(1)) : Word[32]),
        #|    word(1)))+192,
        #|  word_sub(i,word(1)))
      ),
    ),
    ctx~,
  )
  let sort_part1 = src_fragment(
    "sd_build_source_scatter_step",
    rp,
    sort_here,
    sort_ops[:10].to_owned(),
    sort_after,
    sort_ls,
    rules=[
      "sd_symbol_load", "sd_table_load32", "sd_table_store32", "sd_table_store16",
    ] +
    @logic.step_rules,
    vcs=[
      seq([sub_i_fact, @int.asm_arith_tac]),
      seq([sort_read_facts, @int.asm_arith_tac]),
      seq([sort_read_facts, @int.asm_arith_tac]),
      seq([
        sort_insert_facts,
        @tactics.mp_tac(
          @proofutil.at_q(
            "sd_write_view",
            [
              @quote.q("rows"),
              @quote.q(
                "val(word_jshl((word_zx(EL(val(word_sub(i,word(1))),raw)) : Word[32]),word(2)))+128",
              ),
              @quote.q(
                "(word_sub(word(sd_at(rows,val(word_jshl((word_zx(EL(val(word_sub(i,word(1))),raw)) : Word[32]),word(2)))+128)),word(1)) : Word[32])",
              ),
            ],
            ctx~,
          ),
        ),
        @int.asm_arith_tac,
      ]),
      seq([
        @proofutil.exs_term([placed_rows_tm]),
        sort_insert_facts,
        @proofutil.both([@equal.gsym(thm("sd_write16"))]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @tactics.first_assum(t => @tactics.accept_tac(t)),
            @int.asm_arith_tac,
          ]),
        ),
      ]),
      seq([
        @proofutil.exs_term([rows]),
        sort_read_facts,
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("EL(val(word_sub(i,word(1))),lens) == 0"), ctx~),
          seq([
            @tactics.undisch_tac(
              @quote.elab_term(
                @quote.q("(word_zx(EL(val(word_sub(i,word(1))),raw)) : Word[32]) == word(0)"),
                ctx~,
              ),
            ),
            rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]),
            @int.asm_arith_tac,
          ]),
        ),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @tactics.first_assum(t => @tactics.accept_tac(t)),
            @logic.solve(@int.asm_arith_tac),
            seq([
              @tactics.match_mp_tac(thm("sd_scatter_skip")),
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.first(
                @list.List([
                  @tactics.first_assum(t => @tactics.accept_tac(t)),
                  @int.asm_arith_tac,
                ]),
              ),
            ]),
          ]),
        ),
      ]),
    ],
  )
  let sort_part2 = src_fragment(
    "sd_build_source_scatter_branch",
    rp,
    sort_after,
    sort_ops[10:].to_owned(),
    sort_leave,
    sort_ls,
    vcs=[
      seq([
        @proofutil.exs_term([rows]),
        @tactics.undisch_tac(
          @quote.elab_term(@quote.q("!(i == word(0))"), ctx~),
        ),
        arw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]),
        @int.asm_arith_tac,
      ]),
      seq([
        @proofutil.exs_term([rows]),
        @logic.subst_only("i"),
        arw([]),
      ]),
    ],
  )
  let sort_rank = seq([
    strip,
    arw([]),
    @proofutil.exs_term([@proofutil.app("val", [i])]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([
          @proofutil.exs_term([rows, i, d, b, slot_]),
          arw([]),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  ])
  let sort_loop = sort_part1
    .then_(sort_part2)
    .ranked(
      "sd_build_source_scatter_loop",
      rank,
      @proofutil.app("val", [n]),
      sort_start,
      sort_rank,
      sort_rank,
    )
  let finish = src_fragment(
    "sd_build_source_result",
    rp,
    sort_leave,
    top_ops[31:].to_owned(),
    post,
    rp_ls,
    vcs=[
      seq([
        rw([@wasm.thm("wasm_bool")]),
        @proofutil.exs_term([rows]),
        arw([]),
        @tactics.match_mp_tac(thm("sd_scatter_end")),
        @tactics.rule_assum_tac(
          @simp.rewrite_rule(ths([@words.thm("VAL_WORD_0")])),
        ),
        @tactics.first_assum(t => @tactics.accept_tac(t)),
      ]),
    ],
  )

  close_source_total(
    "sd_build_source",
    build_func,
    z6,
    pre,
    post,
    [p, wid, n, tab, lim, allow, old, raw, lens, fp],
    args,
    count_piece.then_(range_piece).then_(mark_frag).then_(decide_piece).then_(sort_loop).then_(finish),
    cost_vars=[n, lim],
    code_doc="Inline build from zlib.wasm/raw/stream_decode/huffman.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="Inline WAT build tallies code widths, computes canonical first codes and cumulative ranks, checks Kraft completeness (plus singletons for LL/D and empty trees when allow_empty == 1), and scatters symbols in stable order to produce sd_canonical.",
  )
}

///|
priv enum SrcSearchPoint {
  Head(@kernel.Term)
  Enter
  RefillIn
  Refill
  Ready
  Miss
  Exit
  Save
}

///|
fn prove_symbol_source() -> Unit raise {
  let s = src_state_vars()
  let p = src_word_var("p")
  let src = src_word_var("src")
  let off = src_word_var("off")
  let len = src_word_var("len")
  let tab = src_word_var("tab")
  let cap = src_word_var("cap")
  let used0 = src_word_var("used0")
  let hold0 = src_word_var("hold0")
  let bits0 = src_word_var("bits0")
  let code0 = src_word_var("code0")
  let depth0 = src_word_var("depth0")
  let input = src_bytes_var("input")
  let rows = src_bytes_var("rows")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let rank = src_num_var("rank")
  let k = src_num_var("k")

  let u = src_word_var("u")
  let r = src_word_var("r")
  let w = src_word_var("w")
  let a = src_word_var("a")
  let g = src_word_var("g")
  let b = src_word_var("b")
  let j = src_word_var("j")
  let result = src_word_var("result")
  let z8 = src_zeros_term(8)
  let ctx = s.args() +
    [
      p, src, off, len, tab, cap, used0, hold0, bits0, code0, depth0, input,
      rows, fp, args, rank, k, u, r, w, a, g, b, j, result,
    ]

  let hgoal_tm = @quote.elab_term(
    @quote.q("sd_search(15 - val(depth0),len,input,rows,cap,used0,hold0,bits0,code0,depth0)"),
    ctx~,
  )
  let hg_v = @kernel.mk_var("hg_v", @kernel.type_of(hgoal_tm))
  let z8_v = src_value_var("z8_v")
  let pre0 = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,z8_v) &&
          #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(src)),V_num(ConstInt32(off)),
          #|         V_num(ConstInt32(len)),V_num(ConstInt32(tab)),V_num(ConstInt32(cap))] &&
          #|(val(depth0) < 15 &&
          #| val(used0) <= val(len) && val(len) == LENGTH(input) &&
          #| val(word_add(src,off))+LENGTH(input) <= 4294967296 &&
          #| val(word_add(p,tab))+LENGTH(rows) <= 4294967296 &&
          #| 192+2*val(cap) <= LENGTH(rows)) &&
          #|star(pts(val(word_add(p,tab)),rows),
          #|  star(pts(val(word_add(src,off)),input),
          #|    star(pts(val(p)+0,serialise_i32(used0)),
          #|      star(pts(val(p)+48,serialise_i32(hold0)),
          #|        star(pts(val(p)+52,serialise_i32(bits0)),
          #|          star(pts(val(p)+72,serialise_i32(code0)),
          #|            star(pts(val(p)+76,serialise_i32(depth0)),fp(gs,ms))))))),h)
        ),
      ),
      ctx=ctx + [z8_v],
    ),
  )
  let pre = @kernel.vsubst(@list.List([(z8, z8_v)]), pre0)
  let post0 = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == [V_num(ConstInt32(SND(SND(SND(SND(SND(hg_v)))))))] &&
          #|star(pts(val(word_add(p,tab)),rows),
          #|  star(pts(val(word_add(src,off)),input),
          #|    star(pts(val(p)+0,serialise_i32(FST(hg_v))),
          #|      star(pts(val(p)+48,serialise_i32(FST(SND(hg_v)))),
          #|        star(pts(val(p)+52,serialise_i32(FST(SND(SND(hg_v))))),
          #|          star(pts(val(p)+72,serialise_i32(
          #|            if SND(SND(SND(SND(SND(hg_v))))) == word(4294967295) {
          #|              FST(SND(SND(SND(hg_v))))
          #|            } else { word(0) })),
          #|            star(pts(val(p)+76,serialise_i32(
          #|              if SND(SND(SND(SND(SND(hg_v))))) == word(4294967295) {
          #|                FST(SND(SND(SND(SND(hg_v)))))
          #|              } else { word(0) })),
          #|              fp(gs,ms))))))),h)
        ),
      ),
      ctx=ctx + [hg_v],
    ),
  )
  let post = @kernel.vsubst(@list.List([(hgoal_tm, hg_v)]), post0)

  // In source `huffman.wasm.mbt`: locals 6..13 are `[u, r, w, a, g, b, j, result]`!
  let mk_hinv = (point : SrcSearchPoint) => {
    let is_out = point is Exit || point is Save
    let is_save = point is Save
    let res_tm = if is_out {
      result
    } else {
      @quote.elab_term(@quote.q("(word(4294967294) : Word[32])"))
    }
    let a_reg = if is_save {
      @quote.elab_term(
        @quote.q("if result == word(4294967295) { a } else { word(0) }"),
        ctx~,
      )
    } else {
      a
    }
    let g_reg = if is_save {
      @quote.elab_term(
        @quote.q("if result == word(4294967295) { g } else { word(0) }"),
        ctx~,
      )
    } else {
      g
    }
    let regs = @proofutil.values_term([
      p,
      @quote.elab_term(@quote.q("word_add(src,off)"), ctx~),
      off,
      len,
      @quote.elab_term(@quote.q("word_add(p,tab)"), ctx~),
      cap,
      u,
      r,
      w,
      a_reg,
      g_reg,
      b,
      j,
      res_tm,
    ])
    let mem_tm = if is_save {
      @quote.elab_term(
        @quote.q(
          (
            #|star(pts(val(word_add(p,tab)),rows),
            #|  star(pts(val(word_add(src,off)),input),
            #|    star(pts(val(p)+0,serialise_i32(u)),
            #|      star(pts(val(p)+48,serialise_i32(r)),
            #|        star(pts(val(p)+52,serialise_i32(w)),
            #|          star(pts(val(p)+72,serialise_i32(code0)),
            #|            star(pts(val(p)+76,serialise_i32(depth0)),fp(gs,ms))))))),h)
          ),
        ),
        ctx~,
      )
    } else {
      @quote.elab_term(
        @quote.q(
          (
            #|star(pts(val(word_add(p,tab)),rows),
            #|  star(pts(val(word_add(src,off)),input),
            #|    star(pts(val(p)+0,serialise_i32(used0)),
            #|      star(pts(val(p)+48,serialise_i32(hold0)),
            #|        star(pts(val(p)+52,serialise_i32(bits0)),
            #|          star(pts(val(p)+72,serialise_i32(code0)),
            #|            star(pts(val(p)+76,serialise_i32(depth0)),fp(gs,ms))))))),h)
          ),
        ),
        ctx~,
      )
    }
    let test_v = @kernel.mk_var("test_v", @kernel.bool_ty)
    let fact0 = match point {
      Head(t_tm) =>
        @bool.mk_exists(
          k,
          @kernel.vsubst(
            @list.List([(t_tm, test_v)]),
            @quote.elab_term(
              @quote.q(
                "test_v && val(g) < 15 && val(g)+k == 15 && sd_search(k,len,input,rows,cap,u,r,w,a,g) == hg_v",
              ),
              ctx=ctx + [test_v, hg_v],
            ),
          ),
        )
      Enter =>
        @quote.elab_term(
          @quote.q(
            "val(g) < 15 && val(g)+rank == 15 && sd_search(rank,len,input,rows,cap,u,r,w,a,g) == hg_v",
          ),
          ctx=ctx + [hg_v],
        )
      RefillIn =>
        @quote.elab_term(
          @quote.q(
            "val(g) < 15 && val(g)+rank == 15 && !word_uge(g,word(sd_at(rows,0))) && w == word(0) && sd_search(rank,len,input,rows,cap,u,r,word(0),a,g) == hg_v",
          ),
          ctx=ctx + [hg_v],
        )
      Refill =>
        @quote.elab_term(
          @quote.q(
            "val(g) < 15 && val(g)+rank == 15 && !word_uge(g,word(sd_at(rows,0))) && w == word(0) && !(len == u) && sd_search(rank,len,input,rows,cap,u,r,word(0),a,g) == hg_v",
          ),
          ctx=ctx + [hg_v],
        )
      Ready =>
        @quote.elab_term(
          @quote.q(
            (
              #|val(g) < 15 && val(g)+rank == 15 &&
              #|sd_lookup(rows,cap,u,word_jushr(r,word(1)),word_sub(w,word(1)),
              #|  word_add(word_and(r,word(1)),word_jshl(a,word(1))),word_add(g,word(1)),
              #|  sd_search(rank-1,len,input,rows,cap,u,word_jushr(r,word(1)),word_sub(w,word(1)),
              #|    word_add(word_and(r,word(1)),word_jshl(a,word(1))),word_add(g,word(1)))) == hg_v
            ),
          ),
          ctx=ctx + [hg_v],
        )
      Miss =>
        @quote.elab_term(
          @quote.q(
            "0 < rank && val(g)+(rank-1) == 15 && sd_search(rank-1,len,input,rows,cap,u,r,w,a,g) == hg_v",
          ),
          ctx=ctx + [hg_v],
        )
      Exit | Save =>
        @quote.elab_term(
          @quote.q("hg_v == (u,r,w,a,g,result)"),
          ctx=ctx + [hg_v],
        )
    }
    let fact = @kernel.vsubst(@list.List([(hgoal_tm, hg_v)]), fact0)
    let lc_v = src_value_var("lc_v")
    let fc_v = @kernel.mk_var("fc_v", @kernel.bool_ty)
    let mm_v = @kernel.mk_var("mm_v", @kernel.bool_ty)
    let body0 = @quote.elab_term(
      @quote.q(
        (
          #|lc == lc_v &&
          #|(val(u) <= val(len) && val(len) == LENGTH(input) &&
          #| val(word_add(src,off))+LENGTH(input) <= 4294967296 &&
          #| val(word_add(p,tab))+LENGTH(rows) <= 4294967296 &&
          #| 192+2*val(cap) <= LENGTH(rows)) &&
          #|fc_v && mm_v
        ),
      ),
      ctx=ctx + [lc_v, fc_v, mm_v],
    )
    let body = @kernel.vsubst(
      @list.List([(regs, lc_v), (fact, fc_v), (mem_tm, mm_v)]),
      body0,
    )
    let qvars = [u, r, w, a, g, b, j] + (if is_out { [result] } else { [] })
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        @bool.list_mk_exists(@list.List(qvars), body),
      ]),
    )
  }

  let start_inv = mk_hinv(
    Head(@quote.elab_term(@quote.q("k < 15 + 1"), ctx~)),
  )
  let enter_inv = mk_hinv(Enter)
  let refill_in_inv = mk_hinv(RefillIn)
  let refill_inv = mk_hinv(Refill)
  let ready_inv = mk_hinv(Ready)
  let miss_inv = mk_hinv(Miss)
  let back_inv = mk_hinv(
    Head(@quote.elab_term(@quote.q("k < rank"), ctx~)),
  )
  let exit_inv = mk_hinv(Exit)
  let save_inv = mk_hinv(Save)

  let top_ops = @basics.dest_list(symbol_func.code_term()).to_array()
  let rp = src_assertion("rp")
  let rp_ls = src_labels_term(rp, [rp])

  let pre_frag = src_fragment(
    "sd_symbol_source_enter",
    rp,
    pre,
    top_ops[:25].to_owned(),
    start_inv,
    rp_ls,
    rws=[@lists.thm("APPEND")],
    vcs=[
      seq([
        @proofutil.exs_term([
          @quote.elab_term(@quote.q("15 - val(depth0)"), ctx~),
        ]),
        rw([]),
        @int.asm_arith_tac,
      ]),
    ],
  )

  let blk_inner = @basics.dest_list(parts(top_ops[25])[1]).to_array()
  let inner = @basics.dest_list(parts(blk_inner[0])[1]).to_array()
  let refill_then_ops = @basics.dest_list(parts(inner[7])[1]).to_array()
  let tail_start = inner.length() - 4
  assert_eq(@logic.head_name(inner[tail_start - 1]), "If")

  let loop_ls = src_labels_term(rp, [back_inv, exit_inv, rp])
  let refill_ls = src_labels_term(rp, [ready_inv, back_inv, exit_inv, rp])

  let unroll_regs = seq([
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("0 < rank"), ctx~),
      @int.asm_arith_tac,
    ),
    @tactics.mp_tac(
      @proofutil.at_q(
        "sd_search_more",
        [
          @quote.q("rank"),
          @quote.q("len"),
          @quote.q("input"),
          @quote.q("rows"),
          @quote.q("cap"),
          @quote.q("u"),
          @quote.q("r"),
          @quote.q("w"),
          @quote.q("a"),
          @quote.q("g"),
        ],
        ctx~,
      ),
    ),
    @logic.subst_vars(),
    arw([]),
    @tactics.disch_tac,
    arw([]),
  ])
  let unroll_fresh = seq([
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("0 < rank"), ctx~),
      @int.asm_arith_tac,
    ),
    @tactics.mp_tac(
      @proofutil.at_q(
        "sd_search_more",
        [
          @quote.q("rank"),
          @quote.q("len"),
          @quote.q("input"),
          @quote.q("rows"),
          @quote.q("cap"),
          @quote.q("u"),
          @quote.q("r"),
          @quote.q("word(0)"),
          @quote.q("a"),
          @quote.q("g"),
        ],
        ctx~,
      ),
    ),
    @logic.subst_vars(),
    arw([]),
    @tactics.disch_tac,
    arw([]),
  ])

  let iter_head = src_fragment(
    "sd_symbol_source_head",
    rp,
    enter_inv,
    inner[:7].to_owned(),
    src_guarded_pre(refill_in_inv, ready_inv),
    loop_ls,
    rules=["sd_table_first"] + @logic.step_rules,
    vcs=[
      @int.asm_arith_tac,
      unroll_regs,
      seq([
        @class.cond_cases_tac,
        @tactics.first(
          @list.List([
            @logic.solve(
              seq([
                @tactics.rule_assum_tac(
                  @simp.rewrite_rule(ths([thm("wasm_bool_zero")])),
                ),
                @tactics.try_tac(@proofutil.exs_term([u, r, w, a, g, b, j])),
                unroll_regs,
              ]),
            ),
            @logic.solve(
              seq([
                @tactics.rule_assum_tac(
                  @simp.rewrite_rule(ths([thm("wasm_bool_zero")])),
                ),
                @tactics.try_tac(@proofutil.exs_term([u, r, w, a, g, b, j])),
                @logic.subst_vars(),
                arw([]),
              ]),
            ),
          ]),
        ),
      ]),
    ],
  )

  let refill_eof = src_fragment(
    "sd_symbol_source_eof",
    rp,
    refill_in_inv,
    refill_then_ops[:4].to_owned(),
    refill_inv,
    refill_ls,
    rws=[thm("wasm_bool_zero")],
    vcs=[
      seq([
        @tactics.first_assum(th => {
          if @basics.is_eq(@kernel.concl(th)) &&
            @basics.aconv(@equal.lhs(@kernel.concl(th)), u) &&
            @basics.aconv(@equal.rhs(@kernel.concl(th)), len) {
            @tactics.assume_tac(@equal.sym(th))
          } else {
            @tactics.no_tac
          }
        }),
        unroll_fresh,
      ]),
    ],
  )
  let read_lt_tac = seq([
    @tactics.undisch_tac(
      @quote.elab_term(@quote.q("!(len == u)"), ctx~),
    ),
    rw([@equal.gsym(@words.thm("VAL_EQ"))]),
    @int.asm_arith_tac,
  ])
  let refill_load = src_fragment(
    "sd_symbol_source_refill",
    rp,
    refill_inv,
    refill_then_ops[4:].to_owned(),
    ready_inv,
    refill_ls,
    rules=["sd_symbol_load"] + @logic.step_rules,
    vcs=[
      read_lt_tac,
      seq([
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("val(u) < val(len)"), ctx~),
          read_lt_tac,
        ),
        @tactics.mp_tac(
          @proofutil.at_q("val_add_one", [@quote.q("u"), @quote.q("len")], ctx~),
        ),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([arw([]), @tactics.disch_tac]),
        ),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([@int.asm_arith_tac, unroll_fresh]),
        ),
      ]),
    ],
  )
  let refill_guarded = refill_eof.then_(refill_load).guarded()

  let code_bit_comm = src_prove(
    "code_bit_comm",
    @quote.elab_term(
      @quote.q(
        "∀ a : Word[32], ∀ r : Word[32], word_add(word_jshl(a,word(1)),word_and(r,word(1))) == word_add(word_and(r,word(1)),word_jshl(a,word(1)))",
      ),
    ),
    rw([@words.thm("WORD_ADD_SYM")]),
  )
  let bump_g = seq([
    @tactics.mp_tac(
      @proofutil.at_q("val_add_small", [@quote.q("g"), @quote.q("1")], ctx~),
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
    ),
  ])
  let row_vc = seq([
    bump_g,
    @tactics.mp_tac(
      @proofutil.at_q("sd_stride_2", [@quote.q("word_add(g,word(1))")], ctx~),
    ),
    @int.asm_arith_tac,
  ])
  let lookup_unfold = seq([
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([code_bit_comm]))),
    @tactics.first_x_assum(t => {
      let c = @kernel.concl(t)
      if @basics.is_eq(c) && @logic.head_name(@equal.lhs(c)) == "sd_lookup" {
        @tactics.mp_tac(@simp.pure_rewrite_rule(ths([thm("sd_lookup")]))(t))
      } else {
        @tactics.no_tac
      }
    }),
  ])
  let hit_vc = seq([lookup_unfold, arw([]), @tactics.disch_tac, arw([])])
  let in_range_vc = seq([
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([code_bit_comm]))),
    @tactics.first_assum(t => {
      let c = @kernel.concl(t)
      if @basics.is_neg(c) && @logic.head_name(@kernel.rand(c)) == "word_uge" {
        let index = parts(@kernel.rand(c))[0]
        @tactics.mp_tac(@bool.ispec(index, thm("sd_stride_1")))
      } else {
        @tactics.no_tac
      }
    }),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("val_uge")]))),
    @int.asm_arith_tac,
  ])
  let miss_vc = seq([
    bump_g,
    lookup_unfold,
    arw([]),
    @tactics.disch_tac,
    arw([]),
    @int.asm_arith_tac,
  ])
  let iter_lookup = src_fragment(
    "sd_symbol_source_lookup",
    rp,
    ready_inv,
    inner[8:tail_start].to_owned(),
    miss_inv,
    loop_ls,
    rules=["sd_table_load32", "sd_table_load16"] + @logic.step_rules,
    rws=[code_bit_comm, thm("wasm_bool_zero")],
    vcs=[row_vc, row_vc, row_vc, hit_vc, in_range_vc, hit_vc, miss_vc],
  )

  let val15_th = src_prove(
    "val15_th",
    @quote.elab_term(@quote.q("val((word(15) : Word[32])) == 15")),
    @tactics.conv_tac(@words.word_reduce_conv),
  )
  let limit_tac = @tactics.rule_assum_tac(
    @simp.rewrite_rule(ths([thm("val_ult"), val15_th])),
  )
  let rank_m1 = @quote.elab_term(@quote.q("rank - 1"), ctx~)
  let iter_tail = src_fragment(
    "sd_symbol_source_tail",
    rp,
    miss_inv,
    inner[tail_start:].to_owned(),
    exit_inv,
    loop_ls,
    vcs=[
      seq([
        limit_tac,
        @proofutil.exs_term([rank_m1]),
        arw([]),
        @int.asm_arith_tac,
      ]),
      seq([
        limit_tac,
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("rank - 1 == 0"), ctx~),
          @int.asm_arith_tac,
        ),
        @tactics.first_x_assum(t => {
          let c = @kernel.concl(t)
          if @basics.is_eq(c) &&
            @logic.head_name(@equal.lhs(c)) == "sd_search" &&
            @basics.aconv(parts(@equal.lhs(c))[0], rank_m1) {
            @tactics.mp_tac(t)
          } else {
            @tactics.no_tac
          }
        }),
        arw([thm("sd_search")]),
        @tactics.disch_tac,
        arw([]),
      ]),
    ],
  )

  let symbol_rank = (hold_name : String) => {
    let hold_v = src_word_var(hold_name)
    seq([
      strip,
      arw([]),
      @proofutil.exs_term([k]),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          @int.asm_arith_tac,
          seq([
            @proofutil.exs_term([u, hold_v, w, a, g, b, j]),
            arw([]),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ])
  }
  let loop_blk = iter_head
    .then_(refill_guarded)
    .then_(iter_lookup)
    .then_(iter_tail)
    .ranked(
      "sd_symbol_source_loop",
      rank,
      @proofutil.nat(15),
      start_inv,
      symbol_rank("r'"),
      symbol_rank("r"),
    )
    .block()

  let post1 = src_fragment(
    "sd_symbol_source_result",
    rp,
    exit_inv,
    top_ops[26:39].to_owned(),
    save_inv,
    rp_ls,
    rws=[thm("wasm_bool_zero")],
    vcs=[
      seq([@proofutil.exs_term([a, g]), @tactics.refl_tac]),
    ],
  )
  let post2 = src_fragment(
    "sd_symbol_source_exit",
    rp,
    save_inv,
    top_ops[39:].to_owned(),
    post,
    rp_ls,
  )

  close_source_total(
    "sd_symbol_source",
    symbol_func,
    z8,
    pre,
    post,
    [p, src, off, len, tab, cap, used0, hold0, bits0, code0, depth0, input, rows, fp],
    args,
    pre_frag.then_(loop_blk).then_(post1).then_(post2),
    code_doc="Inline symbol from zlib.wasm/raw/stream_decode/huffman.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="Inline WAT symbol searches MSB-first in the canonical Huffman table up to row-zero search bound (<= 15 bits) according to sd_search, saving the partial prefix on starvation (-1) and rejecting unused or out-of-range codes (-2).",
  )
}
