// SyncFlush loop transitions:
// 1. Stage 5 (action == 2): emit(..., 2), set phase = 4, branch to loop head.
// 2. Stage 1 (phase == 4): finish_flush 2-copy slide, set phase = 1, return 4.

///|
fn Turn::synced(t : Turn, pkt : String) -> Turn {
  let u = { ..t, ph: "4", fields: t.fields.copy(), }
  let f = u.fields
  f[3] = "0"
  f[4] = "0"
  f[5] = word("newix")
  f[6] = word("neww")
  f[11] = ti_nil
  f[12] = pkt
  f[13] = "(unused : " + bs + ")"
  f[14] = "(other : " + bs + ")"
  u
}

///|
fn te_pure_sync() -> Unit raise {
  let t = te_input()
  let pkt = "(pkt : " + bs + ")"
  let u = t.synced(pkt)
  let sync_new = [
    pkt,
    word("newix"),
    word("neww"),
    "(unused : " + bs + ")",
    "(other : " + bs + ")",
  ]
  let vars = tv_args[:5].to_owned() +
    tv_args[6:10].to_owned() +
    tv_parts[:11].to_owned() +
    tv_parts[13:].to_owned() +
    sync_new
  let page = (t : Turn, fl : String) => {
    "se_page(" +
    (tv_args[:5].to_owned() +
    [t.ph] +
    tv_args[6:8].to_owned() +
    [fl, tv_args[9]] +
    t.fields).join(",") +
    ")"
  }
  let payload = "(if raw == NIL { pkt == sync_marker(c,r) } else { " +
    "∃ piece : " + bs + ", ∃ yy : Num, ∃ ss : Num, " +
    "se_event(mode,hist,raw,c,r,piece,yy,ss,false) && ss < 8 && yy < EXP(2,ss) && " +
    "pkt == APPEND(piece,sync_marker(yy,ss)) })"
  let fact = "debt == 0 && " +
    payload +
    " && LENGTH(pkt)+LENGTH(unused) == 32800 && LENGTH(other) == LENGTH(scratch)"
  let goal = tick_bind(vars) +
    page(t, "(flushes : Num)") +
    " && " +
    fact +
    " → " +
    page(u, "SUC((flushes : Num))")
  let l = @lists.thm
  let misc = [
    thm("se_page"),
    l("LENGTH_APPEND"),
    l("LENGTH"),
    @arith.thm("ADD_CLAUSES"),
    arith(
      "!(1 == 2) && !(1 == 3) && !(1 == 4) && !(4 == 1) && !(4 == 2) && !(4 == 3) && 1 <= 1 && 1 <= 4 && 4 <= 4 && 0 < 8 && 0 < EXP(2,0)",
    ),
  ]
  let _ = lemma(
    "se_page_sync",
    goal,
    seq([
      gen,
      rw(misc),
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          @logic.solve(arw([])),
          @logic.solve(@int.asm_arith_tac),
          @logic.solve(seq([strip, arw([])])),
          seq([
            @tactics.disch_then(valid => {
              @tactics.first_assum(h => @tactics.assume_tac(@bool.mp(h, valid)))
            }),
            @tactics.thenl(
              @class.asm_cases_tac(tm("(raw : \{bs}) == NIL")),
              @list.List([
                seq([
                  @tactics.first_x_assum(t => {
                    if @logic.head_name(@kernel.concl(t)) == "COND" {
                      @tactics.mp_tac(t)
                    } else {
                      @tactics.no_tac
                    }
                  }),
                  arw([]),
                  @tactics.disch_tac,
                  arw([]),
                  @tactics.match_mp_tac(
                    at("se_buffered_sync_empty", se_cfg + [
                      buf_seen,
                      buf_sent,
                      ti_nil,
                      "(flushes : Num)",
                      t.fields[8],
                      t.fields[9],
                      t.fields[3],
                      t.fields[4],
                      "(debt : Num)",
                    ]),
                  ),
                  arw([]),
                  @int.asm_arith_tac,
                ]),
                seq([
                  @tactics.first_x_assum(t => {
                    if @logic.head_name(@kernel.concl(t)) == "COND" {
                      @tactics.mp_tac(t)
                    } else {
                      @tactics.no_tac
                    }
                  }),
                  arw([]),
                  @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
                  arw([]),
                  @tactics.match_mp_tac(
                    at("se_buffered_sync_block", se_cfg + [
                      buf_seen,
                      buf_sent,
                      ti_nil,
                      "(flushes : Num)",
                      t.fields[8],
                      t.fields[9],
                      t.fields[3],
                      t.fields[4],
                      "(debt : Num)",
                      "(piece : \{bs})",
                      "(yy : Num)",
                      "(ss : Num)",
                    ]),
                  ),
                  arw([@equal.gsym(l("LENGTH_EQ_NIL"))]),
                  @tactics.undisch_tac(tm("!((raw : \{bs}) == NIL)")),
                  rw([@equal.gsym(l("LENGTH_EQ_NIL"))]),
                  @int.asm_arith_tac,
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

///|
fn te_lift_sync() -> Unit raise {
  let t = te_input()
  let pkt = "(pkt : " + bs + ")"
  let u = t.synced(pkt)
  let sync_new = [
    pkt,
    word("newix"),
    word("neww"),
    "(unused : " + bs + ")",
    "(other : " + bs + ")",
  ]
  let lc = tm(values(t.registers()))
  let f = t.fields
  let params = [
    word("p"),
    t.accepted(),
    f[7],
    f[8],
    f[9],
    f[13],
    f[3],
    f[4],
    f[5],
    f[6],
    f[14],
  ]
  let frame = t.frame([
    3, 5, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29,
    30,
  ])
  let call = @bool.ispecl(
    @list.List(
      (tf_env[1:].to_owned() + [tf_labs, se_cfg[1], se_cfg[0]] + params).map(tm) +
      [lc, frame],
    ),
    thm("se_packet_sync"),
  )
  let args = ["p", "word(fmt)", "word(mode)", "word(2)"]
  let regs_post = t.registers()
  regs_post[10] = "word(4)"
  let post_fn = "(gs : List[Value]) => (ms : Num) => (h : " +
    heap +
    ") => se_step_back(" +
    se_cursor() +
    "," +
    ti_rank +
    ",NIL," +
    values(regs_post) +
    ",gs,ms,h)"
  let lims = "se_natives(inst,fs) && mode <= 2 && fmt <= 2 && val(p)+LENGTH(state) <= 4294967296 && val(p)+98656 <= " +
    te_mem +
    " && " +
    t.limits() +
    " && action == 2 && taken == n && phase == 1"
  let goal = tick_bind(te_context()) +
    lims +
    " → sl_total_g(se_spec(inst),fs,tabs,inst,rp," +
    t.stack(args) +
    ",[Call(28)],st(NIL," +
    values(t.registers()) +
    "," +
    post_fn +
    "),labs,2000000000000)"
  let needed = @basics.dest_imp(@kernel.concl(call)).0
  let after = tm(
    "st((NIL : List[Value])," + values(t.registers()) + "," + post_fn + ")",
  )
  let before = tm(t.stack(args))
  let effect = at(
    "se_page_sync",
    t.page_args()[:5].to_owned() +
    t.page_args()[6:10].to_owned() +
    t.fields[:11].to_owned() +
    t.fields[13:].to_owned() +
    sync_new,
  )
  let _ = lemma(
    "se_turn_sync",
    goal,
    seq([
      gen,
      @tactics.disch_then(start => {
        let h = se_fields(start)
        let facts = [
          h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[8], h[9], h[10], h[11], h[12], h[13],
        ].map(@tactics.assume_tac)
        let req = tf_tac(
          needed,
          seq(
            facts +
            [
              @tactics.rule_assum_tac(
                @simp.rewrite_rule(
                  ths([
                    thm("se_page"),
                    @lists.thm("LENGTH"),
                    @arith.thm("ADD_CLAUSES"),
                  ]),
                ),
              ),
              @logic.split_conjs(),
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.first(
                @list.List([
                  @logic.solve(arw([])),
                  @logic.solve(seq([strip, arw([])])),
                  @int.asm_arith_tac,
                ]),
              ),
            ],
          ),
        )
        let p = se_split_total(normal(@bool.mp(call, req)))
        let addresses = seq(
          [256, 33024, 65792, 98592].map(k => {
            tp_use(at("enc_dest", [word("p"), k.to_string()]))
          }),
        )
        let known = se_fields(
          @simp.pure_rewrite_rule(ths([thm("se_page")]))(h[10]),
        )
        let least = @bool.conjunct1(
          se_accept(at("se_abi_sizes", [ti_init, se_cfg[1]]), [
            h[1],
            known[0],
            known[1],
          ]),
        )
        let big = tf_tac(
          tm(ti_bound),
          seq([@tactics.mp_tac(least), @tactics.mp_tac(h[3]), @int.arith_tac]),
        )
        let point = seq([
          @tactics.assume_tac(big),
          @tactics.assume_tac(h[4]),
          addresses,
        ])
        let heap_eq = seq([
          rw([thm("se_contents")]),
          @logic.beta_goal(),
          @tactics.disch_tac,
          tp_cells([
            @lists.thm("APPEND"),
            @arith.thm("ADD_CLAUSES"),
            arith("!(1 == 4)"),
          ]),
        ])
        let enter = seq([
          gen,
          rw([thm("st")]),
          @logic.beta_goal(),
          point,
          @tactics.disch_then(data => {
            let f = se_fields(data)
            let size = @bool.mp(te_mem_equal(t), f[2])
            seq([
              rw([f[0], f[1], size, h[4]]),
              @tactics.mp_tac(f[2]),
              rw([size]),
              heap_eq,
            ])
          }),
        ])
        let n = se_sample[0]
        let left = "(" + n + "-" + ti_take + ")"
        let span = "LENGTH(" + tv_parts[9] + ")"
        let leave = seq([
          gen,
          @logic.beta_goal(),
          rw([thm("st")]),
          @tactics.disch_then(data => {
            let f = se_fields(data)
            se_open(sync_new, claim => {
              let a = se_fields(claim)
              let lift = tf_tac(
                @basics.dest_imp(@kernel.concl(effect)).0,
                seq(
                  facts +
                  [
                    @tactics.strip_assume_tac(claim),
                    @tactics.repeat_tac(@tactics.conj_tac),
                    @tactics.first(
                      @list.List([
                        @logic.solve(arw([])),
                        @logic.solve(seq([strip, arw([])])),
                        @int.asm_arith_tac,
                      ]),
                    ),
                  ],
                ),
              )
              let page = @simp.rewrite_rule(ths([arith("!(1 == 4)"), h[12]]))(
                @bool.mp(effect, lift),
              )
              let post = seq([
                point,
                @tactics.mp_tac(a[a.length() - 1]),
                heap_eq,
              ])
              seq([
                rw([f[0], f[1], thm("se_step_back")]),
                se_witness([left, span]),
                @tactics.assume_tac(h[9]),
                @tactics.assume_tac(h[10]),
                @tactics.assume_tac(h[11]),
                @tactics.assume_tac(h[12]),
                @tactics.assume_tac(h[13]),
                @tactics.thenl(
                  @tactics.repeat_tac(@tactics.conj_tac),
                  @list.List([
                    seq([
                      @tactics.mp_tac(h[10]),
                      rw([thm("se_page")]),
                      @int.arith_tac,
                    ]),
                    seq([@tactics.mp_tac(h[9]), rw([])]),
                    @tactics.disj1_tac,
                  ]),
                ),
                @tactics.match_mp_tac(thm("se_stage_leave")),
                @tactics.thenl(
                  @tactics.conj_tac,
                  @list.List([
                    @tactics.accept_tac(big),
                    seq([
                      @simp.pure_rewrite_tac(ths([thm("se_stage_0")])),
                      se_witness(u.tuple()),
                      rw([
                        thm("st"),
                        h[5],
                        h[6],
                        h[11],
                        h[12],
                        h[13],
                        @lists.thm("LENGTH"),
                        thm("se_rank"),
                        arith("!(4 == 1) && (∀ x : Num, x+1 == SUC(x))"),
                        page,
                      ]),
                      @tactics.repeat_tac(@tactics.conj_tac),
                      @tactics.first(
                        @list.List([
                          @logic.solve(seq(facts + [@int.asm_arith_tac])),
                          post,
                        ]),
                      ),
                    ]),
                  ]),
                ),
              ])
            })(f[2])
          }),
        ])
        let piece = p.switch_view(before, after, enter, leave)
        @tactics.accept_tac(@logic.total_g(piece.safe, piece.term))
      }),
    ]),
    kind="theorem",
  )
}

///|
fn tx_emit_sync() -> Unit raise {
  let depth = 1
  let loop_ = tx_code()
  let arm = tx_body(loop_[28])
  let t = te_input()
  let post = tm(ti_stage(6))
  let ctx = te_context()
  let args = ctx[:3].to_owned() +
    [ti_reply(), tx_labels(depth)] +
    ctx[5:].to_owned()
  let fact = tx_inst("se_turn_sync", args.map(tm))
  let (conditions, total) = @basics.dest_imp(@kernel.concl(fact))
  let initial = tx_st(t, [])
  let head = tx_walk(
    "sync_args",
    arm[:4].to_owned(),
    initial,
    parts(total)[5],
    depth,
  )
  let result = parts(total)[7]
  let regs = t.registers()
  regs[10] = "word(4)"
  let after = tf_st([], tm(values(regs)), parts(result)[2])
  let back = tx_branch(after, depth, post)
  let suffix = tx_walk("flushing", arm[5:7].to_owned(), result, after, depth).then_(
    back,
  )
  let vars = ctx[:3].to_owned() + ctx[5:].to_owned() + [tx_label(1)]
  let target = @basics.list_mk_icomb(
    "sl_total_g",
    @list.List(
      tx_env() +
      [initial, tf_code(arm), post, tm(tx_labels(depth)), tm("2000000000100")],
    ),
  )
  let _ = @logic.lemma_term(
    "se_branch_sync",
    @bool.list_mk_forall(
      @list.List(vars.map(tm)),
      @bool.mk_imp(conditions, target),
    ),
    seq([
      gen,
      @tactics.disch_then(h => {
        let call = se_split_total(@bool.mp(fact, h))
        @tactics.accept_tac(
          tx_limit(
            head.then_(call).then_(suffix),
            "2000000000100",
            @bool.conjunct1(h),
          ),
        )
      }),
    ]),
    kind="theorem",
  )
}

///|
fn tx_sync_action(x : Tick) -> @tactics.Tactic raise {
  let loop_ = tx_code()
  let t = ti_first()
  let test_ = word("word((action : Num))") + " == word(2)"
  let head = tx_walk(
    "sync_action",
    loop_[25:28].to_owned(),
    tx_st(t, []),
    tx_st(t, ["wasm_bool(" + test_ + ")"]),
    0,
  )
  tx_cases("(action : Num) == 2", (is_sync, h) => {
    let arm = if is_sync {
      let nil = x.cond[0]
      let drained = @bool.mp(x.page[14], nil)
      let run = x.cond[2]
      let done_in = x.cond[3]
      let phase1 = tf_tac(
        tm("(phase : Num) == 1"),
        seq([
          @tactics.mp_tac(x.req[7]),
          @tactics.mp_tac(x.lim[3]),
          tx_assume([h, run]),
          @tactics.thenl(
            @class.asm_cases_tac(tm("(phase : Num) == 4")),
            @list.List([
              seq([arw([]), @int.asm_arith_tac]),
              seq([arw([]), @int.asm_arith_tac]),
            ]),
          ),
        ]),
      )
      let norm = @simp.pure_rewrite_rule(ths([nil, drained, run]))
      let lim = x.lim.map(norm)
      let vars = mod_args +
        se_cursor_args() +
        [ti_rank, t.took, t.sent] +
        t.tmp +
        t.fields[:11].to_owned() +
        t.fields[13:].to_owned() +
        [tx_label(1)]
      let fact = tx_inst("se_branch_sync", vars.map(tm))
      let back = se_split_total(
        @bool.mp(fact, se_pack(x.req[:5].to_owned() + lim + [h, done_in, phase1])),
      )
      let total = @logic.total_g(back.safe, back.term)
      let a = parts(@kernel.concl(total))
      a[5] = tx_st(t, [])
      let target = @basics.list_mk_icomb("sl_total_g", @list.List(a))
      se_split_total(
        tf_tac(
          target,
          seq([
            @simp.pure_rewrite_tac(ths([nil, drained, run])),
            @tactics.accept_tac(total),
          ]),
        ),
      )
    } else {
      let eq = tf_tac(
        tm("(action : Num) == 1"),
        seq([tx_assume([h, x.cond[4], x.req[6]]), @int.asm_arith_tac]),
      )
      tx_next(6, t, 1, x.cond + [eq], x.lim)
    }
    let chosen = arm.only(loop_[28], if is_sync { "word(1)" } else { z }, is_sync)
    let eq_val = if is_sync {
      h
    } else {
      tf_tac(
        tm("(action : Num) == 1"),
        seq([tx_assume([h, x.cond[4], x.req[6]]), @int.asm_arith_tac]),
      )
    }
    let set = tx_cond(
      test_,
      is_sync,
      seq([rw([eq_val]), @tactics.conv_tac(@words.word_reduce_conv), rw([])]),
    )
    tx_decide(5, x, tx_rewrite(head, [set]).then_(chosen))
  })
}

///|
fn tx_branch_val(
  op : @kernel.Term,
  c : String,
  pref : Array[String],
  yes : Piece,
  no : Piece,
  post : @kernel.Term,
) -> Piece raise {
  let test_ = word(c)
  let pos = tm("!(\{test_} == word(0))")
  let neg = tm("\{test_} == word(0)")
  let op_args = parts(op)
  let ty = @kernel.rand(op_args[0])
  let v = tm(values(pref))
  let app = @simp.pure_rewrite_rule(
    ths([@lists.thm("APPEND"), @class.thm("ETA_AX")]),
  )
  let wrap = (arm : Piece, cond : @kernel.Term) => {
    let a = parts(@kernel.concl(arm.safe))
    let stack = parts(a[5])
    let outer = parts(a[8])[1]
    let rule = @bool.ispecl(
      @list.List(
        a[:5].to_owned() + [v, stack[1], stack[2], ty, a[6], post, outer],
      ),
      thm("sl_block_st_g"),
    )
    let normalized = app(normal(rule))
    let prem = @basics.dest_imp(@kernel.concl(normalized)).0
    let target_post = parts(prem)[7]
    let target_label = parts(parts(prem)[8])[0]
    let adapted = arm.post_under(
      target_post,
      cond,
      seq([rw([thm("st"), @lists.thm("APPEND")]), strip, arw([])]),
    )
    let supplied = app(
      normal(
        @kernel.inst_rule(
          @list.List([(target_label, parts(a[8])[0])]),
          adapted.safe,
        ),
      ),
    )
    let safe = @bool.mp(normalized, supplied)
    let term = @logic.block_term(
      module_ok(),
      @logic.total_g(arm.safe, arm.term),
      v,
      ty,
    )
    { safe, term, }
  }
  let y = wrap(yes, pos)
  let n = wrap(no, neg)
  let a = parts(@kernel.concl(y.safe))
  let args = a[:5].to_owned() +
    parts(a[5]) +
    [tm(test_)] +
    op_args +
    [a[7], a[8]]
  let cond = @bool.ispecl(@list.List(args), thm("sl_if_st_g"))
  let safe = @bool.mp(
    cond,
    @bool.conj(@bool.disch(pos, y.safe), @bool.disch(neg, n.safe)),
  )
  let term = @logic.if_term(@bool.disch(pos, y.term), @bool.disch(neg, n.term))
  let reduce = @simp.pure_rewrite_rule(ths([@lists.thm("APPEND")]))
  { safe: reduce(safe), term: reduce(term), }
}

///|
fn tx_flush_slide(
  x : Tick,
  ph4 : @kernel.Thm,
  pos_nz : @kernel.Thm,
  t_read : Turn,
  code : Array[@kernel.Term],
) -> (Piece, Turn) raise {
  // Execute the 35-op 2-copy slide in finish_flush (code = tx_body(body[4])).
  let h_len = ts_len(8)
  let r_len = ts_len(9)
  let sum = "(" + h_len + "+" + r_len + ")"
  let new_h = "se_min(" + sum + ",32768)"
  let keep = "(" + new_h + "-" + r_len + ")"
  let drop_h = "(" + h_len + "-" + keep + ")"
  let new_hist = "se_slide_window(" + tv_parts[8] + "," + tv_parts[9] + ")"
  let new_pad = "take(32768-" + new_h + "," + tv_parts[7] + ")"
  let new_spare = "APPEND(" + new_hist + ",drop(" + new_h + "," + tv_parts[13] + "))"
  let new_free = "APPEND(" + tv_parts[9] + "," + tv_parts[10] + ")"
  let nil = x.cond[0]
  let drained = @bool.mp(x.page[14], nil)
  let spare_len = tf_tac(
    tm("LENGTH(" + tv_parts[13] + ") == 32800"),
    seq([
      @tactics.mp_tac(x.page[7]),
      rw([nil, drained, @lists.thm("LENGTH"), @arith.thm("ADD_CLAUSES")]),
    ]),
  )
  let new_h_lo = tf_tac(
    tm(h_len + " <= " + new_h + " && " + r_len + " <= " + new_h),
    seq([
      tx_assume([x.page[5], x.page[6]]),
      rw([thm("se_min")]),
      @class.cond_cases_tac,
      @int.asm_arith_tac,
    ]),
  )
  let facts = [
    x.req[4],
    x.req[5],
    x.page[5],
    x.page[6],
    x.page[7],
    spare_len,
    pos_nz,
    nil,
    drained,
    se_fields(at("se_min_le", [sum, "32768"]))[0],
    se_fields(at("se_min_le", [sum, "32768"]))[1],
  ] + se_fields(new_h_lo)
  let r56 = ts_read(
    x,
    t_read,
    14,
    "word(" + h_len + ")",
    2,
    ["p", "word(65792)", "p", "word(33024)"],
  )
  let g56 = tx_walk(
    "flush_h",
    code[:6].to_owned(),
    tx_st(t_read, []),
    r56.entry(),
    2,
  )
  let t_cp1 = t_read.spill([(24, "word(" + sum + ")"), (16, "word(" + new_h + ")")])
  let src1_off = "(33024-" + keep + ")"
  let params1 = [
    word("p"),
    word("word(65792)"),
    word("p"),
    word("word(" + src1_off + ")"),
    word("word(" + new_h + ")"),
  ]
  let cond_gt = "word_igt((word(" + sum + ") : Word[32]),word(32768))"
  let gt_ok = ts_infer(at("se_signed_gt", ["32768", sum]), facts)
  let pref4 = ["p", "word(65792)", "p", "word(33024)"]
  let t_sum = t_read.spill([(24, "word(" + sum + ")")])
  let res_val = "(if wasm_bool(" + cond_gt + ") == word(0) { (word(" + sum + ") : Word[32]) } else { word(32768) })"
  let yes_arm = tx_walk(
    "flush_cap_p",
    tx_body(code[12], arm=1),
    tx_st(t_sum, []),
    tx_st(t_sum, ["word(32768)"]),
    3,
  )
  let no_arm = tx_walk(
    "flush_sum_p",
    tx_body(code[12], arm=2),
    tx_st(t_sum, []),
    tx_st(t_sum, ["word(" + sum + ")"]),
    3,
  )
  let eq_min = tf_tac(
    tm(res_val + " == word(" + new_h + ")"),
    seq([
      rw([gt_ok, @wasm.thm("wasm_bool"), thm("se_min")]),
      @tactics.thenl(
        @class.asm_cases_tac(tm("32768 < " + sum)),
        @list.List([
          seq([
            have("!(" + sum + " <= 32768)", @int.asm_arith_tac),
            arw([]),
            @tactics.conv_tac(@words.word_reduce_conv),
            rw([]),
          ]),
          seq([
            have(sum + " <= 32768", @int.asm_arith_tac),
            arw([]),
            @tactics.conv_tac(@words.word_reduce_conv),
            rw([]),
          ]),
        ]),
      ),
    ]),
  )
  let br_p = tx_rewrite(
    tx_branch_val(
      code[12],
      "wasm_bool(" + cond_gt + ")",
      pref4,
      yes_arm,
      no_arm,
      tx_st(t_sum, pref4 + [res_val]),
    ),
    [eq_min],
  )
  let p_sum = tx_walk(
    "flush_cmp",
    code[7:12].to_owned(),
    r56.exit_(),
    br_p.entry(),
    2,
    rws=[@equal.gsym(@words.thm("WORD_ADD"))],
  )
  let raw_params1 = [
    word("p"),
    word("word(65792)"),
    word("p"),
    "word_sub((word(33024) : Word[32]),word_sub((word(" +
    new_h +
    ") : Word[32]),word(" +
    r_len +
    ")))",
    word("word(" + new_h + ")"),
  ]
  let p_cp1_args = tx_rewrite(
    tx_walk(
      "flush_cp1_args",
      code[13:18].to_owned(),
      br_p.exit_(),
      tx_st(t_cp1, raw_params1),
      2,
    ),
    [
      ts_infer(at("enc_sub", [new_h, r_len]), facts),
      ts_infer(at("enc_sub", ["33024", keep]), facts),
    ],
  )
  // Copy 1: [p, 65792, p, 33024 - keep, new_h]
  // Frame out hist (20), raw (21), drained (23), waiting (24), spare (25)
  let t_mid = { ..t_cp1, fields: t_cp1.fields.copy() }
  t_mid.fields[13] = new_spare
  let cp1_extra = [
    "pts(val(" + word("p") + ")+256+LENGTH(" + tv_parts[7] + "),take(" + drop_h + "," + tv_parts[8] + "))",
    "pts(val(" + word("p") + ")+65792+" + new_h + ",drop(" + new_h + "," + tv_parts[13] + "))",
  ]
  let cp1_frame = ts_cell(t_cp1.frame([20, 21, 23, 24, 25]), cp1_extra)
  let cp1_call = tf_call(
    "copy",
    (params1 + ["take(" + new_h + "," + tv_parts[13] + ")", new_hist]).map(tm) + [cp1_frame],
    tm(values(t_cp1.registers())),
  )
  let sw_len = ts_infer(at("se_slide_window_length", [tv_parts[8], tv_parts[9]]), facts)
  let sw_slice = ts_infer(at("se_slide_window_slice", [tv_parts[8], tv_parts[9]]), facts)
  let need1 = facts + [
    sw_len,
    sw_slice,
    ts_take(tv_parts[13], new_h, facts),
    ts_split(tv_parts[13], "val(" + word("p") + ")+65792", new_h, facts),
    ts_split(tv_parts[8], "val(" + word("p") + ")+256+LENGTH(" + tv_parts[7] + ")", drop_h, facts),
    ts_take(tv_parts[8], drop_h, facts),
    ts_infer(at("enc_dest", [word("p"), "65792"]), facts),
    ts_infer(at("enc_dest", [word("p"), src1_off]), facts),
    ts_infer(at("zval", [new_h]), facts),
  ]
  let cp1_rules = [
    @lists.thm("LENGTH"),
    @arith.thm("ADD_CLAUSES"),
    ts_num("val(" + word("p") + ")+256+LENGTH(" + tv_parts[7] + ")+" + drop_h + " == val(" + word("p") + ")+" + src1_off, facts),
    ts_num("val(" + word("p") + ")+" + src1_off + "+LENGTH(drop(" + drop_h + "," + tv_parts[8] + ")) == val(" + word("p") + ")+33024", facts + [at("length_drop", [tv_parts[8], drop_h])]),
    ts_arith(h_len + "-" + drop_h + "+" + r_len + " == " + new_h, facts),
  ]
  let cp1 = ts_call(
    x,
    2,
    cp1_call,
    tx_st(t_cp1, params1),
    tx_st(t_mid, []),
    params1,
    need1,
    ts_copy_pre(cp1_rules),
    tp_cells(cp1_rules),
  )
  // Copy 2: [p, 33024 - new_h, p, 65792, new_h]
  let dst2_off = "(33024-" + new_h + ")"
  let params2 = [
    word("p"),
    word("word(" + dst2_off + ")"),
    word("p"),
    word("word(65792)"),
    word("word(" + new_h + ")"),
  ]
  let raw_params2 = [
    word("p"),
    "word_sub((word(33024) : Word[32]),word(" + new_h + "))",
    word("p"),
    word("word(65792)"),
    word("word(" + new_h + ")"),
  ]
  let p_cp2_args = tx_rewrite(
    tx_walk(
      "flush_cp2_args",
      code[19:26].to_owned(),
      cp1.exit_(),
      tx_st(t_mid, raw_params2),
      2,
    ),
    [ts_infer(at("enc_sub", ["33024", new_h]), facts)],
  )
  let t_slid = { ..t_mid, fields: t_mid.fields.copy() }
  t_slid.fields[7] = new_pad
  t_slid.fields[8] = new_hist
  let cp2_extra = [
    "pts(val(" + word("p") + ")+256," + new_pad + ")",
    "pts(val(" + word("p") + ")+65792+" + new_h + ",drop(" + new_h + "," + tv_parts[13] + "))",
  ]
  let cp2_frame = ts_cell(t_mid.frame([19, 20, 23, 24, 25]), cp2_extra)
  let old_dst2 = "APPEND(drop(32768-" + new_h + "," + tv_parts[7] + ")," + tv_parts[8] + ")"
  let cp2_call = tf_call(
    "copy",
    (params2 + [old_dst2, new_hist]).map(tm) + [cp2_frame],
    tm(values(t_mid.registers())),
  )
  let cp2_off1 = ts_num("256+(32768-" + new_h + ") == " + dst2_off, facts)
  let cp2_off2 = ts_num(
    dst2_off +
    "+(LENGTH(" +
    tv_parts[7] +
    ")-(32768-" +
    new_h +
    ")) == 256+LENGTH(" +
    tv_parts[7] +
    ")",
    facts,
  )
  let need2 = facts + [
    sw_len,
    ts_take(tv_parts[7], "32768-" + new_h, facts),
    ts_split(tv_parts[7], "val(" + word("p") + ")+256", "32768-" + new_h, facts),
    ts_arith("LENGTH(" + old_dst2 + ") == " + new_h, facts),
    ts_infer(at("enc_dest", [word("p"), "65792"]), facts),
    ts_infer(at("enc_dest", [word("p"), dst2_off]), facts),
    ts_infer(at("zval", [new_h]), facts),
    cp2_off1,
    cp2_off2,
  ]
  let cp2_rules = [
    @lists.thm("LENGTH"),
    @arith.thm("ADD_CLAUSES"),
    cp2_off1,
    cp2_off2,
  ]
  // Note: t_mid has LENGTH(hist) in cell 14 (offset 56), while t_slid has LENGTH(new_hist) in cell 14!
  // So after Copy 2, before write(56, new_h), cell 14 is STILL word(h_len), while pad/hist are new_pad/new_hist.
  // Let's keep cell 14 explicitly in the frame until write(56, new_h)!
  let mid2_mem = ts_cell(t_slid.frame([14]), [put_cell(56, "word(" + h_len + ")")])
  let mid2_st = tf_st([], tm(values(t_mid.registers())), mid2_mem)
  let cp2_enter = seq([
    @tactics.repeat_tac(@tactics.conj_tac),
    g => {
      if @logic.head_name(g.1) == "star" {
        tp_cells(cp2_rules, finish=[cp2_off1, cp2_off2])(g)
      } else {
        seq([arw([]), @int.asm_arith_tac])(g)
      }
    },
  ])
  let cp2 = ts_call(
    x,
    2,
    cp2_call,
    tx_st(t_mid, params2),
    mid2_st,
    params2,
    need2,
    cp2_enter,
    tp_cells(cp2_rules, finish=[cp2_off1, cp2_off2]),
  )
  // write(56, new_h)
  let w56_params = [word("p"), word("word(56)"), word("word(" + new_h + ")")]
  let w56_call = tf_call(
    "write",
    (w56_params + [word("word(" + h_len + ")")]).map(tm) + [t_slid.frame([14])],
    tm(values(t_mid.registers())),
  )
  let w56 = tx_placed(
    w56_call.switch_view(
      tf_st(w56_params, tm(values(t_mid.registers())), mid2_mem),
      tx_st(t_slid, []),
      tc_before(w56_params),
      seq([
        gen,
        @logic.beta_goal(),
        rw([thm("st"), @lists.thm("APPEND")]),
        strip,
        arw([thm("se_contents"), sw_len]),
        @logic.beta_goal(),
        @tactics.first_x_assum(h => {
          if @logic.head_name(@kernel.concl(h)) == "star" {
            seq([@tactics.mp_tac(h), rw(se_stars())])
          } else {
            @tactics.no_tac
          }
        }),
      ]),
    ),
    2,
    x,
  )
  let p_w56 = tx_walk(
    "flush_w56",
    code[27:30].to_owned(),
    mid2_st,
    w56.entry(),
    2,
  )
  // write(60, 0)
  let t_done = { ..t_slid, fields: t_slid.fields.copy() }
  t_done.fields[9] = ti_nil
  t_done.fields[10] = new_free
  let w60_params = [word("p"), word("word(60)"), word(z)]
  let w60_call = tf_call(
    "write",
    (w60_params + [word("word(" + r_len + ")")]).map(tm) + [t_slid.frame([15])],
    tm(values(t_slid.registers())),
  )
  let w60 = tx_placed(
    w60_call.switch_view(
      tx_st(t_slid, w60_params),
      tx_st(t_done, []),
      tf_pre(w60_params),
      seq([
        gen,
        @logic.beta_goal(),
        rw([thm("st"), @lists.thm("APPEND")]),
        strip,
        arw([thm("se_contents")]),
        @logic.beta_goal(),
        tp_cells([@lists.thm("LENGTH"), @arith.thm("ADD_CLAUSES")]),
      ]),
    ),
    2,
    x,
  )
  let p_w60 = tx_walk(
    "flush_w60",
    code[31:34].to_owned(),
    w56.exit_(),
    w60.entry(),
    2,
  )
  ignore(ph4)
  let full = g56
    .then_(r56)
    .then_(p_sum)
    .then_(br_p)
    .then_(p_cp1_args)
    .then_(cp1)
    .then_(p_cp2_args)
    .then_(cp2)
    .then_(p_w56)
    .then_(w56)
    .then_(p_w60)
    .then_(w60)
  (full, t_done)
}

///|
fn tx_only_nz(
  self : Piece,
  op : @kernel.Term,
  test_ : String,
  nz : @kernel.Thm,
) -> Piece raise {
  let pos = tm("!(\{word(test_)} == word(0))")
  let neg = tm("\{word(test_)} == word(0)")
  let op_args = parts(op)
  let ty = @kernel.rand(op_args[0])
  let other = @basics.dest_list(op_args[2]).to_array()
  let dead = impossible(parts(@kernel.concl(self.safe)), other)
  let da = parts(@kernel.concl(dead.safe))
  let pre_rule = @bool.ispecl(
    @list.List(da[:6].to_owned() + [self.entry()] + da[6:].to_owned()),
    thm("sl_pre_g"),
  )
  let pre_term = @bool.ispecl(
    @list.List(
      da[1:4].to_owned() +
      [da[5], self.entry(), da[6], @kernel.rand(@kernel.concl(dead.term))],
    ),
    thm("sl_term_pre"),
  )
  let need = @basics.dest_conj(@basics.dest_imp(@kernel.concl(pre_rule)).0).0
  let point = @bool.undisch(
    tf_tac(
      @bool.mk_imp(neg, need),
      seq([@tactics.disch_tac, @tactics.mp_tac(nz), arw([])]),
    ),
  )
  let skip = Piece::{
    safe: @bool.mp(pre_rule, @bool.conj(point, dead.safe)),
    term: @bool.mp(pre_term, @bool.conj(point, dead.term)),
  }
  let y = self.block(ty)
  let n = skip.block(ty)
  let a = parts(@kernel.concl(y.safe))
  let args = a[:5].to_owned() +
    parts(a[5]) +
    [tm(word(test_))] +
    op_args +
    [a[7], a[8]]
  let cond = @bool.ispecl(@list.List(args), thm("sl_if_st_g"))
  let safe = @bool.mp(
    cond,
    @bool.conj(@bool.disch(pos, y.safe), @bool.disch(neg, n.safe)),
  )
  let term = @logic.if_term(@bool.disch(pos, y.term), @bool.disch(neg, n.term))
  let reduce = @simp.pure_rewrite_rule(ths([@lists.thm("APPEND")]))
  { safe: reduce(safe), term: reduce(term), }
}

///|
fn tx_flush_arm(
  x : Tick,
  head : Piece,
  test_ : String,
  ph4 : @kernel.Thm,
) -> @tactics.Tactic raise {
  let loop_ = tx_code()
  let code = tx_body(loop_[13])
  let t = ti_first()
  let r_len = ts_len(9)
  let r60 = ts_read(x, t, 15, "word(" + r_len + ")", 1, [])
  let g60 = tx_walk("flush_pos", code[:2].to_owned(), tx_st(t, []), r60.entry(), 1)
  let t_read = t.spill([(21, "word(" + r_len + ")")])
  let tee = tx_walk(
    "flush_tee",
    [code[3]],
    r60.exit_(),
    tx_st(t_read, ["word(" + r_len + ")"]),
    1,
  )
  let head_pos = g60.then_(r60).then_(tee)
  let finish_return = (
    tag : String,
    after_slide : Piece,
    u_base : Turn,
    raw_nil : @kernel.Thm,
    page_ok : @kernel.Thm,
  ) => {
    let u = { ..u_base, ph: "1" }
    let regs = u_base.registers()
    let lc = tm(values(regs))
    let w12_params = [word("p"), word("word(12)"), word("word(1)")]
    let w12_call = tf_call(
      "write",
      (w12_params + [word("word(" + u_base.ph + ")")]).map(tm) + [u_base.frame([3])],
      lc,
    )
    let post_ex = seq([
      @tactics.assume_tac(ph4),
      @tactics.assume_tac(arith("(1 == 1 || 1 == 4) && (4 == 1 || 4 == 4)")),
    ])
    let w12 = tx_placed(
      w12_call.switch_view(
        tx_st(u_base, w12_params),
        tf_st([], lc, tm(u.contents())),
        tf_pre(w12_params),
        tf_post(extra=post_ex),
      ),
      1,
      x,
    )
    let p_w12 = tx_walk(
      "flush_set_run_" + tag,
      code[5:8].to_owned(),
      after_slide.exit_(),
      w12.entry(),
      1,
    )
    let fl_reply = "(if (phase : Num) == 1 && (action : Num) == 2 && (4 == 4 || 1 == 4) { (flushes : Num)+1 } else { (flushes : Num) })"
    let page_norm = @simp.rewrite_rule(ths([x.cond[0], raw_nil]))(page_ok)
    let reply = seq([
      rw([x.cond[0], raw_nil]),
      rw([x.lim[0], x.lim[1], page_norm]),
      @tactics.mp_tac(x.lim[2]),
      @tactics.mp_tac(x.lim[3]),
      rw([ph4, arith("!(4 == 1) && !(4 == 2) && !(4 == 3)")]),
      @int.arith_tac,
    ])
    let rep = tx_report_fl(
      x,
      u,
      regs,
      4,
      code[9:].to_owned(),
      1,
      fl_reply,
      reply,
      tag="_" + tag,
    )
    after_slide.then_(p_w12).then_(w12).then_(rep)
  }
  tx_cases("0 < " + r_len, (nonempty, h_pos) => {
    let nil = x.cond[0]
    let drained = @bool.mp(x.page[14], nil)
    let fl = t.page_args()[8]
    let fl_simp = "(if (phase : Num) == 1 && (action : Num) == 2 { (flushes : Num)+1 } else { (flushes : Num) })"
    let fl_reply = "(if (phase : Num) == 1 && (action : Num) == 2 && (4 == 4 || 1 == 4) { (flushes : Num)+1 } else { (flushes : Num) })"
    let fl_eq = tf_tac(
      tm(fl + " == " + fl_reply),
      rw([ph4, arith("!(4 == 1)")]),
    )
    let (mid_piece, u_base, raw_nil, page_ok) = if nonempty {
      let (slid, t_done) = tx_flush_slide(x, ph4, h_pos, t_read, tx_body(code[4]))
      let r_nz = tf_tac(
        tm("!((word(" + r_len + ") : Word[32]) == word(0))"),
        seq([
          @tactics.disch_then(same => {
            let num = @equal.ap_term(tm("(val : (Word[32]) -> Num)"), same)
            seq([
              tx_assume([x.page[6], h_pos]),
              tp_use(at("zval", [r_len])),
              @tactics.mp_tac(num),
              arw([]),
              @tactics.conv_tac(@words.word_reduce_conv),
              @int.asm_arith_tac,
            ])
          }),
        ]),
      )
      let chosen = tx_only_nz(slid, code[4], "word(" + r_len + ")", r_nz)
      let u1 = { ..t_done, ph: "1" }
      let sw_len = ts_infer(
        at("se_slide_window_length", [tv_parts[8], tv_parts[9]]),
        [x.page[5], x.page[6]],
      )
      let sum = "(" + ts_len(8) + "+" + r_len + ")"
      let new_h = "se_min(" + sum + ",32768)"
      let min_le = at("se_min_le", [sum, "32768"])
      let new_h_lo = tf_tac(
        tm(ts_len(8) + " <= " + new_h),
        seq([
          tx_assume([x.page[5], x.page[6]]),
          rw([thm("se_min")]),
          @class.cond_cases_tac,
          @int.asm_arith_tac,
        ]),
      )
      let pad_len = ts_take(
        tv_parts[7],
        "32768-" + new_h,
        [x.page[5], new_h_lo] + se_fields(min_le)[:2].to_owned(),
      )
      let p_ok = tf_tac(
        tm(u1.page_fl(fl_reply)),
        seq([
          @simp.pure_rewrite_tac(ths([@equal.sym(fl_eq), thm("se_page")])),
          @tactics.mp_tac(x.lim[5]),
          tx_assume(se_fields(min_le)[:2].to_owned()),
          rw([
            thm("se_page"),
            ph4,
            nil,
            drained,
            sw_len,
            pad_len,
            @lists.thm("LENGTH"),
            @lists.thm("LENGTH_APPEND"),
            thm("length_drop"),
            arith("!(1 == 2) && !(1 == 3) && !(1 == 4) && !(4 == 1) && 1 <= 1 && 1 <= 4 && 0 < 8 && 0 < EXP(2,0)"),
          ]),
          @tactics.disch_tac,
          @logic.split_conjs(),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.first(
            @list.List([
              @logic.solve(arw([])),
              @logic.solve(@int.asm_arith_tac),
              @logic.solve(seq([strip, arw([])])),
              seq([
                @tactics.disch_then(valid => {
                  @tactics.first_assum(h => @tactics.assume_tac(@bool.mp(h, valid)))
                }),
                arw([]),
                @tactics.match_mp_tac(
                  at(
                    "se_flushing_finish",
                    se_cfg +
                    [
                      u1.accepted(),
                      u1.delivered(),
                      ti_nil,
                      fl_simp,
                      tv_parts[8],
                      tv_parts[9],
                    ],
                  ),
                ),
                arw([]),
              ]),
            ]),
          ),
        ]),
      )
      (head_pos.then_(chosen), t_done, @kernel.refl(tm(ti_nil)), p_ok)
    } else {
      let r0 = tf_tac(
        tm(tv_parts[9] + " == NIL"),
        seq([
          rw([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))]),
          tx_assume([h_pos]),
          @int.asm_arith_tac,
        ]),
      )
      let len0 = tf_tac(tm(r_len + " == 0"), seq([tx_assume([h_pos]), @int.asm_arith_tac]))
      let t_read0 = t.spill([(21, z)])
      let skip = tx_walk("flush_skip", [], tx_st(t_read0, []), tx_st(t_read0, []), 2).only(
        code[4],
        z,
        false,
      )
      let u1 = { ..t_read0, ph: "1" }
      let slide_nil = ts_infer(at("se_slide_window_nil", [tv_parts[8]]), [x.page[5]])
      let p_ok = tf_tac(
        tm(u1.page_fl(fl_reply)),
        seq([
          @simp.pure_rewrite_tac(ths([@equal.sym(fl_eq), thm("se_page")])),
          @tactics.mp_tac(x.lim[5]),
          rw([
            thm("se_page"),
            ph4,
            nil,
            drained,
            r0,
            arith("!(1 == 2) && !(1 == 3) && !(1 == 4) && !(4 == 1) && 1 <= 1 && 1 <= 4"),
          ]),
          @tactics.disch_tac,
          @logic.split_conjs(),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.first(
            @list.List([
              @logic.solve(arw([])),
              @logic.solve(@int.asm_arith_tac),
              @logic.solve(seq([strip, arw([])])),
              seq([
                @tactics.disch_then(valid => {
                  @tactics.first_assum(h => @tactics.assume_tac(@bool.mp(h, valid)))
                }),
                @tactics.mp_tac(thm("se_flushing_finish")),
                @tactics.disch_then(h => {
                  @tactics.mp_tac(
                    @bool.ispecl(
                      @list.List(
                        (se_cfg + [u1.accepted(), u1.delivered(), ti_nil, fl_simp, tv_parts[8], ti_nil]).map(tm),
                      ),
                      h,
                    ),
                  )
                }),
                arw([slide_nil]),
              ]),
            ]),
          ),
        ]),
      )
      (tx_rewrite(head_pos, [len0]).then_(skip), t_read0, r0, p_ok)
    }
    let tag = if nonempty { "slide" } else { "empty" }
    let body = finish_return(tag, mid_piece, u_base, raw_nil, page_ok)
    let set = tx_cond(test_, true, rw([ph4]))
    tx_decide(1, x, tx_rewrite(head, [set]).then_(body.only(loop_[13], "word(1)", true)))
  })
}

///|
fn tx_flush(x : Tick) -> @tactics.Tactic raise {
  let loop_ = tx_code()
  let t = ti_first()
  let test_ = word("word(" + ti_phase + ")") + " == word(4)"
  let head = tx_walk(
    "flush_phase",
    loop_[10:13].to_owned(),
    tx_st(t, []),
    tx_st(t, ["wasm_bool(" + test_ + ")"]),
    0,
  )
  tx_cases(ti_phase + " == 4", (flushing, h) => {
    if flushing {
      return tx_flush_arm(x, head, test_, h)
    }
    let eq = tf_tac(
      tm("!(" + test_ + ")"),
      seq([
        @tactics.disch_then(same => {
          let num = @equal.ap_term(tm("(val : (Word[32]) -> Num)"), same)
          seq([
            tx_assume([h, x.page[3]]),
            tp_use(at("zval", [ti_phase])),
            @tactics.mp_tac(num),
            arw([]),
            @tactics.conv_tac(@words.word_reduce_conv),
            @int.asm_arith_tac,
          ])
        }),
      ]),
    )
    let arm = tx_next(2, t, 1, x.cond + [h], x.lim)
    let set = tx_cond(test_, false, rw([eq]))
    tx_decide(1, x, tx_rewrite(head, [set]).then_(arm.only(loop_[13], z, false)))
  })
}
