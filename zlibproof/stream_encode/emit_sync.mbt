// SyncFlush emission contracts (last == 2): one mode-independent empty
// contract (pos == 0) plus Store, Fast and Standard contracts for
// nonempty buffered blocks (0 < pos <= 32768).

///|
fn sync_tail_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let w = @words.thm
  let n = "(n : Num)"
  let r = "(r : Num)"
  let c = "(c : Num)"
  let p = word("p")
  let buf = emit_buf
  let pkt = "(packet : \{bs})"
  def("se_sync_pad", "se_sync_pad(\{r}) == (if 5 < r { 2 } else { 1 })")
  let pad = "se_sync_pad(\{r})"
  let _ = lemma(
    "se_le16_small",
    "∀ c : Num, c < 256 → store_le16(c) == [(word(c) : Word[8]), word(0)]",
    seq([
      gen,
      @tactics.disch_tac,
      rw([thm("store_le16")]),
      @simp.asm_simp_tac(ths([a("MOD_LT"), a("DIV_LT")])),
    ]),
  )
  let _ = lemma(
    "se_le16_const",
    "store_le16(0) == [(word(0) : Word[8]), word(0)] && store_le16(65535) == [(word(255) : Word[8]), word(255)]",
    seq([
      rw([thm("store_le16")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
    ]),
  )
  let _ = lemma(
    "se_carry_lt_256",
    "∀ r : Num, ∀ c : Num, r < 8 && c < EXP(2,r) → c < 256",
    seq([
      strip,
      have(
        "EXP(2,\{r}) <= 128",
        seq([
          @tactics.mp_tac(
            @bool.ispecl(@list.List([tm("2"), tm(r), tm("7")]), a("LE_EXP")),
          ),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          @int.asm_arith_tac,
        ]),
      ),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "se_sync_select",
    "∀ r : Num, r < 8 → (if wasm_bool(word_igt((word(r) : Word[32]),word(5))) == word(0) { (word(1) : Word[32]) } else { word(2) }) == word(\{pad})",
    seq([
      strip,
      tp_use(at("enc_std_small", [r])),
      tp_use(at("enc_std_small", ["5"])),
      arw([
        w("WORD_IGT"),
        @int.thm("INT_GT"),
        @int.thm("INT_OF_NUM_LT"),
        @wasm.thm("wasm_bool"),
        thm("se_sync_pad"),
      ]),
      @class.asm_cases_tac(tm("5 < \{r}")),
      arw([]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
    ]),
  )
  let _ = lemma(
    "se_sync_endpos",
    "∀ n : Num, ∀ c : Num, ∀ r : Num, n <= 32774 → " +
    "word_sub(word_add(word(\{pad}),word_add(word(n),(word(65792) : Word[32]))),word(65788)) == word(n+LENGTH(sync_marker(c,r))) && " +
    "n+LENGTH(sync_marker(c,r)) == n+\{pad}+4",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      rw([
        thm("se_sync_pad"),
        thm("sync_marker_length"),
        @equal.gsym(w("WORD_ADD")),
      ]),
      @tactics.thenl(
        @class.asm_cases_tac(tm("5 < \{r}")),
        @list.List([
          seq([
            arw([]),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                seq([
                  tp_use(at("enc_sub", ["2+(n+65792)", "65788"])),
                  arw([]),
                  @tactics.ap_term_tac,
                  @int.asm_arith_tac,
                ]),
                @int.asm_arith_tac,
              ]),
            ),
          ]),
          seq([
            arw([]),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                seq([
                  tp_use(at("enc_sub", ["1+(n+65792)", "65788"])),
                  arw([]),
                  @tactics.ap_term_tac,
                  @int.asm_arith_tac,
                ]),
                @int.asm_arith_tac,
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )
  let off0 = "word_add(word(n),word(65792))"
  let off1 = "word_add(word(\{pad}),\{off0})"
  let off2 = "word_add(\{off1},word(2))"
  let adr = "val(\{p})+98592 <= 4294967296"
  let ptr = (index : String) => {
    seq([
      @tactics.mp_tac(at("enc_dest", [p, index])),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
      ),
    ])
  }
  let _ = lemma(
    "se_sync_addrs",
    "∀ p : Word[32], ∀ n : Num, ∀ r : Num, n <= 32774 && \{adr} → " +
    "val(word_add(p,\{off0})) == val(\{output_span})+n && " +
    "val(word_add(p,\{off1})) == val(\{output_span})+n+\{pad} && " +
    "val(word_add(p,\{off2})) == val(\{output_span})+n+\{pad}+2",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      rw([thm("se_sync_pad")]),
      @tactics.thenl(
        @class.asm_cases_tac(tm("5 < \{r}")),
        @list.List([
          seq([
            arw([@equal.gsym(w("WORD_ADD"))]),
            ptr("65792"),
            ptr("n+65792"),
            ptr("2+(n+65792)"),
            ptr("2+(n+65792)+2"),
            arw([]),
            @int.asm_arith_tac,
          ]),
          seq([
            arw([@equal.gsym(w("WORD_ADD"))]),
            ptr("65792"),
            ptr("n+65792"),
            ptr("1+(n+65792)"),
            ptr("1+(n+65792)+2"),
            arw([]),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )
  let split_take = (k : String, src : String) => {
    seq([
      @tactics.mp_tac(at("bulk_join", [src, k])),
      @tactics.disch_then(t => {
        @tactics.conv_tac(@equal.land_conv(@equal.rand_conv(_ => @equal.sym(t))))
      }),
    ])
  }
  let _ = lemma(
    "se_sync_open",
    "∀ p : Word[32], ∀ n : Num, ∀ buf : \{bs}, ∀ packet : \{bs}, " +
    "LENGTH(buf) == 32792 && LENGTH(packet) == n && n <= 32774 && \{adr} → " +
    "enc_out(\{output_span},buf,packet) == star(pts(val(\{output_span}),packet)," +
    "star(pts(val(word_add(p,\{off0})),take(2,drop(n,buf))),pts(val(\{output_span})+n+2,drop(n+2,buf)))) && " +
    "LENGTH(take(2,drop(n,buf))) == 2",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      apply_fact("se_sync_addrs", [p, n, "0"]),
      have(
        "LENGTH(take(2,drop(\{n},\{buf}))) == 2",
        seq([
          @tactics.match_mp_tac(thm("length_take")),
          rw([thm("length_drop")]),
          @int.asm_arith_tac,
        ]),
      ),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            arw([thm("enc_out")]),
            @tactics.mp_tac(at("bulk_join", ["drop(\{n},\{buf})", "2"])),
            @tactics.disch_then(t => {
              @tactics.conv_tac(
                @equal.land_conv(
                  @equal.rand_conv(@equal.rand_conv(_ => @equal.sym(t))),
                ),
              )
            }),
            arw([thm("pts_split"), thm("enc_drop")]),
          ]),
          arw([]),
        ]),
      ),
    ]),
  )
  let mid_zero = "(if 5 < \{r} { take(2,drop(n+2,buf)) } else { CONS(word(0),take(1,drop(n+2,buf))) })"
  let mid_ff = "take(2,drop(n+\{pad}+2,buf))"
  let carry_bytes = "(if 5 < \{r} { [(word(c) : Word[8]), word(0)] } else { [(word(c) : Word[8])] })"
  let _ = lemma(
    "se_sync_mid",
    "∀ p : Word[32], ∀ n : Num, ∀ buf : \{bs}, ∀ c : Num, ∀ r : Num, " +
    "LENGTH(buf) == 32792 && n <= 32774 && r < 8 && c < EXP(2,r) && \{adr} → " +
    "star(pts(val(word_add(p,\{off0})),store_le16(val((word(c) : Word[32])))),pts(val(\{output_span})+n+2,drop(n+2,buf))) == " +
    "star(pts(val(\{output_span})+n,\{carry_bytes}),star(pts(val(word_add(p,\{off1})),\{mid_zero})," +
    "star(pts(val(word_add(p,\{off2})),\{mid_ff}),pts(val(\{output_span})+n+\{pad}+4,drop(n+\{pad}+4,buf))))) && " +
    "LENGTH(\{mid_zero}) == 2 && LENGTH(\{mid_ff}) == 2",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      apply_fact("se_sync_addrs", [p, n, r]),
      apply_fact("se_carry_lt_256", [r, c]),
      have("val((word(\{c}) : Word[32])) == \{c}", seq([
        @tactics.match_mp_tac(thm("zval")),
        @int.asm_arith_tac,
      ])),
      have(
        "store_le16(val((word(\{c}) : Word[32]))) == [(word(\{c}) : Word[8]), word(0)]",
        seq([arw([]), @tactics.match_mp_tac(thm("se_le16_small")), arw([])]),
      ),
      arw([]),
      rw([thm("se_sync_pad")]),
      @tactics.thenl(
        @class.asm_cases_tac(tm("5 < \{r}")),
        @list.List([
          seq([
            arw([]),
            @tactics.thenl(
              @tactics.repeat_tac(@tactics.conj_tac),
              @list.List([
                seq([
                  @tactics.thenl(
                    @tactics.subgoal_then(
                      tm("drop(\{n}+2,\{buf}) == APPEND(take(2,drop(\{n}+2,\{buf})),APPEND(take(2,drop(\{n}+2+2,\{buf})),drop(\{n}+2+4,\{buf})))"),
                      h => {
                        @tactics.conv_tac(
                          @equal.land_conv(
                            @equal.rand_conv(@equal.rand_conv(@simp.rewr_conv(h))),
                          ),
                        )
                      },
                    ),
                    @list.List([
                      seq([
                        @tactics.mp_tac(at("bulk_join", ["drop(\{n}+2,\{buf})", "2"])),
                        @tactics.mp_tac(at("bulk_join", ["drop(\{n}+2+2,\{buf})", "2"])),
                        rw([thm("enc_drop"), arith("∀ x : Num, x+2+2+2 == x+2+4")]),
                        @tactics.disch_then(t1 => {
                          @tactics.disch_then(t2 => rw([t1, t2]))
                        }),
                      ]),
                      @tactics.all_tac,
                    ]),
                  ),
                  have(
                    "LENGTH(take(2,drop(\{n}+2,\{buf}))) == 2 && LENGTH(take(2,drop(\{n}+2+2,\{buf}))) == 2",
                    seq([
                      @tactics.conj_tac,
                      @tactics.match_mp_tac(thm("length_take")),
                      rw([thm("length_drop")]),
                      @int.asm_arith_tac,
                    ]),
                  ),
                  arw([thm("pts_split"), a("ADD_ASSOC")] + se_stars()),
                  rw([@equal.gsym(a("ADD_ASSOC"))]),
                  @tactics.conv_tac(@calc_num.num_reduce_conv),
                  rw([a("ADD_ASSOC")] + se_stars()),
                ]),
                seq([
                  @tactics.match_mp_tac(thm("length_take")),
                  rw([thm("length_drop")]),
                  @int.asm_arith_tac,
                ]),
                seq([
                  @tactics.match_mp_tac(thm("length_take")),
                  rw([thm("length_drop")]),
                  @int.asm_arith_tac,
                ]),
              ]),
            ),
          ]),
          seq([
            arw([]),
            @tactics.thenl(
              @tactics.repeat_tac(@tactics.conj_tac),
              @list.List([
                seq([
                  have(
                    "[(word(\{c}) : Word[8]), word(0)] == APPEND([(word(\{c}) : Word[8])],[(word(0) : Word[8])])",
                    rw([l("APPEND")]),
                  ),
                  have(
                    "CONS((word(0) : Word[8]),take(1,drop(\{n}+2,\{buf}))) == APPEND([(word(0) : Word[8])],take(1,drop(\{n}+2,\{buf})))",
                    rw([l("APPEND")]),
                  ),
                  @tactics.thenl(
                    @tactics.subgoal_then(
                      tm("drop(\{n}+2,\{buf}) == APPEND(take(1,drop(\{n}+2,\{buf})),APPEND(take(2,drop(\{n}+1+2,\{buf})),drop(\{n}+1+4,\{buf})))"),
                      h => {
                        @tactics.conv_tac(
                          @equal.land_conv(
                            @equal.rand_conv(@equal.rand_conv(@simp.rewr_conv(h))),
                          ),
                        )
                      },
                    ),
                    @list.List([
                      seq([
                        @tactics.mp_tac(at("bulk_join", ["drop(\{n}+2,\{buf})", "1"])),
                        @tactics.mp_tac(at("bulk_join", ["drop(\{n}+1+2,\{buf})", "2"])),
                        rw([
                          thm("enc_drop"),
                          arith("∀ x : Num, x+2+1 == x+1+2 && x+1+2+2 == x+1+4"),
                        ]),
                        @tactics.disch_then(t1 => {
                          @tactics.disch_then(t2 => rw([t1, t2]))
                        }),
                      ]),
                      @tactics.all_tac,
                    ]),
                  ),
                  have(
                    "LENGTH(take(1,drop(\{n}+2,\{buf}))) == 1 && LENGTH(take(2,drop(\{n}+1+2,\{buf}))) == 2",
                    seq([
                      @tactics.conj_tac,
                      @tactics.match_mp_tac(thm("length_take")),
                      rw([thm("length_drop")]),
                      @int.asm_arith_tac,
                    ]),
                  ),
                  arw([thm("pts_split"), l("LENGTH"), a("ADD_ASSOC")] + se_stars()),
                  rw([@equal.gsym(a("ADD_ASSOC"))]),
                  @tactics.conv_tac(@calc_num.num_reduce_conv),
                  rw([a("ADD_ASSOC")] + se_stars()),
                ]),
                seq([
                  rw([l("LENGTH")]),
                  have(
                    "LENGTH(take(1,drop(\{n}+2,\{buf}))) == 1",
                    seq([
                      @tactics.match_mp_tac(thm("length_take")),
                      rw([thm("length_drop")]),
                      @int.asm_arith_tac,
                    ]),
                  ),
                  arw([]),
                  @int.arith_tac,
                ]),
                seq([
                  @tactics.match_mp_tac(thm("length_take")),
                  rw([thm("length_drop")]),
                  @int.asm_arith_tac,
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "se_sync_close",
    "∀ p : Word[32], ∀ n : Num, ∀ buf : \{bs}, ∀ packet : \{bs}, ∀ c : Num, ∀ r : Num, " +
    "LENGTH(buf) == 32792 && LENGTH(packet) == n && n <= 32774 && \{adr} → " +
    "star(pts(val(\{output_span}),packet),star(pts(val(\{output_span})+n,\{carry_bytes})," +
    "star(pts(val(word_add(p,\{off1})),store_le16(val((word(0) : Word[32]))))," +
    "star(pts(val(word_add(p,\{off2})),store_le16(val((word(65535) : Word[32]))))," +
    "pts(val(\{output_span})+n+\{pad}+4,drop(n+\{pad}+4,buf)))))) == " +
    "enc_out(\{output_span},buf,APPEND(packet,sync_marker(c,r)))",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      apply_fact("se_sync_addrs", [p, n, r]),
      have(
        "val((word(0) : Word[32])) == 0 && val((word(65535) : Word[32])) == 65535",
        seq([@tactics.conv_tac(@words.word_reduce_conv), rw([])]),
      ),
      arw([
        thm("se_le16_const"),
        thm("enc_out"),
        thm("sync_marker"),
        l("LENGTH_APPEND"),
        thm("pts_split"),
      ]),
      rw([thm("se_sync_pad")]),
      @class.asm_cases_tac(tm("5 < \{r}")),
      have(
        "[(word(0) : Word[8]), word(0), word(255), word(255)] == APPEND([(word(0) : Word[8]), word(0)],[(word(255) : Word[8]), word(255)])",
        rw([l("APPEND")]),
      ),
      arw([thm("pts_split"), l("LENGTH"), a("ADD_ASSOC")] + se_stars()),
      rw([@equal.gsym(a("ADD_ASSOC"))]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([a("ADD_ASSOC")] + se_stars()),
      @logic.show_goal("se_sync_close"),
    ]),
  )
  ignore(split_take)
  ignore(pkt)
}

///|
/// Execute the 60-op SyncFlush tail (code[19]'s then arm): write the
/// 5- or 6-byte sync marker after `packet`, zero carry words, set
/// pending_end and phase = 4, and return.
fn emit_sync_tail(
  ctx : Calls,
  tag : String,
  body : @kernel.Term,
  lc : Array[String],
  cells : Array[String],
  keep : (Array[String]) -> String,
  ops : Array[@kernel.Term],
  n : String,
  packet : String,
  hold : String,
  nb : String,
  slots : (Int32, Int32, Int32, Int32, Int32, Int32, Int32, Int32, Int32),
  extra_bounds : @tactics.Tactic,
) -> Piece raise {
  // slots = (c48, r52, end68, ph12, w98600, w98604, out_slot, c48_old_idx, r52_old_idx)
  let (s48, s52, s68, s12, s98600, s98604, s_out, _, _) = slots
  let c48_old = if slots.7 == 0 { "c0" } else { "c0" }
  let r52_old = if slots.8 == 0 { "r0" } else { "r0" }
  let n_plus = (s : String) => if n == "0" { s } else { "\{n}+\{s}" }
  let out_at_n = if n == "0" {
    "val(\{output_span})"
  } else {
    "val(\{output_span})+\{n}"
  }
  let pad = "se_sync_pad(\{nb})"
  let off0 = "word_add(word(\{n}),word(65792))"
  let off1 = "word_add(word(\{pad}),\{off0})"
  let off2 = "word_add(\{off1},word(2))"
  let start = tm("st((NIL : List[Value]),\{values(lc)},\{keep(cells)})")
  let read_slot = (slot : Int32, off : Int32, v : String) => {
    let fr = cells.copy()
    ignore(fr.remove(slot))
    ctx
    .call(body, "read", [word("p"), word("word(\{off})"), word(v), keep(fr)], lc)
    .frame_norm()
  }
  let r_hold = read_slot(s98600, 98600, "word(\{hold})")
  let g_hold = scalar_piece(
    tag + "_r_hold",
    body,
    start,
    ops[:2].to_owned(),
    r_hold.entry(),
    rws=[thm("st")],
  )
  lc[10] = "word(\{hold})"
  let r_nb = read_slot(s98604, 98604, "word(\{nb})")
  let g_nb = scalar_piece(
    tag + "_r_nb",
    body,
    r_hold.exit_(),
    ops[3:6].to_owned(),
    r_nb.entry(),
    rws=[thm("st")],
  )
  lc[11] = "word(\{nb})"
  // Open enc_out into packet + 2-byte slot at off0 + rest
  let cells1 = cells.copy()
  cells1[s_out] = "pts(val(\{output_span}),\{packet})"
  let idx_b0 = cells1.length()
  cells1.push("pts(val(word_add(p,\{off0})),take(2,drop(\{n},\{emit_buf})))")
  cells1.push("pts(val(\{output_span})+\{n_plus("2")},drop(\{n_plus("2")},\{emit_buf}))")
  let open_buf = seq([
    extra_bounds,
    @tactics.mp_tac(at("se_sync_open", [word("p"), n, emit_buf, packet])),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([
        seq([arw([thm("store_block_length"), @lists.thm("LENGTH")]), @int.asm_arith_tac]),
        @tactics.disch_then(h => {
          @tactics.first_x_assum(t => {
            if @logic.head_name(@kernel.concl(t)) != "star" {
              return @tactics.no_tac
            }
            seq([
              @tactics.mp_tac(t),
              arw([@bool.conjunct1(h), @arith.thm("ADD_CLAUSES")] + se_stars()),
              rw(se_stars()),
            ])
          })
        }),
      ]),
    ),
  ])
  lc[12] = off0
  let fr1 = cells1.copy()
  ignore(fr1.remove(idx_b0))
  let w1 = ctx
    .call(
      body,
      "write16",
      [
        word("p"),
        word(off0),
        word("word(\{hold})"),
        "take(2,drop(\{n},\{emit_buf}))",
        keep(fr1),
      ],
      lc,
    )
    .frame_norm()
  let norm_sync = @simp.rewrite_rule(
    ths([
      @arith.thm("ADD_CLAUSES"),
      @lists.thm("APPEND"),
      @lists.thm("LENGTH"),
      arith("!(5 < 0)"),
    ]),
  )
  let star_bridge = (eq : @kernel.Thm, rest : String) => {
    let lhs = @equal.lhs(@kernel.concl(eq))
    let r = @kernel.mk_comb(
      @kernel.mk_comb(tm(rest), tm("(gs : List[Value])")),
      tm("(ms : Num)"),
    )
    let mid = @basics.list_mk_icomb("star", @list.List([lhs, r]))
    let prop = @kernel.mk_comb(mid, tm("(h : \{heap})"))
    seq([
      @tactics.subgoal_then(
        prop,
        m => seq([
          @tactics.mp_tac(@simp.pure_rewrite_rule(ths([eq]))(m)),
          @logic.beta_goal(),
          arw(se_stars()),
          rw(se_stars()),
        ]),
      ),
      @tactics.first_x_assum(t => {
        if @logic.head_name(@kernel.concl(t)) != "star" {
          return @tactics.no_tac
        }
        @tactics.mp_tac(t)
      }),
      @logic.beta_goal(),
      arw(se_stars()),
      rw(se_stars()),
    ])
  }
  let prep1 = scalar_piece(
    tag + "_w1",
    body,
    r_nb.exit_(),
    ops[7:14].to_owned(),
    w1.entry(),
    rws=[thm("st"), @lists.thm("LENGTH")],
    vcs=[
      seq([
        extra_bounds,
        @tactics.mp_tac(at("se_sync_open", [word("p"), n, emit_buf, packet])),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            seq([arw([thm("store_block_length"), @lists.thm("LENGTH")]), @int.asm_arith_tac]),
            @tactics.disch_then(h => {
              let h = norm_sync(h)
              seq([
                arw([@bool.conjunct2(h)]),
                @tactics.first_x_assum(t => {
                  if @logic.head_name(@kernel.concl(t)) != "star" {
                    return @tactics.no_tac
                  }
                  seq([
                    @tactics.mp_tac(t),
                    arw([@bool.conjunct1(h)] + se_stars()),
                    rw(se_stars()),
                  ])
                }),
              ])
            }),
          ]),
        ),
      ]),
    ],
  )
  // Regroup after w1 into carry_bytes + mid_zero (at off1) + mid_ff (at off2) + tail
  let carry_bytes = if nb == "0" {
    "[(word(\{hold}) : Word[8])]"
  } else {
    "(if 5 < \{nb} { [(word(\{hold}) : Word[8]), word(0)] } else { [(word(\{hold}) : Word[8])] })"
  }
  let mid_zero = if nb == "0" {
    "CONS(word(0),take(1,drop(\{n_plus("2")},\{emit_buf})))"
  } else {
    "(if 5 < \{nb} { take(2,drop(\{n_plus("2")},\{emit_buf})) } else { CONS(word(0),take(1,drop(\{n_plus("2")},\{emit_buf}))) })"
  }
  let mid_ff = "take(2,drop(\{n_plus(pad + "+2")},\{emit_buf}))"
  let cells2 = cells.copy()
  cells2[s_out] = "pts(val(\{output_span}),\{packet})"
  cells2.push("pts(\{out_at_n},\{carry_bytes})")
  let idx_z = cells2.length()
  cells2.push("pts(val(word_add(p,\{off1})),\{mid_zero})")
  let idx_f = cells2.length()
  cells2.push("pts(val(word_add(p,\{off2})),\{mid_ff})")
  cells2.push("pts(val(\{output_span})+\{n_plus(pad + "+4")},drop(\{n_plus(pad + "+4")},\{emit_buf}))")
  lc[8] = off1
  let fr2 = cells2.copy()
  ignore(fr2.remove(idx_z))
  let w2 = ctx
    .call(
      body,
      "write16",
      [word("p"), word(off1), word(z), mid_zero, keep(fr2)],
      lc,
    )
    .frame_norm()
  let fr_pkt = cells.copy()
  fr_pkt[s_out] = "pts(val(\{output_span}),\{packet})"
  let prep2 = scalar_piece(
    tag + "_w2",
    body,
    w1.exit_(),
    ops[15:26].to_owned(),
    w2.entry(),
    rws=[thm("st")],
    vcs=[
      seq([
        extra_bounds,
        apply_fact("se_sync_select", [nb]),
        @tactics.mp_tac(at("se_sync_mid", [word("p"), n, emit_buf, hold, nb])),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            seq([arw([thm("store_block_length"), @lists.thm("LENGTH")]), @int.asm_arith_tac]),
            @tactics.disch_then(h => {
              let hs = se_fields(norm_sync(h))
              seq([arw([hs[1]]), star_bridge(hs[0], region(fr_pkt))])
            }),
          ]),
        ),
      ]),
    ],
  )
  cells2[idx_z] = "pts(val(word_add(p,\{off1})),store_le16(val((word(0) : Word[32]))))"
  let fr3 = cells2.copy()
  ignore(fr3.remove(idx_f))
  let w3 = ctx
    .call(
      body,
      "write16",
      [word("p"), word(off2), word("word(65535)"), mid_ff, keep(fr3)],
      lc,
    )
    .frame_norm()
  let prep3 = scalar_piece(
    tag + "_w3",
    body,
    w2.exit_(),
    ops[27:32].to_owned(),
    w3.entry(),
    rws=[thm("st")],
    vcs=[
      seq([
        extra_bounds,
        @tactics.mp_tac(at("se_sync_mid", [word("p"), n, emit_buf, hold, nb])),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            seq([arw([thm("store_block_length"), @lists.thm("LENGTH")]), @int.asm_arith_tac]),
            @tactics.disch_then(h => {
              let hs = se_fields(norm_sync(h))
              arw([hs[2]] + se_stars())
            }),
          ]),
        ),
      ]),
    ],
  )
  // Re-close output buffer into enc_out(output_span, buf, APPEND(packet, sync_marker(hold, nb)))
  let out_pkt = if packet == "(NIL : \{bs})" {
    "sync_marker(\{hold},\{nb})"
  } else {
    "APPEND(\{packet},sync_marker(\{hold},\{nb}))"
  }
  let cells3 = cells.copy()
  cells3[s_out] = "enc_out(\{output_span},\{emit_buf},\{out_pkt})"
  let fr_no_out = cells.copy()
  ignore(fr_no_out.remove(s_out))
  let close_buf = scalar_piece(
    tag + "_close_buf",
    body,
    w3.exit_(),
    [],
    tm("st((NIL : List[Value]),\{values(lc)},\{keep(cells3)})"),
    rws=[thm("st")],
    vcs=[
      seq([
        extra_bounds,
        @tactics.mp_tac(
          at("se_sync_close", [word("p"), n, emit_buf, packet, hold, nb]),
        ),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            seq([arw([thm("store_block_length"), @lists.thm("LENGTH")]), @int.asm_arith_tac]),
            @tactics.disch_then(eq => {
              star_bridge(norm_sync(eq), region(fr_no_out))
            }),
          ]),
        ),
      ]),
    ],
  )
  let write_slot = (slot : Int32, off : Int32, v : String, old : String) => {
    let fr = cells3.copy()
    ignore(fr.remove(slot))
    cells3[slot] = put_cell(off, v)
    ctx
    .call(body, "write", [word("p"), word("word(\{off})"), word(v), word(old), keep(fr)], lc)
    .frame_norm()
  }
  let z0 = write_slot(s98600, 98600, z, "word(\{hold})")
  let p_z0 = scalar_piece(tag + "_z0", body, close_buf.exit_(), ops[33:36].to_owned(), z0.entry())
  let z1 = write_slot(s98604, 98604, z, "word(\{nb})")
  let p_z1 = scalar_piece(tag + "_z1", body, z0.exit_(), ops[37:40].to_owned(), z1.entry())
  let z2 = write_slot(s48, 48, z, c48_old)
  let p_z2 = scalar_piece(tag + "_z2", body, z1.exit_(), ops[41:44].to_owned(), z2.entry())
  let z3 = write_slot(s52, 52, z, r52_old)
  let p_z3 = scalar_piece(tag + "_z3", body, z2.exit_(), ops[45:48].to_owned(), z3.entry())
  let end_w = "word(\{n_plus("LENGTH(sync_marker(\{hold},\{nb}))")})"
  let w_end = write_slot(s68, 68, end_w, "pending0")
  let p_end = scalar_piece(
    tag + "_end",
    body,
    z3.exit_(),
    ops[49:54].to_owned(),
    w_end.entry(),
    vcs=[
      seq([
        extra_bounds,
        @tactics.mp_tac(at("se_sync_endpos", [n, hold, nb])),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            seq([arw([thm("store_block_length"), @lists.thm("LENGTH")]), @int.asm_arith_tac]),
            @tactics.disch_then(h => arw([@bool.conjunct1(norm_sync(h))] + se_stars())),
          ]),
        ),
      ]),
    ],
  )
  let w_ph = write_slot(s12, 12, "word(4)", "word(1)")
  let p_ph = scalar_piece(tag + "_ph", body, w_end.exit_(), ops[55:58].to_owned(), w_ph.entry())
  let a = parts(@basics.strip_forall(body).1)
  let nil_ex = @simp.pure_rewrite_rule(ths([@class.thm("ETA_AX")]))(
    @tactics.prove(
      tm("∃ y : List[Value], (NIL : List[Value]) == y"),
      seq([@tactics.exists_tac(tm("(NIL : List[Value])")), @tactics.refl_tac]),
    ),
  )
  let ret = scalar_piece(
    tag + "_ret",
    body,
    w_ph.exit_(),
    [ops[59]],
    dead_end(body, []).entry(),
    vcs=[
      @tactics.first(
        @list.List([
          @tactics.accept_tac(nil_ex),
          seq([
            early(),
            if tag == "emit_fast_sync" || tag == "emit_std_sync" {
              let m = if tag == "emit_fast_sync" { 1 } else { 2 }
              let e : Emission = { mode: m, format: 0, last: false, committed: true }
              seq(
                [early(), rw([])] +
                e.outputs().map(x => @tactics.exists_tac(tm("(" + x.0 + ")"))) +
                [
                  arw([@lists.thm("APPEND"), @lists.thm("LENGTH"), @arith.thm("ADD_CLAUSES")]),
                  @tactics.first_x_assum(t => {
                    if @logic.head_name(@kernel.concl(t)) != "star" {
                      return @tactics.no_tac
                    }
                    seq([@tactics.mp_tac(t), arw([thm("pts_split")] + se_stars()), rw(se_stars())])
                  }),
                ],
              )
            } else {
              arw([@lists.thm("APPEND"), @lists.thm("LENGTH"), @arith.thm("ADD_CLAUSES")] + se_stars())
            },
          ]),
        ]),
      ),
    ],
  )
  ignore(open_buf)
  ignore(a)
  g_hold
  .then_(r_hold)
  .then_(g_nb)
  .then_(r_nb)
  .then_(prep1)
  .then_(w1)
  .then_(prep2)
  .then_(w2)
  .then_(prep3)
  .then_(w3)
  .then_(close_buf)
  .then_(p_z0)
  .then_(z0)
  .then_(p_z1)
  .then_(z1)
  .then_(p_z2)
  .then_(z2)
  .then_(p_z3)
  .then_(z3)
  .then_(p_end)
  .then_(w_end)
  .then_(p_ph)
  .then_(w_ph)
  .then_(ret)
}

///|
fn sync_empty_contract() -> Contract {
  let req = [
    "LENGTH(\{emit_buf}) == 32792",
    "val(\{output_span})+32792 <= 4294967296",
    "val(\{word("p")})+98592 <= 4294967296",
    "(rembits : Num) < 8",
    "(carry : Num) < EXP(2,(rembits : Num))",
  ].join(" && ")
  let pre_cells = [
    put_cell(56, "word((hlen : Num))"),
    put_cell(60, z),
    put_cell(48, "c0"),
    put_cell(52, "r0"),
    put_cell(68, "pending0"),
    put_cell(12, "word(1)"),
    put_cell(98600, "word((carry : Num))"),
    put_cell(98604, "word((rembits : Num))"),
    "enc_out(\{output_span},\{emit_buf},(NIL : \{bs}))",
  ]
  let post_cells = [
    put_cell(56, "word((hlen : Num))"),
    put_cell(60, z),
    put_cell(48, z),
    put_cell(52, z),
    put_cell(68, "word(LENGTH(sync_marker((carry : Num),(rembits : Num))))"),
    put_cell(12, "word(4)"),
    put_cell(98600, z),
    put_cell(98604, z),
    "enc_out(\{output_span},\{emit_buf},sync_marker((carry : Num),(rembits : Num)))",
  ]
  exact_contract(
    28,
    ["p", "format", "mode", "c0", "r0", "pending0"],
    ["hlen : Num", "buf : " + bs, "carry : Num", "rembits : Num"],
    ["p", "format", "mode", "word(2)"],
    [],
    region(pre_cells),
    region(post_cells),
    req~,
    name="emit_sync_empty",
  )
}

///|
fn sync_empty_body(ctx : Calls) -> @kernel.Thm raise {
  let f = sync_empty_contract()
  let body = arbitrary_labels(tm(f.goal()))
  let lc = ["p", "format", "mode", "word(2)"] + Array::make(9, z)
  let code = ops(f)
  let req = [
    "LENGTH(\{emit_buf}) == 32792",
    "val(\{output_span})+32792 <= 4294967296",
    "val(\{word("p")})+98592 <= 4294967296",
    "(rembits : Num) < 8",
    "(carry : Num) < EXP(2,(rembits : Num))",
  ].join(" && ")
  let keep = (cs : Array[String]) => {
    "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{req}) && (\{region(cs)})(gs,ms,h)"
  }
  let cells = [
    put_cell(56, "word((hlen : Num))"),
    put_cell(60, z),
    put_cell(48, "c0"),
    put_cell(52, "r0"),
    put_cell(68, "pending0"),
    put_cell(12, "word(1)"),
    put_cell(98600, "word((carry : Num))"),
    put_cell(98604, "word((rembits : Num))"),
    "enc_out(\{output_span},\{emit_buf},(NIL : \{bs}))",
  ]
  let start = parts(@basics.strip_forall(body).1)[5]
  let ptr = ctx
    .call(body, "pointer", [word("p"), "true", keep(cells)], lc)
    .frame_norm()
  let load = scalar_piece("sync_empty_ptr", body, start, [code[0]], ptr.entry())
  lc[5] = "p"
  let r56 = {
    let fr = cells.copy()
    ignore(fr.remove(0))
    ctx
    .call(body, "read", [word("p"), word("word(56)"), word("word((hlen : Num))"), keep(fr)], lc)
    .frame_norm()
  }
  let p56 = scalar_piece("sync_empty_h", body, ptr.exit_(), code[2:5].to_owned(), r56.entry())
  lc[7] = "word((hlen : Num))"
  let r60 = {
    let fr = cells.copy()
    ignore(fr.remove(1))
    ctx
    .call(body, "read", [word("p"), word("word(60)"), word(z), keep(fr)], lc)
    .frame_norm()
  }
  let p60 = scalar_piece("sync_empty_pos", body, r56.exit_(), code[6:9].to_owned(), r60.entry())
  lc[9] = z
  let skip_enc = scalar_piece(
    "sync_empty_skip_enc",
    body,
    tm("st((NIL : List[Value]),\{values(lc)},\{keep(cells)})"),
    [],
    tm("st((NIL : List[Value]),\{values(lc)},\{keep(cells)})"),
    rws=[thm("st")],
  ).only(code[15], z, false)
  let g1 = scalar_piece(
    "sync_empty_g1",
    body,
    r60.exit_(),
    code[10:15].to_owned(),
    skip_enc.entry(),
    rws=[thm("st"), @wasm.thm("wasm_bool")],
    vcs=[reduce_test()],
  )
  let sync_ops = @basics.dest_list(parts(code[19])[1]).to_array()
  let sync_arm = emit_sync_tail(
    ctx,
    "emit_sync_empty",
    body,
    lc,
    cells,
    keep,
    sync_ops,
    "0",
    "(NIL : \{bs})",
    "(carry : Num)",
    "(rembits : Num)",
    (2, 3, 4, 5, 6, 7, 8, 0, 0),
    @tactics.all_tac,
  ).only(code[19], "word(1)", true)
  let g2 = scalar_piece(
    "sync_empty_g2",
    body,
    skip_enc.exit_(),
    code[16:19].to_owned(),
    sync_arm.entry(),
    rws=[thm("st"), @wasm.thm("wasm_bool")],
    vcs=[reduce_test()],
  )
  let tail = dead_end(body, code[20:].to_owned())
  let run = load
    .then_(ptr)
    .then_(p56)
    .then_(r56)
    .then_(p60)
    .then_(r60)
    .then_(g1)
    .then_(skip_enc)
    .then_(g2)
    .then_(sync_arm)
    .then_(tail)
  ctx.finish(f, restrict_labels(f, run))
}

///|
fn sync_block_emission(mode : Int32) -> Emission {
  // Represent a nonfinal block emission with sync marker (no history slide yet).
  { mode, format: 0, last: true, committed: false }
}

///|
fn sync_block_tag(mode : Int32) -> String {
  ["emit_store_sync", "emit_fast_sync", "emit_std_sync"][mode]
}

///|
fn sync_block_bounds(mode : Int32, committed : Bool) -> String {
  let e = sync_block_emission(mode)
  let ok = [
    "LENGTH(\{emit_buf}) == 32792",
    "val(\{output_span})+32792 <= 4294967296",
    "val(\{word("p")})+98592 <= 4294967296",
    "\{e.hsize()} <= 32768",
    "0 < \{raw_size}",
    "\{raw_size} <= 32768",
    "val(\{raw_span})+\{raw_size} <= 4294967296",
  ]
  if mode != 0 {
    let e0 : Emission = { mode, format: 0, last: false, committed }
    for x in e0.scratch(false) {
      ok.push("LENGTH(\{x.1}) == \{x.2}")
    }
    ok.push("(rembits : Num) < 8")
    ok.push("(carry : Num) < EXP(2,(rembits : Num))")
    ok.push("val(\{active_hp})+LENGTH(\{active_hist}) <= 4294967296")
    let space = if mode == 1 { 196672 } else { 360512 }
    ok.push("val(\{work_span})+\{space} <= 4294967296")
    for k in [8, 12] {
      ok.push(
        "val(word_add(\{word("p")},word(\{98592+k}))) == val(\{work_span})+\{k}",
      )
    }
    if committed {
      ok.push(e0.claim())
    }
  }
  ok.join(" && ")
}

///|
fn sync_block_header(mode : Int32, done : Bool) -> Array[String] {
  let e : Emission = { mode, format: 0, last: false, committed: done }
  let c_in = if mode == 0 { z } else { e.carry(0) }
  let r_in = if mode == 0 { z } else { e.carry(1) }
  let n = if mode == 0 { "(\{raw_size}+5)" } else { e.charge() }
  let hold = if mode == 0 { "0" } else { "(y : Num)" }
  let nb = if mode == 0 { "0" } else { "(s : Num)" }
  let ws = [
    "word(32768)",
    "word(\{e.hsize()})",
    "word(\{raw_size})",
    if done { z } else { "c0" },
    if done { z } else { "r0" },
    if done { "word(\{n}+LENGTH(sync_marker(\{hold},\{nb})))" } else { "pending0" },
    if done { "word(4)" } else { "word(1)" },
    if done { z } else { c_in },
    if done { z } else { r_in },
  ]
  [44, 56, 60, 48, 52, 68, 12, 98600, 98604].mapi((k, off) => {
    put_cell(off, ws[k])
  })
}

///|
fn sync_block_payload(mode : Int32, written : Bool, synced : Bool) -> Array[String] {
  let e : Emission = { mode, format: 0, last: false, committed: written }
  let hold = if mode == 0 { "0" } else { "(y : Num)" }
  let nb = if mode == 0 { "0" } else { "(s : Num)" }
  let pkt = if !written {
    "(NIL : \{bs})"
  } else {
    let base = if mode == 0 { "store_block(0,\{raw_data})" } else { active_packet }
    if synced { "APPEND(\{base},sync_marker(\{hold},\{nb}))" } else { base }
  }
  if mode == 0 {
    let it = if written { "(idx : Num)+\{raw_size}" } else { "(idx : Num)" }
    let nw = if written { "(nw : Num)+(\{raw_size}+5)" } else { "(nw : Num)" }
    return [
      "enc_out(\{output_span},\{emit_buf},\{pkt})",
      "pts(val(\{raw_span}),\{raw_data})",
      "pts(val(\{work_span}),serialise_i32((word(\{it}) : Word[32])))",
      "pts(val(\{work_span})+4,serialise_i32((word(\{nw}) : Word[32])))",
    ]
  }
  let v = (m : String, n : String) => {
    if written {
      "word_add(\{word(m)},word(\{n}))"
    } else {
      m
    }
  }
  let cnt = if mode == 1 { "word(LENGTH(\{active_ts}))" } else { "tcount" }
  let tag = if mode == 1 {
    "wasm_bool(fast_use_fixed((rembits : Num),\{raw_size},\{e.rate()}))"
  } else {
    "btag"
  }
  let control = [
    v("m0", raw_size),
    v("m1", e.charge()),
    if written { cnt } else { "m4" },
    if written { tag } else { "m5" },
  ]
  let cells = [
    "enc_out(\{output_span},\{emit_buf},\{pkt})",
    "pts(val(\{raw_span}),\{raw_data})",
  ]
  for k, off in [0, 4, 16, 20] {
    let address = "val(\{work_span})" + (if off == 0 { "" } else { "+\{off}" })
    cells.push("pts(\{address},serialise_i32(\{word(control[k])}))")
  }
  cells.push("pts(val(\{active_hp}),\{active_hist})")
  for (loc, name, _) in e.scratch(written) {
    cells.push("arr(val(word_add(\{work_span},word(\{loc}))),\{name})")
  }
  cells
}

///|
fn sync_block_contract(mode : Int32) -> Contract {
  let tag = sync_block_tag(mode)
  let params = ["p", "format", "word(\{mode})", "word(2)"]
  if mode == 0 {
    return exact_contract(
      28,
      ["p", "format", "c0", "r0", "pending0"],
      ["xs : " + bs, "hlen : Num", "buf : " + bs, "idx : Num", "nw : Num"],
      params,
      [],
      region(sync_block_header(0, false) + sync_block_payload(0, false, false)),
      region(sync_block_header(0, true) + sync_block_payload(0, true, true)),
      req=sync_block_bounds(0, false),
      name=tag,
    )
  }
  let ws = ["p", "format", "c0", "r0", "pending0", "m0", "m1", "m4", "m5"]
  let aux = [
    "xs : " + bs,
    "hist : " + bs,
    "buf : " + bs,
    "carry : Num",
    "rembits : Num",
    "tape0 : " + active_words,
    "heads0 : " + active_words,
  ]
  if mode == 2 {
    aux.push("links0 : " + active_words)
    aux.push("scratch0 : " + active_words)
  }
  let e : Emission = { mode, format: 0, last: false, committed: true }
  let f = exact_contract(
    28,
    ws,
    aux,
    params,
    [],
    region(sync_block_header(mode, false) + sync_block_payload(mode, false, false)),
    region(sync_block_header(mode, true) + sync_block_payload(mode, true, true)),
    req=sync_block_bounds(mode, false),
    name=tag,
  )
  let bind = e.outputs().map(x => "∃ \{x.0}, ").join("")
  let post = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "\{bind}(\{e.claim()}) && (\{f.post})(args,gs,ms,h)"
  { ..f, post }
}

///|
fn sync_block_body(ctx : Calls, mode : Int32) -> @kernel.Thm raise {
  let f = sync_block_contract(mode)
  let tag = sync_block_tag(mode)
  let body = arbitrary_labels(tm(f.goal()))
  let lc = ["p", "format", "word(\{mode})", "word(2)"] + Array::make(9, z)
  let code = ops(f)
  let e : Emission = { mode, format: 0, last: false, committed: false }
  let keep = (committed : Bool) => {
    (cs : Array[String]) => {
      "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{sync_block_bounds(mode,committed)}) && (\{region(cs)})(gs,ms,h)"
    }
  }
  let k0 = keep(false)
  let k1 = keep(true)
  let cells0 = sync_block_header(mode, false) + sync_block_payload(mode, false, false)
  let start = parts(@basics.strip_forall(body).1)[5]
  let ptr = ctx
    .call(body, "pointer", [word("p"), "true", k0(cells0)], lc)
    .frame_norm()
  let load = scalar_piece(tag + "_ptr", body, start, [code[0]], ptr.entry())
  lc[5] = "p"
  let r56 = {
    let fr = cells0.copy()
    ignore(fr.remove(1))
    ctx
    .call(body, "read", [word("p"), word("word(56)"), word("word(\{e.hsize()})"), k0(fr)], lc)
    .frame_norm()
  }
  let p56 = scalar_piece(tag + "_h", body, ptr.exit_(), code[2:5].to_owned(), r56.entry())
  lc[7] = "word(\{e.hsize()})"
  let r60 = {
    let fr = cells0.copy()
    ignore(fr.remove(2))
    ctx
    .call(body, "read", [word("p"), word("word(60)"), word("word(\{raw_size})"), k0(fr)], lc)
    .frame_norm()
  }
  let p60 = scalar_piece(tag + "_pos", body, r56.exit_(), code[6:9].to_owned(), r60.entry())
  lc[9] = "word(\{raw_size})"
  let cond_val = "word(\{raw_size})"
  let pos_contra = seq([
    arw([thm("st")]),
    strip,
    @tactics.first_x_assum(t => {
      if @kernel.concl(t) == tm("(word(\{raw_size}) : Word[32]) == word(0)") {
        @tactics.mp_tac(@equal.ap_term(tm("(val : (Word[32]) -> Num)"), t))
      } else {
        @tactics.no_tac
      }
    }),
    have(
      "val((word(\{raw_size}) : Word[32])) == \{raw_size}",
      seq([@tactics.match_mp_tac(thm("zval")), @int.asm_arith_tac]),
    ),
    arw([]),
    @tactics.conv_tac(@words.word_reduce_conv),
    @int.asm_arith_tac,
  ])
  let then_ops = @basics.dest_list(parts(code[15])[1]).to_array()
  let prefix_ = ["word_sub(\{raw_span},word(\{e.hsize()}))", lc[7], raw_span]
  let r44 = {
    let fr = cells0.copy()
    ignore(fr.remove(0))
    ctx
    .call(
      body,
      "read",
      [word("p"), word("word(44)"), word("word(32768)"), k0(fr)],
      lc,
      prefix=prefix_ + ["word(\{raw_size})", output_span],
    )
    .frame_norm()
  }
  let p44 = scalar_piece(
    tag + "_width",
    body,
    tm("st((NIL : List[Value]),\{values(lc)},\{k0(cells0)})"),
    then_ops[:15].to_owned(),
    r44.entry(),
    rws=[thm("st")],
  )
  let inside = p44.then_(r44)
  let e_done : Emission = { mode, format: 0, last: false, committed: true }
  let qty = if mode == 0 { emit_size } else { e_done.qty() }
  let cells1 = sync_block_header(mode, false)[:7].to_owned() +
    [
      put_cell(98600, if mode == 0 { z } else { e_done.carry(0) }),
      put_cell(98604, if mode == 0 { z } else { e_done.carry(1) }),
    ] +
    sync_block_payload(mode, true, false)
  let enc_if = if mode == 0 {
    let args = [
      output_span,
      emit_buf,
      "(NIL : " + bs + ")",
      work_span,
      prefix_[0],
      e.hsize(),
      raw_span,
      raw_data,
      "(idx : Num)",
      "0",
      "true",
      "(nw : Num)",
      k0(sync_block_header(0, false)),
    ]
    let block = ctx.call(body, "block_raw", args, lc).frame_norm()
    let setup = scalar_piece(
      tag + "_dispatch",
      body,
      r44.exit_(),
      then_ops[16:28].to_owned(),
      block.entry(),
      vcs=[
        seq([
          @tactics.conv_tac(@words.word_reduce_conv),
          rw([]),
          @int.asm_arith_tac,
        ]),
      ],
      rws=[
        @lists.thm("LENGTH"),
        @words.thm("WORD_ADD_0"),
        @arith.thm("SUB_0"),
        @wasm.thm("wasm_bool"),
        @tactics.prove(
          tm("(word_add(word(32768),word(24)) : Word[32]) == word(32792)"),
          @tactics.conv_tac(@words.word_reduce_conv),
        ),
      ],
    )
    let target = tm(se_point(lc, [emit_size], "true", k1(cells1)))
    let after = block.post_under(
      target,
      tm("true"),
      seq([
        rw(
          [@lists.thm("APPEND"), @lists.thm("LENGTH"), @arith.thm("ADD_CLAUSES")] +
          se_stars(),
        ),
        strip,
        have("\{raw_size}+5 <= LENGTH(\{emit_buf})", @int.asm_arith_tac),
        @tactics.first_x_assum(t => {
          if @logic.head_name(@kernel.concl(t)) == "star" {
            @tactics.mp_tac(t)
          } else {
            @tactics.no_tac
          }
        }),
        arw(se_stars()),
      ]),
    )
    let block = {
      ..after,
      safe: normal(
        @bool.prove_hyp(@tactics.prove(tm("true"), rw([])), after.safe),
      ),
    }
    let lc_after = lc.copy()
    lc_after[4] = emit_size
    let set4 = scalar_piece(
      tag + "_set4",
      body,
      block.exit_(),
      [then_ops[29]],
      tm(se_point(lc_after, [], "true", k1(cells1))),
    )
    inside
    .then_(setup)
    .then_(block)
    .then_(set4)
    .only(code[15], cond_val, true, contra=pos_contra)
  } else {
    let fr = sync_block_header(mode, false)[:7].to_owned()
    let args = [
      active_hp,
      active_hist,
      raw_span,
      raw_data,
      output_span,
      emit_buf,
      work_span,
      "false",
      "(NIL : " + bs + ")",
      "(carry : Num)",
      "(rembits : Num)",
      "(tape0 : " + active_words + ")",
      "(heads0 : " + active_words + ")",
      word("m0"),
      word("m1"),
      word("m4"),
      word("m5"),
      "true",
    ]
    if mode == 2 {
      args.push("(links0 : " + active_words + ")")
      args.push("(scratch0 : " + active_words + ")")
    }
    args.push(k0(fr))
    let block = ctx
      .call(
        body,
        if mode == 1 { "fast_block_raw" } else { "std_block_raw" },
        args,
        lc,
      )
      .frame_norm()
    let rws = [
      @lists.thm("LENGTH"),
      @words.thm("WORD_ADD_0"),
      @arith.thm("SUB_0"),
      @wasm.thm("wasm_bool"),
      @tactics.prove(
        tm("(word_add(word(32768),word(24)) : Word[32]) == word(32792)"),
        @tactics.conv_tac(@words.word_reduce_conv),
      ),
    ]
    let focus = seq([
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
      @tactics.first_x_assum(t => {
        if @logic.head_name(@kernel.concl(t)) == "star" {
          @tactics.mp_tac(t)
        } else {
          @tactics.no_tac
        }
      }),
      arw([thm("pts_split")] + se_stars()),
      rw(se_stars()),
      strip,
      arw([]),
      @int.asm_arith_tac,
    ])
    let setup = scalar_piece(
      tag + "_dispatch",
      body,
      r44.exit_(),
      then_ops[16:28].to_owned(),
      block.entry(),
      rws~,
      vcs=[focus],
    )
    let call_piece = inside.then_(setup).then_(block)
    let lc_after = lc.copy()
    lc_after[4] = qty
    let bind = e_done.outputs().map(x => "∃ \{x.0}, ").join("")
    let post_if = tm(
      "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
      "\{bind}(" +
      se_point(lc_after, [], "true", k1(cells1)) +
      ")(vs,lc,gs,ms,h)",
    )
    let step4 = scalar_piece(
      tag + "_set4",
      body,
      tm(se_point(lc, [qty], "true", k1(cells1))),
      [then_ops[29]],
      post_if,
      vcs=[
        seq(
          e_done.outputs().map(x => @tactics.exists_tac(tm("(" + x.0 + ")"))) +
          [
            arw([]),
            @tactics.first_x_assum(t => {
              if @logic.head_name(@kernel.concl(t)) == "star" {
                @tactics.mp_tac(t)
              } else {
                @tactics.no_tac
              }
            }),
            arw(se_stars()),
            rw(se_stars()),
          ],
        ),
      ],
    )
    let joined = e_done.join_block(call_piece, step4)
    joined.only(code[15], cond_val, true, contra=pos_contra)
  }
  let g1 = scalar_piece(
    tag + "_g1",
    body,
    r60.exit_(),
    code[10:15].to_owned(),
    enc_if.entry(),
    rws=[thm("st"), @wasm.thm("wasm_bool"), @words.thm("WORD_OR_0")],
    vcs=[reduce_test()],
  )
  let after_enc = load
    .then_(ptr)
    .then_(p56)
    .then_(r56)
    .then_(p60)
    .then_(r60)
    .then_(g1)
    .then_(enc_if)
  lc[4] = qty
  let n = if mode == 0 { "(\{raw_size}+5)" } else { e_done.charge() }
  let pkt = if mode == 0 { "store_block(0,\{raw_data})" } else { active_packet }
  let hold = if mode == 0 { "0" } else { "(y : Num)" }
  let nb = if mode == 0 { "0" } else { "(s : Num)" }
  let extra_bounds = if mode == 0 {
    have(
      "0 < 8 && 0 < EXP(2,0)",
      seq([@tactics.conv_tac(@calc_num.num_reduce_conv), @int.arith_tac]),
    )
  } else {
    let rate = if mode == 1 { active_ts } else { e_done.rate() }
    let rule = if mode == 1 { "enc_plan_bound" } else { "enc_std_plan_bound" }
    let plan_args = [
      active_hist,
      raw_data,
      "(NIL : " + bs + ")",
      "(carry : Num)",
      "(rembits : Num)",
      "false",
      rate,
      active_packet,
      "(y : Num)",
      "(s : Num)",
    ]
    let facts = @simp.rewrite_rule(
      ths([@lists.thm("LENGTH"), @arith.thm("ADD_CLAUSES")]),
    )(at(rule, plan_args))
    let cap = at("se_pending_bound", [
      "false",
      "(rembits : Num)",
      raw_size,
      e_done.rate(),
      "0",
    ])
    let use_ = (t : @kernel.Thm, ants : @tactics.Tactic) => {
      seq([
        @tactics.mp_tac(t),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            ants,
            @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
          ]),
        ),
      ])
    }
    seq([use_(facts, arw([])), use_(cap, @int.asm_arith_tac)])
  }
  let sync_ops = @basics.dest_list(parts(code[19])[1]).to_array()
  let sync_arm = emit_sync_tail(
    ctx,
    tag,
    body,
    lc.copy(),
    cells1,
    k1,
    sync_ops,
    n,
    pkt,
    hold,
    nb,
    (3, 4, 5, 6, 7, 8, 9, 0, 0),
    extra_bounds,
  ).only(code[19], "word(1)", true)
  let g2 = scalar_piece(
    tag + "_g2",
    body,
    tm(se_point(lc, [], "true", k1(cells1))),
    code[16:19].to_owned(),
    sync_arm.entry(),
    rws=[thm("st"), @wasm.thm("wasm_bool")],
    vcs=[reduce_test()],
  )
  let tail = dead_end(body, code[20:].to_owned())
  let suffix = g2.then_(sync_arm).then_(tail)
  let all = if mode == 0 {
    after_enc.then_(suffix)
  } else {
    e_done.join_after_if(after_enc, suffix)
  }
  ctx.finish(f, restrict_labels(f, all))
}
