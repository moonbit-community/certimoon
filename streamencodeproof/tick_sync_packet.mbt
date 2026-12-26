// Uniform packet theorem for SyncFlush (emit with last == 2), covering
// empty buffered blocks (all modes) and nonempty blocks (Store/Fast/Standard).

///|
fn sync_foot(after : Bool) -> Array[String] {
  let wait = if after { "APPEND((pkt : \{bs}),unused)" } else { tp_pkt }
  let c = if after { z } else { "word(" + tp_c + ")" }
  let r = if after { z } else { "word(" + tp_r + ")" }
  let n = if after { "LENGTH((pkt : \{bs}))" } else { "0" }
  let x = if after { "newix" } else { tp_ix }
  let y = if after { "neww" } else { tp_w }
  let bytes = if after { "other" } else { tick_ws }
  let vals = [
    if after { "word(4)" } else { "word(1)" },
    z,
    "se_sum(fmt," + buf_seen + ")",
    "word(LENGTH(" + buf_seen + "))",
    "word(32768)",
    c,
    r,
    "word(" + tp_len + ")",
    "word(" + raw_size + ")",
    "word(" + n + ")",
  ]
  [12, 20, 36, 40, 44, 48, 52, 56, 60, 68].mapi((i, k) => put_cell(k, vals[i])) +
  [
    "pts(val(" + history_span + ")," + tp_head + ")",
    "pts(val(" + raw_span + ")," + raw_data + ")",
    "pts(val(" + output_span + ")," + wait + ")",
  ] +
  [x, y, c, r].mapi((i, v) => {
    "pts(" +
    tp_loc +
    (if i == 0 { "" } else { "+" + (4 * i).to_string() }) +
    ",serialise_i32(" +
    v +
    "))"
  }) +
  ["pts(" + tp_loc + "+16," + bytes + ")"]
}

///|
fn sync_bare_goal(mode : Int32, empty : Bool) -> String {
  let m = if mode < 0 { "mode" } else { mode.to_string() }
  let ctx = mod_vars +
    "∀ rp : " +
    @logic.sassn +
    ", ∀ labs : List[" +
    @logic.sassn +
    "], " +
    (if mode < 0 { "∀ mode : Num, " } else { "" }) +
    "∀ fmt : Num, " +
    tick_bind(tp_old)
  let args = ["p", "word(fmt)", "word(" + m + ")", "word(2)"]
  let ram = "(gs : List[Value]) => (ms : Num) => (h : " +
    heap +
    ") => val(p)+98656 <= ms && (" +
    region(sync_foot(false)) +
    ")(gs,ms,h)"
  let before = "st(" + values(args) + ",regs," + ram + ")"
  let sync_new = [
    "(pkt : " + bs + ")",
    word("newix"),
    word("neww"),
    "(unused : " + bs + ")",
    "(other : " + bs + ")",
  ]
  let payload_claim = "(if xs == NIL { pkt == sync_marker(carry,rembits) } else { " +
    "∃ piece : " + bs + ", ∃ yy : Num, ∃ ss : Num, " +
    "se_event(" + m + ",hist,xs,carry,rembits,piece,yy,ss,false) && ss < 8 && yy < EXP(2,ss) && " +
    "pkt == APPEND(piece,sync_marker(yy,ss)) })"
  let after = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : " +
    heap +
    ") => vs == NIL && lc == regs && (" +
    tick_bind(sync_new, q="∃ ") +
    payload_claim +
    " && LENGTH(pkt)+LENGTH(unused) == 32800 && LENGTH(other) == LENGTH(private0) && (" +
    region(sync_foot(true)) +
    ")(gs,ms,h))"
  let amount = if mode < 0 {
    "se_required(mode)"
  } else {
    ["98656", "295264", "459104"][mode]
  }
  let reqs = [
    "se_natives(inst,fs)",
    "val(" + word("p") + ")+" + amount + " <= 4294967296",
    amount + " <= 98608+LENGTH(" + tick_ws + ")",
    "LENGTH(" + tp_pad + ")+" + tp_len + " == 32768",
    raw_size + " <= 32768",
    "LENGTH(" + tp_pkt + ") == 32800",
    tp_r + " < 8",
    tp_c + " < EXP(2," + tp_r + ")",
  ]
  if mode < 0 {
    reqs.push("mode <= 2")
    reqs.push("fmt <= 2")
    reqs.push("(mode == 0 → " + tp_c + " == 0 && " + tp_r + " == 0)")
  } else {
    if mode == 0 && !empty {
      reqs.push(tp_c + " == 0")
      reqs.push(tp_r + " == 0")
    }
    if empty {
      reqs.push(raw_size + " == 0")
    } else {
      reqs.push("0 < " + raw_size)
    }
  }
  ctx +
  reqs.join(" && ") +
  " → sl_total_g(se_spec(inst),fs,tabs,inst,rp," +
  before +
  ",[Call(28)]," +
  after +
  ",labs,2000000000000)"
}

///|
fn sync_apply_contract(f : Contract, known : Map[String, String]) -> Piece raise {
  let spec = @simp.pure_rewrite_rule(ths(f.open_()))(
    thm("se_" + f.name + "_member"),
  )
  let args = f.vars.mapi((i, v) => {
    let key = v.split(":").to_array()[0].trim().to_owned()
    let actual = known.get(key).unwrap_or(f.terms()[i])
    if v.has_suffix(" : Word[32]") {
      word(actual)
    } else {
      actual
    }
  })
  let rp = tm("(rp : " + @logic.sassn + ")")
  let labs = tm("(labs : List[" + @logic.sassn + "])")
  let p = se_spec_at(spec, [inst] + args)
  let a = parts(@kernel.concl(p))
  let vs = "(NIL : List[Value])"
  let rule = @bool.ispecl(
    @list.List(
      [tm("se_spec(" + inst + ")")] +
      mod_args.map(tm) +
      [rp, tm("28"), a[2], a[3], tm(vs), tm(tp_l), labs],
    ),
    thm("sl_call_g"),
  )
  let cost = @bool.undisch(
    at("se_" + f.name + "_call_term", mod_args + args + [vs, tp_l]),
  )
  let mono = @bool.ispecl(
    @list.List(parts(@kernel.concl(cost)) + [tm("2000000000000")]),
    thm("enc_term_mono"),
  )
  let bound = @bool.mp(
    @bool.mp(
      mono,
      @tactics.prove(@basics.dest_imp(@kernel.concl(mono)).0, @int.arith_tac),
    ),
    cost,
  )
  { safe: normal(@bool.mp(rule, p)), term: normal(bound) }
}

///|
fn sync_connect_empty() -> @kernel.Thm raise {
  let f = sync_empty_contract()
  let extra = [
    put_cell(20, z),
    put_cell(36, "se_sum(fmt," + buf_seen + ")"),
    put_cell(40, "word(LENGTH(" + buf_seen + "))"),
    put_cell(44, "word(32768)"),
    "pts(val(" + history_span + ")," + tp_head + ")",
    "pts(val(" + raw_span + ")," + raw_data + ")",
    "pts(val(" + output_span + ")+32792," + tp_rem + ")",
    "pts(" + tp_loc + ",serialise_i32(" + tp_ix + "))",
    "pts(" + tp_loc + "+4,serialise_i32(" + tp_w + "))",
    "pts(" + tp_loc + "+16," + tick_ws + ")",
  ]
  let known : Map[String, String] = {
    "p": word("p"),
    "format": "word(fmt)",
    "mode": "word(mode)",
    "c0": "word(" + tp_c + ")",
    "r0": "word(" + tp_r + ")",
    "pending0": z,
    "hlen": tp_len,
    "buf": emit_buf,
    "carry": tp_c,
    "rembits": tp_r,
    "fp": region(extra),
  }
  let call = sync_apply_contract(f, known)
  let l = @lists.thm
  let before = seq([
    gen,
    rw([thm("st")]),
    @logic.beta_goal(),
    strip,
    se_witness([values(["p", "word(fmt)", "word(mode)", "word(2)"])]),
    arw([l("APPEND"), l("LENGTH_APPEND")]),
    @tactics.repeat_tac(@tactics.conj_tac),
    @tactics.first(@list.List([@logic.solve(@int.asm_arith_tac), tp_cells([])])),
  ])
  let post = seq([
    gen,
    @logic.beta_goal(),
    rw([l("APPEND")]),
    strip,
    arw([]),
    have(raw_data + " == NIL", seq([
      rw([@equal.gsym(l("LENGTH_EQ_NIL"))]),
      arw([]),
    ])),
    se_witness([
      "sync_marker(" + tp_c + "," + tp_r + ")",
      tp_ix,
      tp_w,
      "APPEND(drop(LENGTH(sync_marker(" + tp_c + "," + tp_r + "))," + emit_buf + ")," + tp_rem + ")",
      tick_ws,
    ]),
    @tactics.mp_tac(@bool.conjunct2(at("sync_marker_length", [tp_c, tp_r]))),
    @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
    have(
      "val(" +
      word("p") +
      ")+65792+LENGTH(sync_marker(" +
      tp_c +
      "," +
      tp_r +
      "))+(32792-LENGTH(sync_marker(" +
      tp_c +
      "," +
      tp_r +
      "))) == val(" +
      word("p") +
      ")+98584",
      @int.asm_arith_tac,
    ),
    @tactics.repeat_tac(@tactics.conj_tac),
    @tactics.first(
      @list.List([
        @logic.solve(arw([])),
        @logic.solve(seq([arw([l("LENGTH_APPEND"), thm("length_drop")]), @int.asm_arith_tac])),
        tp_cells([l("LENGTH")]),
      ]),
    ),
  ])
  let check = seq([
    @tactics.match_mp_tac(thm("sl_conseq_g")),
    @tactics.exists_tac(call.entry()),
    @tactics.exists_tac(call.exit_()),
    @tactics.exists_tac(tm("(labs : List[" + @logic.sassn + "])")),
    @tactics.thenl(
      @tactics.repeat_tac(@tactics.conj_tac),
      @list.List([
        before,
        @tactics.first_assum(h => @tactics.accept_tac(@bool.prove_hyp(h, call.safe))),
        post,
        @tactics.refl_tac,
        seq([strip, arw([])]),
      ]),
    ),
  ])
  let cost = seq([
    @tactics.match_mp_tac(thm("sl_term_pre")),
    @tactics.exists_tac(call.entry()),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        before,
        @tactics.first_assum(h => @tactics.accept_tac(@bool.prove_hyp(h, call.term))),
      ]),
    ),
  ])
  let goal = sync_bare_goal(-1, true)
    .replace_all(
      old="LENGTH((xs : \{bs})) <= 32768",
      new="LENGTH((xs : \{bs})) == 0",
    )
  lemma(
    "se_call_emit_sync_empty",
    goal,
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      have("val(" + word("p") + ")+98656 <= 4294967296", seq([
        have(
          "98656 <= se_required((mode : Num))",
          seq([
            rw([thm("se_required")]),
            @tactics.repeat_tac(seq([@class.cond_cases_tac, rw([])])),
            @int.arith_tac,
          ]),
        ),
        @int.asm_arith_tac,
      ])),
      seq(
        [256, 33024, 65792, 98592, 98600, 98604].map(k => {
          tp_use(at("enc_dest", [word("p"), k.to_string()]))
        }),
      ),
      tick_run(
        at("se_pop_bytes", [tp_pkt, "32792"]),
        @int.asm_arith_tac,
        se_open([emit_buf, tp_rem], h => {
          seq([
            @tactics.strip_assume_tac(h),
            rw([thm("sl_total_g")]),
            @tactics.thenl(@tactics.conj_tac, @list.List([check, cost])),
          ])
        }),
      ),
    ]),
    kind="theorem",
  )
}

///|
fn sync_connect_mode(mode : Int32) -> @kernel.Thm raise {
  let f = sync_block_contract(mode)
  let e : Emission = { mode, format: 0, last: false, committed: false }
  let extra = [
    put_cell(20, z),
    put_cell(36, "se_sum(fmt," + buf_seen + ")"),
    put_cell(40, "word(LENGTH(" + buf_seen + "))"),
    "pts(val(" + output_span + ")+32792," + tp_rem + ")",
    "pts(val(" + history_span + ")," + (if mode == 0 { tp_head } else { tp_pad }) + ")",
  ]
  if mode == 0 {
    extra.push("pts(" + tp_loc + "+16," + tick_ws + ")")
  } else {
    let off = if mode == 1 { "196672" } else { "360512" }
    extra.push("pts(" + tp_loc + "+24," + tick_gap + ")")
    extra.push("pts(" + tp_loc + "+" + off + "," + tick_extra + ")")
  }
  let known : Map[String, String] = {
    "p": word("p"),
    "format": "word(fmt)",
    "xs": raw_data,
    "c0": "word(" + tp_c + ")",
    "r0": "word(" + tp_r + ")",
    "pending0": z,
    "idx": "val(" + tp_ix + ")",
    "nw": "val(" + tp_w + ")",
    "hlen": tp_len,
    "m0": tp_ix,
    "m1": tp_w,
    "fp": region(extra),
  }
  let call = sync_apply_contract(f, known)
  let l = @lists.thm
  let a = @arith.thm
  let before = seq([
    gen,
    rw([thm("st")]),
    @logic.beta_goal(),
    strip,
    se_witness([values(["p", "word(fmt)", "word(" + mode.to_string() + ")", "word(2)"])]),
    arw([l("APPEND"), l("LENGTH_APPEND")]),
    @tactics.repeat_tac(@tactics.conj_tac),
    @tactics.first(@list.List([@logic.solve(@int.asm_arith_tac), tp_cells([])])),
  ])
  let stored = mode == 0
  let one = if stored { "store_block(0," + raw_data + ")" } else { active_packet }
  let hold = if stored { "0" } else { "(y : Num)" }
  let nb = if stored { "0" } else { "(s : Num)" }
  let pkt = "APPEND(" + one + ",sync_marker(" + hold + "," + nb + "))"
  let n = e.nbytes()
  let index = if stored {
    "word(val(" + tp_ix + ")+" + raw_size + ")"
  } else {
    "word_add(" + tp_ix + ",word(" + raw_size + "))"
  }
  let written = if stored {
    "word(val(" + tp_w + ")+" + n + ")"
  } else {
    "word_add(" + tp_w + ",word(" + n + "))"
  }
  let work = if stored { tick_ws } else { e.work_bytes(true) }
  let flags = arith(
    "!(0 == 1) && !(0 == 2) && !(1 == 0) && !(1 == 2) && !(2 == 0) && !(2 == 1) && 0 < 8 && 0 < EXP(2,0)",
  )
  let capacity = if stored {
    @tactics.all_tac
  } else {
    let plan = if mode == 1 { "enc_plan_bound" } else { "enc_std_plan_bound" }
    let how = if mode == 1 { active_ts } else { e.rate() }
    let arg = [
      active_hist,
      raw_data,
      "(NIL : " + bs + ")",
      tp_c,
      tp_r,
      "false",
      how,
      active_packet,
      "(y : Num)",
      "(s : Num)",
    ]
    let info = @simp.rewrite_rule(ths([l("LENGTH"), a("ADD_CLAUSES")]))(
      at(plan, arg),
    )
    let bound = at("se_pending_bound", [
      "false",
      tp_r,
      raw_size,
      e.rate(),
      "0",
    ])
    seq([tp_use(info, tac=arw([])), tp_use(bound)])
  }
  let post = seq([
    gen,
    @logic.beta_goal(),
    rw([l("APPEND")]),
    strip,
    arw([]),
    have("!(" + raw_data + " == NIL)", seq([
      rw([@equal.gsym(l("LENGTH_EQ_NIL"))]),
      @int.asm_arith_tac,
    ])),
    se_witness([
      pkt,
      word(index),
      word(written),
      "APPEND(drop(LENGTH(" + pkt + ")," + emit_buf + ")," + tp_rem + ")",
      work,
    ]),
    capacity,
    @tactics.mp_tac(
      @bool.conjunct2(
        at("sync_marker_length", [
          hold,
          if stored {
            "0"
          } else {
            "SND(fast_cost(false," + tp_r + "," + raw_size + "," + e.rate() + "))"
          },
        ]),
      ),
    ),
    @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
    have(
      "val(" +
      word("p") +
      ")+65792+(" +
      n +
      "+LENGTH(sync_marker(" +
      hold +
      "," +
      (if stored {
        "0"
      } else {
        "SND(fast_cost(false," + tp_r + "," + raw_size + "," + e.rate() + "))"
      }) +
      ")))+(32792-(" +
      n +
      "+LENGTH(sync_marker(" +
      hold +
      "," +
      (if stored {
        "0"
      } else {
        "SND(fast_cost(false," + tp_r + "," + raw_size + "," + e.rate() + "))"
      }) +
      ")))) == val(" +
      word("p") +
      ")+98584",
      @int.asm_arith_tac,
    ),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        seq([
          arw([]),
          se_witness([one, hold, nb]),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.first(
            @list.List([
              @logic.solve(arw([])),
              seq([
                rw([thm("se_event"), flags]),
                if stored {
                  arw([])
                } else {
                  seq([
                    se_witness([if mode == 1 { active_ts } else { e.rate() }]),
                    @tactics.first_assum(t => @tactics.accept_tac(t)),
                  ])
                },
              ]),
            ]),
          ),
        ]),
        seq([
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.first(
            @list.List([
              @logic.solve(
                seq([
                  arw([
                    l("LENGTH_APPEND"),
                    l("LENGTH"),
                    thm("store_block_length"),
                    thm("length_drop"),
                    thm("length_words_bytes"),
                    thm("serialise_i32_length"),
                  ]),
                  @int.asm_arith_tac,
                ]),
              ),
              tp_cells([@equal.gsym(@words.thm("WORD_ADD")), a("ADD_CLAUSES")]),
            ]),
          ),
        ]),
      ]),
    ),
  ])
  let check = seq([
    @tactics.match_mp_tac(thm("sl_conseq_g")),
    @tactics.exists_tac(call.entry()),
    @tactics.exists_tac(call.exit_()),
    @tactics.exists_tac(tm("(labs : List[" + @logic.sassn + "])")),
    @tactics.thenl(
      @tactics.repeat_tac(@tactics.conj_tac),
      @list.List([
        before,
        @tactics.first_assum(h => @tactics.accept_tac(@bool.prove_hyp(h, call.safe))),
        post,
        @tactics.refl_tac,
        seq([strip, arw([])]),
      ]),
    ),
  ])
  let cost = seq([
    @tactics.match_mp_tac(thm("sl_term_pre")),
    @tactics.exists_tac(call.entry()),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        before,
        @tactics.first_assum(h => @tactics.accept_tac(@bool.prove_hyp(h, call.term))),
      ]),
    ),
  ])
  let ok = seq([
    rw([thm("sl_total_g")]),
    @tactics.thenl(@tactics.conj_tac, @list.List([check, cost])),
  ])
  let ws = if mode == 0 {
    ok
  } else {
    tick_run(
      at("se_workspace_" + mode.to_string(), [tick_ws]),
      @int.asm_arith_tac,
      se_open(e.work_vars(), t => seq([@tactics.strip_assume_tac(t), ok])),
    )
  }
  lemma(
    "se_call_" + sync_block_tag(mode),
    sync_bare_goal(mode, false),
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      e.addresses(),
      tick_run(
        at("se_pop_bytes", [tp_pkt, "32792"]),
        @int.asm_arith_tac,
        se_open([emit_buf, tp_rem], h => seq([@tactics.strip_assume_tac(h), ws])),
      ),
    ]),
    kind="theorem",
  )
}

///|
fn tick_packet_sync() -> Unit raise {
  let empty = sync_connect_empty()
  let modes = [0, 1, 2].map(sync_connect_mode)
  let small = arith(
    "!(0 == 1) && !(0 == 2) && !(1 == 0) && !(1 == 2) && !(2 == 0) && !(2 == 1)",
  )
  let options = arith("∀ n : Num, n <= 2 → n == 0 || n == 1 || n == 2")
  let _ = lemma(
    "se_packet_sync",
    sync_bare_goal(-1, false),
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.thenl(
        @class.asm_cases_tac(tm(raw_size + " == 0")),
        @list.List([
          seq([@tactics.match_mp_tac(empty), arw([])]),
          seq([
            have("0 < " + raw_size, @int.asm_arith_tac),
            tp_use(@bool.ispec(tm(se_cfg[1]), options), tac=arw([])),
            @logic.subst_vars(),
            rw([small]),
            @tactics.rule_assum_tac(
              @simp.rewrite_rule(ths([thm("se_required"), small])),
            ),
            @logic.split_conjs(),
            @tactics.first(
              @list.List(
                modes.map(t => {
                  @tactics.match_mp_tac(@simp.rewrite_rule(ths([small]))(t))
                }),
              ),
            ),
            arw([]),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}
