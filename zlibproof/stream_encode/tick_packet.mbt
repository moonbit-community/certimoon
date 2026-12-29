// Combine each of the four possible effects of emit with the contiguous
// packet and scratch regions of a live state. The retained suffix after
// the trailer has never belonged to the block writer.

///|
let tp_pad : String = "(pad : " + bs + ")"

///|
let tp_pkt : String = "(pending : " + bs + ")"

///|
let tp_rem : String = "(surplus : " + bs + ")"

///|
let tp_len : String = "LENGTH(" + active_hist + ")"

///|
let tp_head : String = "APPEND(" + tp_pad + "," + active_hist + ")"

///|
let tp_r = "(rembits : Num)"

///|
let tp_c = "(carry : Num)"

///|
let tp_ix = "(ix : Word[32])"

///|
let tp_w = "(written : Word[32])"

///|
let tp_l = "(regs : List[Value])"

///|
let tp_fp : String = "(fp : " + rty + ")"

///|
let tp_loc : String = "val(" + work_span + ")"

///|
let tp_old : Array[String] = [
  word("p"),
  buf_seen,
  tp_pad,
  active_hist,
  raw_data,
  tp_pkt,
  tp_c,
  tp_r,
  tp_ix,
  tp_w,
  tick_ws,
  tp_l,
  tp_fp,
]

///|
let tp_new : Array[String] = [
  "(piece : " + bs + ")",
  "(yy : Num)",
  "(ss : Num)",
  word("newix"),
  word("neww"),
  "(unused : " + bs + ")",
  "(other : " + bs + ")",
]

///|
fn tick_bind(vars : Array[String], q~ : String = "∀ ") -> String {
  vars.map(x => q + x[1:x.length() - 1].to_owned() + ", ").join("")
}

///|
fn Emission::fmt_arg(e : Emission) -> String {
  if e.last && e.format >= 0 {
    e.format.to_string()
  } else {
    se_cfg[0]
  }
}

///|
fn Emission::post_size(e : Emission) -> String {
  if e.last {
    "LENGTH(APPEND(piece,se_trailer(" + e.fmt_arg() + ",seen)))"
  } else {
    "LENGTH(piece)"
  }
}

///|
fn Emission::foot(e : Emission, after : Bool) -> Array[String] {
  let fmt = e.fmt_arg()
  let tail = if e.last {
    "APPEND(piece,se_trailer(" + fmt + ",seen))"
  } else {
    "piece"
  }
  let wait = if after { "APPEND(" + tail + ",unused)" } else { tp_pkt }
  let carry = if after { "yy" } else { tp_c }
  let rem = if after { "ss" } else { tp_r }
  let c = "word(" + carry + ")"
  let r = "word(" + rem + ")"
  let nh = if after && !e.last { "32768" } else { tp_len }
  let room = if after { "0" } else { raw_size }
  let n = if after { e.post_size() } else { "0" }
  let x = if after { "newix" } else { tp_ix }
  let y = if after { "neww" } else { tp_w }
  let bytes = if after { "other" } else { tick_ws }
  let history = if after && !e.last { raw_data } else { tp_head }
  let flags = if after && e.last {
    ["word(2)", "word(1)"]
  } else {
    ["word(1)", "word(0)"]
  }
  let vals = flags +
    [
      "se_sum(" + fmt + "," + buf_seen + ")",
      "word(LENGTH(" + buf_seen + "))",
      "word(32768)",
      c,
      r,
      "word(" + nh + ")",
      "word(" + room + ")",
      "word(" + n + ")",
    ]
  [12, 20, 36, 40, 44, 48, 52, 56, 60, 68].mapi((i, k) => put_cell(k, vals[i])) +
  [
    "pts(val(" + history_span + ")," + history + ")",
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
fn Emission::constraints(e : Emission) -> String {
  let amount = if e.mode < 0 {
    "se_required(mode)"
  } else {
    ["98656", "295264", "459104"][e.mode]
  }
  let init = [
    "val(" + word("p") + ")+" + amount + " <= 4294967296",
    amount + " <= 98608+LENGTH(" + tick_ws + ")",
    "LENGTH(" + tp_pad + ")+" + tp_len + " == 32768",
    raw_size + (if e.last { " <= 32768" } else { " == 32768" }),
    "LENGTH(" + tp_pkt + ") == 32800",
    tp_r + " < 8",
    tp_c + " < EXP(2," + tp_r + ")",
  ]
  if e.mode == 0 {
    init.push(tp_c + " == 0")
    init.push(tp_r + " == 0")
  }
  if e.mode < 0 {
    init.push("(mode == 0 → " + tp_c + " == 0 && " + tp_r + " == 0)")
  }
  init.join(" && ")
}

///|
fn Emission::bare(e : Emission) -> String {
  let mode = if e.mode < 0 { "mode" } else { e.mode.to_string() }
  let ctx = mod_vars +
    "∀ rp : " +
    @logic.sassn +
    ", ∀ labs : List[" +
    @logic.sassn +
    "], " +
    (if e.mode < 0 {
      "∀ mode : Num, ∀ fmt : Num, "
    } else if e.last {
      ""
    } else {
      "∀ fmt : Num, "
    }) +
    tick_bind(tp_old)
  let args = [
    "p",
    "word(" + e.fmt_arg() + ")",
    "word(" + mode + ")",
    "word(" + e.flag() + ")",
  ]
  let ram = "(gs : List[Value]) => (ms : Num) => (h : " +
    heap +
    ") => val(p)+98656 <= ms && (" +
    region(e.foot(false)) +
    ")(gs,ms,h)"
  let before = "st(" + values(args) + ",regs," + ram + ")"
  let after = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : " +
    heap +
    ") => " +
    "vs == NIL && lc == regs && (" +
    tick_bind(tp_new, q="∃ ") +
    "se_event(" +
    mode +
    ",hist,xs,carry,rembits,piece,yy,ss," +
    e.last.to_string() +
    ") && ss < 8 && yy < EXP(2,ss) && " +
    (if e.mode < 0 {
      "(mode == 0 → yy == 0 && ss == 0) && "
    } else if e.mode == 0 {
      "(yy == 0 && ss == 0) && "
    } else {
      ""
    }) +
    e.post_size() +
    "+LENGTH(unused) == 32800 && LENGTH(other) == LENGTH(private0) && (" +
    region(e.foot(true)) +
    ")(gs,ms,h))"
  ctx +
  (if e.mode < 0 { "mode <= 2 && fmt <= 2 && " } else { "" }) +
  "se_natives(inst,fs) && " +
  e.constraints() +
  " → sl_total_g(se_spec(inst),fs,tabs,inst,rp," +
  before +
  ",[Call(28)]," +
  after +
  ",labs,2000000000000)"
}

///|
fn Emission::excess(e : Emission) -> Array[String] {
  let fr = ["pts(val(" + output_span + ")+32792," + tp_rem + ")"]
  if e.format == 0 {
    fr.push(put_cell(36, "se_sum(" + e.fmt_arg() + "," + buf_seen + ")"))
  }
  if e.format != 2 {
    fr.push(put_cell(40, "word(LENGTH(" + buf_seen + "))"))
  }
  if e.last {
    fr.push(
      "pts(val(" +
      history_span +
      ")," +
      (if e.mode == 0 { tp_head } else { tp_pad }) +
      ")",
    )
  }
  if e.mode == 0 {
    fr.push("pts(" + tp_loc + "+16," + tick_ws + ")")
  } else {
    let off = if e.mode == 1 { "196672" } else { "360512" }
    fr.push("pts(" + tp_loc + "+24," + tick_gap + ")")
    fr.push("pts(" + tp_loc + "+" + off + "," + tick_extra + ")")
  }
  fr
}

///|
fn Emission::apply_emit(e : Emission) -> Piece raise {
  let f = e.contract()
  let spec = @simp.pure_rewrite_rule(ths(f.open_()))(
    thm("se_" + f.name + "_member"),
  )
  let known : Map[String, String] = {
    "p": word("p"),
    "xs": raw_data,
    "m2": "word(" + tp_c + ")",
    "m3": "word(" + tp_r + ")",
    "c0": "word(" + tp_c + ")",
    "r0": "word(" + tp_r + ")",
    "pending0": z,
    "idx": "val(" + tp_ix + ")",
    "nw": "val(" + tp_w + ")",
    "format": "word(" + e.fmt_arg() + ")",
    "hlen": tp_len,
    "oldhist": tp_head,
    "m0": tp_ix,
    "m1": tp_w,
    "sum0": "se_sum(" + e.fmt_arg() + "," + buf_seen + ")",
    "size0": "word(LENGTH(" + buf_seen + "))",
    "fp": region(e.excess()),
  }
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
  { safe: normal(@bool.mp(rule, p)), term: normal(bound), }
}

///|
fn tp_use(
  rule : @kernel.Thm,
  tac~ : @tactics.Tactic = @int.asm_arith_tac,
) -> @tactics.Tactic {
  tick_run(rule, tac, h => @tactics.strip_assume_tac(h))
}

///|
fn tp_start() -> Unit raise {
  let a = "val(" + history_span + ")"
  let ptr = "val(" + active_hp + ")"
  let _ = lemma(
    "se_emit_hist_pointer",
    tick_bind([word("p"), active_hist, tp_pad]) +
    "val(p)+98656 <= 4294967296 && LENGTH(pad)+LENGTH(hist) == 32768 → " +
    ptr +
    " == " +
    a +
    "+LENGTH(pad)",
    seq([
      strip,
      tp_use(at("enc_dest", [word("p"), "33024"])),
      tp_use(at("enc_dest", [word("p"), "256"])),
      tp_use(at("zval", [tp_len])),
      rw([@words.thm("VAL_WORD_SUB_CASES")]),
      arw([]),
      @tactics.repeat_tac(@class.cond_cases_tac),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn Emission::addresses(e : Emission) -> @tactics.Tactic raise {
  let terms = [256, 33024, 65792, 98592, 98600, 98604]
  let extra = if e.mode == 0 {
    []
  } else {
    e
    .scratch(false)
    .map(x => tp_use(at("enc_dest", [work_span, x.0.to_string()])))
  }
  seq(
    terms.map(k => tp_use(at("enc_dest", [word("p"), k.to_string()]))) +
    [tp_use(at("se_emit_hist_pointer", [word("p"), active_hist, tp_pad]))] +
    extra,
  )
}

///|
fn tp_cells(
  rules : Array[@kernel.Thm],
  finish~ : Array[@kernel.Thm] = [],
) -> @tactics.Tactic raise {
  let l = @lists.thm
  let a = @arith.thm
  let split = [
      thm("length_drop"),
      thm("pts_nil"),
      thm("star_emp_l"),
      thm("star_emp_r"),
      thm("pts_split"),
      thm("arr"),
      thm("enc_out"),
      l("LENGTH"),
      l("LENGTH_APPEND"),
      l("APPEND"),
      l("APPEND_NIL"),
      thm("serialise_i32_length"),
      thm("length_words_bytes"),
      @wasm.thm("drop"),
      @words.thm("WORD_VAL"),
      thm("store_block_length"),
      thm("store_be32_length"),
    ] +
    rules
  seq([
    @tactics.first_x_assum(t => {
      if @logic.head_name(@kernel.concl(t)) == "star" {
        @tactics.mp_tac(t)
      } else {
        @tactics.no_tac
      }
    }),
    arw(split),
    rw([a("ADD_ASSOC")]),
    @tactics.rule_assum_tac(@simp.pure_rewrite_rule(ths([a("ADD_ASSOC")]))),
    arw([]),
    rw([@equal.gsym(a("ADD_ASSOC"))]),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    arw([a("ADD_ASSOC")]),
    rw([@equal.gsym(a("ADD_ASSOC"))]),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    rw(se_stars() + [thm("star_emp_l"), thm("star_emp_r")] + finish),
    @logic.show_goal("heap difference"),
  ])
}

///|
fn Emission::tp_before(e : Emission) -> @tactics.Tactic raise {
  seq([
    gen,
    rw([thm("st")]),
    @logic.beta_goal(),
    strip,
    se_witness([
      values([
        "p",
        "word(" + e.fmt_arg() + ")",
        "word(" + e.mode.to_string() + ")",
        "word(" + e.flag() + ")",
      ]),
    ]),
    arw([@lists.thm("APPEND"), @lists.thm("LENGTH_APPEND")]),
    @tactics.repeat_tac(@tactics.conj_tac),
    @tactics.first(@list.List([@logic.solve(@int.asm_arith_tac), tp_cells([])])),
    @logic.show_goal("tp_before"),
  ])
}

///|
fn Emission::connect(e : Emission) -> Unit raise {
  let call = e.apply_emit()
  let before = e.tp_before()
  let post = e.tp_post()
  let check = seq([
    @tactics.match_mp_tac(thm("sl_conseq_g")),
    @tactics.exists_tac(call.entry()),
    @tactics.exists_tac(call.exit_()),
    @tactics.exists_tac(tm("(labs : List[" + @logic.sassn + "])")),
    @tactics.thenl(
      @tactics.repeat_tac(@tactics.conj_tac),
      @list.List([
        before,
        @tactics.first_assum(h => {
          @tactics.accept_tac(@bool.prove_hyp(h, call.safe))
        }),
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
        @tactics.first_assum(h => {
          @tactics.accept_tac(@bool.prove_hyp(h, call.term))
        }),
      ]),
    ),
  ])
  let ok = seq([
    rw([thm("sl_total_g")]),
    @tactics.thenl(@tactics.conj_tac, @list.List([check, cost])),
  ])
  let ws = if e.mode == 0 {
    ok
  } else {
    tick_run(
      at("se_workspace_" + e.mode.to_string(), [tick_ws]),
      @int.asm_arith_tac,
      se_open(e.work_vars(), t => seq([@tactics.strip_assume_tac(t), ok])),
    )
  }
  let _ = lemma(
    "se_call_" + e.tag(),
    e.bare(),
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
fn Emission::tp_post(e : Emission) -> @tactics.Tactic raise {
  let stored = e.mode == 0
  let one = if stored {
    "store_block(" + e.flag() + "," + raw_data + ")"
  } else {
    active_packet
  }
  let n = e.nbytes()
  let a = @arith.thm
  let l = @lists.thm
  let len = n +
    (if e.format == 0 { "" } else if e.format == 1 { "+4" } else { "+4+4" })
  let unfilled = "APPEND(drop(" + len + "," + emit_buf + ")," + tp_rem + ")"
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
  let vals = [
    one,
    if stored {
      "0"
    } else {
      "(y : Num)"
    },
    if stored {
      "0"
    } else {
      "(s : Num)"
    },
    word(index),
    word(written),
    unfilled,
    work,
  ]
  let flags = arith(
    "!(0 == 1) && !(0 == 2) && !(1 == 0) && !(1 == 2) && !(2 == 0) && !(2 == 1) && 0 < 8 && 0 < EXP(2,0)",
  )
  let ev = seq([
    arw([thm("se_event"), flags]),
    if stored {
      @tactics.all_tac
    } else {
      seq([
        se_witness([if e.mode == 1 { active_ts } else { e.rate() }]),
        arw([]),
      ])
    },
  ])
  let lengths = [
    l("LENGTH_APPEND"),
    l("LENGTH"),
    thm("store_block_length"),
    thm("length_drop"),
    thm("length_words_bytes"),
    thm("serialise_i32_length"),
    thm("store_be32_length"),
    thm("store_gtail_length"),
    thm("se_trailer"),
    flags,
  ]
  let capacity = if stored {
    @tactics.all_tac
  } else {
    let plan = if e.mode == 1 { "enc_plan_bound" } else { "enc_std_plan_bound" }
    let how = if e.mode == 1 { active_ts } else { e.rate() }
    let arg = [
      active_hist,
      raw_data,
      "(NIL : " + bs + ")",
      tp_c,
      tp_r,
      e.last.to_string(),
      how,
      active_packet,
      "(y : Num)",
      "(s : Num)",
    ]
    let info = @simp.rewrite_rule(ths([l("LENGTH"), a("ADD_CLAUSES")]))(
      at(plan, arg),
    )
    let bound = at("se_pending_bound", [
      e.last.to_string(),
      tp_r,
      raw_size,
      e.rate(),
      "0",
    ])
    seq([tp_use(info, tac=arw([])), tp_use(bound)])
  }
  let clean = [
    thm("se_sum"),
    thm("se_trailer"),
    thm("store_gtail"),
    flags,
    @equal.gsym(@words.thm("WORD_ADD")),
    a("ADD_CLAUSES"),
  ]
  let packet = if e.format == 0 {
    @tactics.all_tac
  } else {
    seq([
      tp_use(at("se_packet_offset", [word("p"), n])),
      have(
        "val((word(adler32(" +
        buf_seen +
        ")) : Word[32])) == adler32(" +
        buf_seen +
        ")",
        seq([@tactics.match_mp_tac(thm("zval")), rw([thm("store_adler_bound")])]),
      ),
    ])
  }
  let check = seq([
    se_witness(vals),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        ev,
        seq([
          capacity,
          packet,
          have(
            ("val(" +
            word("p") +
            ")+65792+" +
            len +
            "+(32792-(" +
            len +
            ")) == val(p)+98584").replace_all(
              old=raw_size,
              new=if e.last { raw_size } else { "32768" },
            ),
            seq([
              if e.last {
                @int.asm_arith_tac
              } else {
                seq([
                  @tactics.undisch_tac(tm(raw_size + " == 32768")),
                  @tactics.disch_then(h => {
                    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([h])))
                  }),
                  @int.asm_arith_tac,
                ])
              },
            ]),
          ),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.first(
            @list.List([
              @logic.solve(seq([arw(lengths), @int.asm_arith_tac])),
              tp_cells(clean),
            ]),
          ),
        ]),
      ]),
    ),
  ])
  return seq([
    gen,
    @logic.beta_goal(),
    rw([l("APPEND")]),
    strip,
    arw([]),
    check,
    @logic.show_goal("post"),
  ])
}

///|
fn tick_packets() -> Unit raise {
  tick_cut()
  for mode in [1, 2] {
    tick_work({ mode, format: 0, last: true, committed: false, })
  }
  tp_start()
  let small = arith(
    "!(0 == 1) && !(0 == 2) && !(1 == 0) && !(1 == 2) && !(2 == 0) && !(2 == 1)",
  )
  let options = arith("∀ n : Num, n <= 2 → n == 0 || n == 1 || n == 2")
  for last in [false, true] {
    let cases = []
    for mode in [0, 1, 2] {
      for format in (if last { [0, 1, 2] } else { [0] }) {
        let e : Emission = { mode, format, last, committed: false, }
        e.connect()
        let t = thm("se_call_" + e.tag())
        assert_true(@kernel.hyp(t).is_empty())
        assert_true(@kernel.frees(@kernel.concl(t)).is_empty())
        cases.push(t)
      }
    }
    let e : Emission = { mode: -1, format: -1, last, committed: false, }
    let branch = (i : Int32) => {
      tp_use(@bool.ispec(tm(se_cfg[i]), options), tac=arw([]))
    }
    let _ = lemma(
      if last {
        "se_packet_final"
      } else {
        "se_packet_slide"
      },
      e.bare(),
      seq([
        gen,
        @tactics.disch_tac,
        @logic.split_conjs(),
        branch(1),
        if last {
          branch(0)
        } else {
          @tactics.all_tac
        },
        @logic.subst_vars(),
        rw([small]),
        @tactics.rule_assum_tac(
          @simp.rewrite_rule(ths([thm("se_required"), small])),
        ),
        @logic.split_conjs(),
        @tactics.first(
          @list.List(
            cases.map(t => {
              @tactics.match_mp_tac(@simp.rewrite_rule(ths([small]))(t))
            }),
          ),
        ),
        arw([]),
        @logic.show_goal("packet dispatch"),
      ]),
      kind="theorem",
    )
  }
}
