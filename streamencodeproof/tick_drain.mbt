// Offsets and counters of the pending drain. Copying at zero room
// preserves every output byte, including for an end pointer of 2^32.

///|
let td_d : String = ts_len(11)

///|
let td_w : String = ts_len(12)

///|
let td_end : String = "(" + td_d + "+" + td_w + ")"

///|
let td_count : String = "LENGTH(" + ti_out + ")"

///|
let td_room : String = "((cap : Num)-" + td_count + ")"

///|
let td_k : String = "se_min(" + td_room + "," + td_w + ")"

///|
let td_send : String = "take(" + td_k + "," + tv_parts[12] + ")"

///|
let td_rest : String = "drop(" + td_k + "," + tv_parts[12] + ")"

///|
let td_i : String = "((pos : Num)+" + td_count + ")"

///|
let td_j : String = "(" + td_d + "+65792)"

///|
let td_dest : String = "drop(" + td_i + "," + emit_buf + ")"

///|
let td_old : String = "take(" + td_k + "," + td_dest + ")"

///|
fn td_base() -> Turn {
  ti_first().spill([(14, "word(" + td_d + ")"), (17, "word(" + td_end + ")")])
}

///|
fn td_pick() -> Turn {
  td_base().spill([(23, "word(" + td_room + ")"), (18, "word(" + td_k + ")")])
}

///|
fn td_after() -> Turn {
  { ..td_pick(), sent: "APPEND(" + ti_out + "," + td_send + ")", }
}

///|
fn td_facts(x : Tick) -> Array[@kernel.Thm] raise {
  let order = se_fields(at("se_min_le", [td_room, td_w]))
  [
    x.lim[1],
    x.page[7],
    x.req[4],
    x.req[5],
    x.req[12],
    x.req[13],
    x.req[18],
    x.req[21],
    order[0],
    order[1],
  ]
}

///|
fn td_test(x : Tick) -> Piece raise {
  let code = tx_code()
  let t = ti_first()
  let a = ts_read(x, t, 16, "word(" + td_d + ")", 0, [])
  let b = ts_read(
    x,
    t.spill([(14, "word(" + td_d + ")")]),
    17,
    "word(" + td_end + ")",
    0,
    ["word(" + td_d + ")"],
  )
  let c = tx_walk(
    "pending_start",
    code[:2].to_owned(),
    tx_st(t, []),
    a.entry(),
    0,
  )
  let d = tx_walk("pending_end", code[3:6].to_owned(), a.exit_(), b.entry(), 0)
  let cond = "word_ilt(" + word("word(" + td_d + ")") + ",word(" + td_end + "))"
  let e = tx_walk(
    "pending_nonempty",
    code[7:9].to_owned(),
    b.exit_(),
    tx_st(td_base(), ["wasm_bool(" + cond + ")"]),
    0,
  )
  c.then_(a).then_(d).then_(b).then_(e)
}

///|
fn td_copy(x : Tick) -> Piece raise {
  let t = td_pick()
  let loop_ = tx_body(tx_code()[9])
  let params = [
    word("dst"),
    word("word(" + td_i + ")"),
    word("p"),
    word("word(" + td_j + ")"),
    word("word(" + td_k + ")"),
  ]
  let extra = [
    "pts(val(" +
    word("p") +
    ")+65792+" +
    td_d +
    "+" +
    td_k +
    "," +
    td_rest +
    ")",
    "pts(val(" + word("dst") + "),take((pos : Num)," + emit_buf + "))",
    "pts(val(" + word("dst") + ")+(pos : Num)," + ti_out + ")",
    "pts(val(" +
    word("dst") +
    ")+" +
    td_i +
    "+" +
    td_k +
    ",drop(" +
    td_k +
    "," +
    td_dest +
    "))",
  ]
  let frame = ts_cell(t.frame([24, 32]), extra)
  let args = (params + [td_old, td_send]).map(tm) + [frame]
  let lc = tm(values(t.registers()))
  let call = tf_call("copy", args, lc)
  let facts = td_facts(x)
  let send = ts_take(tv_parts[12], td_k, facts)
  let old = ts_take(td_dest, td_k, facts)
  let pos = ts_take(emit_buf, "(pos : Num)", facts)
  let split = ts_split(
    tv_parts[12],
    "val(" + word("p") + ")+65792+" + td_d,
    td_k,
    facts,
  )
  let dst = ts_split(
    td_dest,
    "val(" + word("dst") + ")+(pos : Num)+" + td_count,
    td_k,
    facts,
  )
  let src = ts_infer(at("enc_dest", [word("p"), td_j]), facts)
  let span = (bs_ : String, known : @kernel.Thm) => {
    let span = at("se_slice_address", [word("dst"), td_i, td_k, bs_])
    tx_apply(span, seq([rw([known]), tx_assume(facts), @int.asm_arith_tac]))
  }
  let fields = se_fields(span(td_old, old))
  let oth = @bool.conjunct2(span(td_send, send))
  let val_ = ts_infer(at("zval", [td_k]), facts)
  let order = arith("∀ a : Num, ∀ b : Num, a+(b+65792) == a+65792+b")
  let need = facts +
    [send, old, pos, split, dst, src, fields[0], fields[1], oth, val_]
  let rules = [order, thm("enc_drop"), @arith.thm("ADD_CLAUSES")]
  let u = td_after()
  let after = tf_st([], lc, tm(u.contents()))
  let sizes = ths(
    [t, u].map(z => {
      ts_arith(
        "LENGTH(" + z.dest() + ") == LENGTH(" + emit_buf + ")",
        facts + [pos, send],
      )
    }),
  )
  let fix = seq([
    @tactics.rule_assum_tac(@simp.pure_rewrite_rule(sizes)),
    @simp.pure_rewrite_tac(sizes),
    tp_cells(rules),
  ])
  let copy = ts_call(
    x,
    1,
    call,
    tx_st(t, params),
    after,
    params,
    need,
    ts_copy_pre(rules),
    fix,
  )
  let n = "word_sub(" + word("word(" + td_end + ")") + ",word(" + td_d + "))"
  let rem = "word_sub(" + word("word((cap : Num))") + ",word(" + td_count + "))"
  let choose = "(if !word_igt(" +
    n +
    "," +
    rem +
    ") { " +
    n +
    " } else { " +
    rem +
    " })"
  let slots = td_base().spill([(23, rem), (18, choose)])
  let raw = [
    word("dst"),
    "word_add(word((pos : Num)),word(" + td_count + "))",
    word("p"),
    "word_add(word(" + td_d + "),word(65792))",
    choose,
  ]
  let select = tx_walk(
    "pending_pick",
    loop_[:22].to_owned(),
    tx_st(td_base(), []),
    tx_st(slots, raw),
    1,
    rws=[thm("wasm_bool_zero")],
  )
  let norm = [
    @equal.gsym(@words.thm("WORD_ADD")),
    ts_infer(at("enc_sub", [td_end, td_d]), facts),
    ts_infer(at("enc_sub", ["(cap : Num)", td_count]), facts),
    ts_num(td_end + "-" + td_d + " == " + td_w, []),
    ts_infer(at("se_select_length", [td_room, td_w]), facts),
  ]
  tx_rewrite(select, norm).then_(copy)
}

///|
fn td_next(partial_ : Bool) -> Turn {
  let t = td_after()
  let f = t.fields
  if partial_ {
    f[11] = "APPEND(" + tv_parts[11] + "," + td_send + ")"
    f[12] = td_rest
  } else {
    f[11] = ti_nil
    f[12] = ti_nil
    f[13] = "APPEND(" +
      tv_parts[11] +
      ",APPEND(" +
      tv_parts[12] +
      "," +
      tv_parts[13] +
      "))"
  }
  t
}

///|
fn td_limits(
  x : Tick,
  partial_ : Bool,
  waiting : @kernel.Thm,
  test_ : @kernel.Thm,
) -> Array[@kernel.Thm] raise {
  let t = ti_first()
  let u = td_next(partial_)
  let facts = td_facts(x)
  let size = ts_take(tv_parts[12], td_k, facts)
  let choices = se_fields(at("se_min_le", [td_room, td_w]))
  let chosen = @bool.mp(choices[if partial_ { 2 } else { 3 }], test_)
  let act = facts + [waiting, chosen, test_]
  let more = if partial_ {
    ts_arith("0 < LENGTH(" + td_rest + ")", act)
  } else {
    tf_tac(
      tm(td_rest + " == NIL"),
      seq([
        rw([@equal.gsym(@lists.thm("LENGTH_EQ_NIL")), thm("length_drop")]),
        tx_assume(act),
        @int.asm_arith_tac,
      ]),
    )
  }
  let bytes = ts_arith("LENGTH(" + u.sent + ") <= (cap : Num)", facts + [size])
  let nil = ts_num("!(" + ti_phase + " == 3)", [
    waiting,
    @simp.pure_rewrite_rule(ths([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))]))(
      x.page[13],
    ),
  ])
  let initial = ts_num("!((phase : Num) == 3)", [nil, x.lim[3]])
  let fl = t.page_args()[8]
  let args = se_cfg + [t.accepted(), t.delivered(), tv_parts[12], fl]
  let pair = [td_send, td_rest]
  let live = tx_inst(
    "se_buffered_drain",
    (args +
    [tv_parts[8], tv_parts[9], tv_parts[3], tv_parts[4], t.page_args()[7]] +
    pair).map(tm),
  )
  let flush_rule = tx_inst(
    "se_flushing_drain",
    (args + [tv_parts[8], tv_parts[9]] + pair).map(tm),
  )
  let sealed_rule = tx_inst("se_sealed_drain", (args + pair).map(tm))
  let both = @equal.sym(at("bulk_join", [tv_parts[12], td_k]))
  let assoc = @lists.thm("APPEND_ASSOC")
  let shift = (rule : @kernel.Thm, old : @kernel.Thm) => {
    @simp.rewrite_rule(ths([assoc] + (if partial_ { [] } else { [more] })))(
      @bool.mp(rule, @bool.conj(both, old)),
    )
  }
  let model = @tactics.disch_then(valid => {
    let old = @bool.mp(x.page[15], valid)
    seq([
      @tactics.thenl(
        @class.asm_cases_tac(tm(ti_phase + " == 1")),
        @list.List([
          @tactics.pop_assum(branch_ => {
            let norm = @simp.rewrite_rule(ths([branch_]))
            let prior = norm(old)
            seq([
              rw([assoc, branch_]),
              @tactics.accept_tac(shift(norm(live), prior)),
            ])
          }),
          @tactics.pop_assum(not1 => {
            @tactics.thenl(
              @class.asm_cases_tac(tm(ti_phase + " == 4")),
              @list.List(
                [flush_rule, sealed_rule].map(rule => {
                  @tactics.pop_assum(branch_ => {
                    let norm = @simp.rewrite_rule(ths([not1, branch_]))
                    let prior = norm(old)
                    seq([
                      rw([assoc, not1, branch_]),
                      @tactics.accept_tac(shift(norm(rule), prior)),
                    ])
                  })
                }),
              ),
            )
          }),
        ]),
      ),
    ])
  })
  let rest = if partial_ {
    more
  } else {
    @tactics.prove(tm(ti_nil + " == NIL"), rw([]))
  }
  let lengths = seq([
    tx_assume([x.page[7], size]),
    arw([@lists.thm("LENGTH_APPEND"), thm("length_drop"), @lists.thm("LENGTH")]),
    tx_assume([choices[1]]),
    @int.asm_arith_tac,
  ])
  let empty = seq([
    rw([@equal.gsym(@lists.thm("LENGTH_EQ_NIL")), @lists.thm("LENGTH")]),
    @tactics.mp_tac(rest),
    @int.arith_tac,
  ])
  let page = tf_tac(
    tm(u.page()),
    seq([
      @simp.pure_rewrite_tac(ths([thm("se_page")])),
      @tactics.thenl(
        @tactics.repeat_tac(@tactics.conj_tac),
        @list.List(
          x.page[:7].to_owned().map(@tactics.accept_tac) +
          [lengths] +
          x.page[8:13].to_owned().map(@tactics.accept_tac) +
          [rw([nil]), empty, model],
        ),
      ),
    ]),
  )
  return [
    x.lim[0],
    bytes,
    x.lim[2],
    tf_tac(
      tm(
        "(((phase : Num) == 3 || phase == 4) → (phase == 3 → " +
        ti_phase +
        " == 3 && " +
        u.sent +
        " == NIL) && (phase == 4 → " +
        ti_phase +
        " == 4))",
      ),
      seq([@tactics.mp_tac(x.lim[3]), rw([initial])]),
    ),
    x.lim[4],
    page,
  ]
}

///|
fn td_save(
  x : Tick,
  before : Turn,
  after : Turn,
  index : Int32,
  old : String,
  value : String,
  depth : Int32,
) -> Piece raise {
  let params = [
    word("p"),
    word("word(" + (index * 4).to_string() + ")"),
    word(value),
  ]
  let lc = tm(values(before.registers()))
  let call = tf_call(
    "write",
    (params + [word(old)]).map(tm) + [before.frame([index])],
    lc,
  )
  let facts = td_facts(x)
  let size = ts_take(tv_parts[12], td_k, facts)
  let split = ts_split(
    tv_parts[12],
    "val(" + word("p") + ")+65792+" + td_d,
    td_k,
    facts,
  )
  let finish = ts_num(
    td_d + "+" + td_k + "+(" + td_w + "-" + td_k + ") == " + td_end,
    facts,
  )
  let eq = ts_num(td_k + "+(" + td_w + "-" + td_k + ") == " + td_w, facts)
  let r = [@arith.thm("ADD_CLAUSES"), size, finish, eq]
  let exit = seq([
    @tactics.mp_tac(split),
    @tactics.disch_tac,
    tp_cells(r, finish=[eq]),
  ])
  tx_placed(
    call.switch_view(
      tx_st(before, params),
      tx_st(after, []),
      tf_pre(params, rws=[
        @lists.thm("LENGTH_APPEND"),
        @lists.thm("LENGTH"),
        @arith.thm("ADD_CLAUSES"),
      ]),
      seq([
        gen,
        @logic.beta_goal(),
        rw([thm("st"), @lists.thm("APPEND")]),
        strip,
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            seq([rw([thm("se_contents")]), @logic.beta_goal(), exit]),
          ]),
        ),
      ]),
    ),
    depth,
    x,
  )
}

///|
fn td_partial(
  x : Tick,
  waiting : @kernel.Thm,
  guard_ : @kernel.Thm,
  lim : Array[@kernel.Thm],
) -> Piece raise {
  let code = tx_body(tx_body(tx_code()[9])[32])
  let t = td_after()
  let u = td_next(true)
  let write = td_save(
    x,
    t,
    u,
    16,
    "word(" + td_d + ")",
    "word(" + td_d + "+" + td_k + ")",
    2,
  )
  let args = tx_walk(
    "save_remainder",
    code[:5].to_owned(),
    tx_st(t, []),
    write.entry(),
    2,
    rws=[@equal.gsym(@words.thm("WORD_ADD"))],
  )
  let facts = td_facts(x)
  let n = ts_take(tv_parts[12], td_k, facts)
  let amount = @bool.mp(se_fields(at("se_min_le", [td_room, td_w]))[2], guard_)
  let rem = ts_arith("0 < LENGTH(" + td_rest + ")", facts + [amount, guard_])
  let full = ts_arith(
    "LENGTH(" + u.sent + ") == (cap : Num)",
    facts + [amount, n],
  )
  let lengths = @equal.gsym(@lists.thm("LENGTH_EQ_NIL"))
  let reply = seq([
    rw([lim[0], lim[1], arith("!(2 == 4)"), lim[5]]),
    rw([full, rem]),
    @tactics.mp_tac(x.page[2]),
    @tactics.mp_tac(x.page[3]),
    @tactics.mp_tac(x.page[13]),
    @tactics.mp_tac(waiting),
    @tactics.mp_tac(x.lim[2]),
    @tactics.mp_tac(x.lim[3]),
    rw([lengths]),
    @tactics.repeat_tac(@class.cond_cases_tac),
    @int.asm_arith_tac,
  ])
  let report = tx_report(x, u, u.registers(), 2, code[6:].to_owned(), 2, reply)
  args.then_(write).then_(report)
}

///|
fn td_reset(x : Tick, lim : Array[@kernel.Thm]) -> Piece raise {
  let code = tx_body(tx_code()[9])
  let t = td_after()
  let u = td_next(false)
  let mid = td_after()
  mid.fields[11] = ti_nil
  mid.fields[12] = "APPEND(" + tv_parts[11] + "," + tv_parts[12] + ")"
  let first = td_save(x, t, mid, 16, "word(" + td_d + ")", z, 1)
  let last = td_save(x, mid, u, 17, "word(" + td_end + ")", z, 1)
  let head = tx_walk(
    "clear_offset",
    code[33:36].to_owned(),
    tx_st(t, []),
    first.entry(),
    1,
  )
  let rest = tx_walk(
    "clear_end",
    code[37:40].to_owned(),
    first.exit_(),
    last.entry(),
    1,
  )
  let next = tx_next(1, u, 1, [@kernel.refl(tm(ti_nil))], lim)
  head.then_(first).then_(rest).then_(last).then_(next)
}

///|
fn td_decision(
  x : Tick,
  waiting : @kernel.Thm,
  go : Piece,
) -> @tactics.Tactic raise {
  let loop_ = tx_code()
  let code = tx_body(loop_[9])
  let copy = td_copy(x)
  let u = td_after()
  let facts = td_facts(x)
  let n = ts_take(tv_parts[12], td_k, facts)
  let advance = "(" + td_d + "+" + td_k + ")"
  let expected = "word_ilt(" +
    word("word(" + advance + ")") +
    ",word(" +
    td_end +
    "))"
  let regs = u.registers()
  regs[11] = "word(" + td_count + "+" + td_k + ")"
  let latest = tf_st(
    ["wasm_bool(" + expected + ")"],
    tm(values(regs)),
    tm(u.contents()),
  )
  let processed = tx_walk(
    "advanced",
    code[23:32].to_owned(),
    copy.exit_(),
    latest,
    1,
    rws=[@equal.gsym(@words.thm("WORD_ADD"))],
  )
  let test_ = ts_infer(at("se_signed_lt", [advance, td_end]), facts)
  let before = copy.then_(processed)
  tx_cases(td_room + " < " + td_w, (partial_, h) => {
    let lim = td_limits(x, partial_, waiting, h)
    let arm = if partial_ {
      td_partial(x, waiting, h, lim)
    } else {
      tx_walk("drain_complete", [], tx_st(u, []), tx_st(u, []), 2)
    }
    let branch_ = arm.only(
      code[32],
      if partial_ {
        "word(1)"
      } else {
        z
      },
      partial_,
    )
    let rest = if partial_ {
      let a = parts(@kernel.concl(branch_.safe))
      a[7] = tm(ti_stage(1))
      impossible(a, code[33:].to_owned())
    } else {
      td_reset(x, lim)
    }
    let amount = @bool.mp(
      se_fields(at("se_min_le", [td_room, td_w]))[if partial_ { 2 } else { 3 }],
      h,
    )
    let cond = ts_bool(expected, partial_, [h, amount], [test_])
    let edge = tx_rewrite(branch_, [@lists.thm("LENGTH_APPEND"), n])
    let flow = tx_rewrite(before, [cond, @lists.thm("LENGTH_APPEND"), n])
      .then_(edge)
      .then_(tx_rewrite(rest, [@lists.thm("LENGTH_APPEND"), n]))
    tx_decide(0, x, go.then_(flow.only(loop_[9], "word(1)", true)))
  })
}

///|
fn td_drain(x : Tick) -> @tactics.Tactic raise {
  let test_ = td_test(x)
  let cond = "word_ilt(" + word("word(" + td_d + ")") + ",word(" + td_end + "))"
  let lt = ts_infer(at("se_signed_lt", [td_d, td_end]), td_facts(x))
  tx_cases("0 < " + td_w, (nonempty, w) => {
    let ok = ts_bool(cond, nonempty, [w], [lt])
    let go = tx_rewrite(test_, [ok])
    if nonempty {
      return td_decision(x, w, go)
    }
    let nil = tf_tac(
      tm(tv_parts[12] + " == NIL"),
      seq([
        rw([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))]),
        @tactics.mp_tac(w),
        @int.arith_tac,
      ]),
    )
    let next = tx_next(1, td_base(), 1, [nil], x.lim)
    tx_decide(0, x, go.then_(next.only(tx_code()[9], z, false)))
  })
}
