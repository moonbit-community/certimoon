// Accept only the prefix that fits in the current block. A full block
// can take zero bytes before its non-final emission.

///|
let tu_raw : String = ts_len(9)

///|
let tu_room : String = "(32768-" + tu_raw + ")"

///|
let tu_left : String = "((n : Num)-" + ti_take + ")"

///|
let tu_k : String = "se_min(" + tu_left + "," + tu_room + ")"

///|
let tu_i : String = "((off : Num)+" + ti_take + ")"

///|
let tu_j : String = "(" + tu_raw + "+33024)"

///|
let tu_src : String = "drop(" + tu_i + "," + input_arg + ")"

///|
let tu_part : String = "take(" + tu_k + "," + tu_src + ")"

///|
let tu_next : String = "(" + ti_take + "+" + tu_k + ")"

///|
let tu_tail : String = "drop(" + tu_k + "," + tv_parts[10] + ")"

///|
fn tu_pick() -> Turn {
  ti_first().spill([
    (19, "word(" + tu_raw + ")"),
    (22, "word(" + tu_i + ")"),
    (25, "word(" + tu_left + ")"),
    (15, "word(" + tu_k + ")"),
  ])
}

///|
fn tu_copied() -> Turn {
  let t = tu_pick()
  t.fields[10] = "APPEND(" + tu_part + "," + tu_tail + ")"
  t
}

///|
fn tu_sized() -> Turn {
  { ..tu_copied(), took: tu_next, }
}

///|
fn tu_full() -> Turn {
  let t = tu_sized()
  t.fields[9] = "APPEND(" + tv_parts[9] + "," + tu_part + ")"
  t.fields[10] = tu_tail
  t
}

///|
fn tu_code() -> Array[@kernel.Term] raise {
  tx_body(tx_code()[21])
}

///|
fn tu_facts(x : Tick, take : @kernel.Thm) -> Array[@kernel.Thm] raise {
  let order = se_fields(at("se_min_le", [tu_left, tu_room]))
  [
    x.req[4],
    x.req[5],
    x.req[9],
    x.req[10],
    x.req[17],
    x.req[20],
    x.lim[0],
    x.page[6],
    order[0],
    order[1],
    take,
  ]
}

///|
fn tu_input() -> Array[String] {
  let base = "val(" + word("src") + ")"
  [
    "pts(" + base + ",take(" + tu_i + "," + input_arg + "))",
    "pts(" +
    base +
    "+" +
    tu_i +
    "+" +
    tu_k +
    ",drop(" +
    tu_k +
    "," +
    tu_src +
    "))",
  ]
}

///|
fn tu_split(facts : Array[@kernel.Thm]) -> Array[@kernel.Thm] raise {
  let base = "val(" + word("src") + ")"
  [
    ts_split(input_arg, base, tu_i, facts),
    ts_split(tu_src, base + "+" + tu_i, tu_k, facts),
    ts_take(tu_src, tu_k, facts),
    ts_infer(at("enc_dest", [word("src"), tu_i]), facts),
    ts_infer(at("zval", [tu_k]), facts),
  ]
}

///|
fn tu_copy(x : Tick, take : @kernel.Thm) -> Piece raise {
  let first = ti_first()
  let code = tu_code()
  let length = ts_read(x, first, 15, "word(" + tu_raw + ")", 1, ["p"])
  let begin = tx_walk(
    "block_length",
    code[:3].to_owned(),
    tx_st(first, []),
    length.entry(),
    1,
  )
  let t = tu_pick()
  let facts = tu_facts(x, take)
  let params = [
    word("p"),
    word("word(" + tu_j + ")"),
    word("src"),
    word("word(" + tu_i + ")"),
    word("word(" + tu_k + ")"),
  ]
  let remain = "pts(val(" +
    word("p") +
    ")+33024+" +
    tu_raw +
    "+" +
    tu_k +
    "," +
    tu_tail +
    ")"
  let frame = ts_cell(t.frame([22, 31]), tu_input() + [remain])
  let old = "take(" + tu_k + "," + tv_parts[10] + ")"
  let call = tf_call(
    "copy",
    (params + [old, tu_part]).map(tm) + [frame],
    tm(values(t.registers())),
  )
  let target = ts_infer(at("enc_dest", [word("p"), tu_j]), facts)
  let free = ts_split(
    tv_parts[10],
    "val(" + word("p") + ")+33024+" + tu_raw,
    tu_k,
    facts,
  )
  let len = ts_take(tv_parts[10], tu_k, facts)
  let more = facts + tu_split(facts) + [target, free, len]
  let rules = [arith("∀ a : Num, ∀ b : Num, a+(b+33024) == a+33024+b")]
  let copy = ts_call(
    x,
    1,
    call,
    tx_st(t, params),
    tx_st(tu_copied(), []),
    params,
    more,
    ts_copy_pre(rules),
    tp_cells(rules),
  )
  let space = "word_sub(" + word("word(32768)") + ",word(" + tu_raw + "))"
  let n = "word_sub(" + word("word((n : Num))") + ",word(" + ti_take + "))"
  let i = "word_add(" + word("word((off : Num))") + ",word(" + ti_take + "))"
  let choose = "(if !word_igt(" +
    space +
    "," +
    n +
    ") { " +
    space +
    " } else { " +
    n +
    " })"
  let regs = t.spill([(22, i), (25, n), (15, choose)])
  let top = [
    word("p"),
    "word_add(word(" + tu_raw + "),word(33024))",
    word("src"),
    i,
    choose,
  ]
  let pick = tx_walk(
    "input_slice",
    code[4:26].to_owned(),
    length.exit_(),
    tx_st(regs, top),
    1,
    rws=[thm("wasm_bool_zero")],
  )
  let norm = [
    @equal.gsym(@words.thm("WORD_ADD")),
    ts_infer(at("enc_sub", ["(n : Num)", ti_take]), facts),
    ts_infer(at("enc_sub", ["32768", tu_raw]), facts),
    ts_infer(at("se_select_length", [tu_left, tu_room]), facts),
  ]
  begin.then_(length).then_(tx_rewrite(pick, norm)).then_(copy)
}

///|
fn tu_add() -> @kernel.Thm raise {
  let (t, u) = (ti_first(), tu_full())
  tf_tac(
    tm(u.accepted() + " == APPEND(" + t.accepted() + "," + tu_part + ")"),
    rw([
      at("crc_take_more", ["drop((off : Num)," + input_arg + ")", ti_take, tu_k]),
      thm("enc_drop"),
      @lists.thm("APPEND_ASSOC"),
    ]),
  )
}

///|
fn tu_limits(x : Tick, take : @kernel.Thm) -> Array[@kernel.Thm] raise {
  let t = ti_first()
  let u = tu_full()
  let facts = tu_facts(x, take)
  let n = ts_take(tu_src, tu_k, facts)
  let add = tu_add()
  let run = x.cond[2]
  let left = "((n : Num)-" + tu_next + ")"
  let end = ts_num(tu_next + " <= (n : Num)", facts)
  let eq = ts_num(left + " == " + tu_left + "-" + tu_k, facts)
  let before = se_cfg +
    [
      t.accepted(),
      t.delivered(),
      tv_parts[12],
      t.page_args()[8],
      tv_parts[8],
      tv_parts[9],
      tv_parts[3],
      tv_parts[4],
      tu_left,
      tu_part,
      tu_left,
    ]
  let fill = tx_inst("se_buffered_fill", before.map(tm))
  let model = @tactics.disch_then(valid => {
    let norm = @simp.rewrite_rule(ths([run]))
    let old = norm(@bool.mp(x.page[15], valid))
    let step = tx_apply(
      norm(fill),
      seq([rw([old]), @tactics.mp_tac(take), @int.arith_tac]),
    )
    seq([
      rw([run, add, eq]),
      @tactics.accept_tac(@simp.pure_rewrite_rule(ths([n]))(step)),
    ])
  })
  let width = seq([
    rw([@lists.thm("LENGTH_APPEND"), thm("length_drop"), n]),
    tx_assume(facts),
    @int.asm_arith_tac,
  ])
  let page = tf_tac(
    tm(u.page()),
    seq([
      @simp.pure_rewrite_tac(ths([thm("se_page")])),
      @tactics.thenl(
        @tactics.repeat_tac(@tactics.conj_tac),
        @list.List(
          x.page[:6].to_owned().map(@tactics.accept_tac) +
          [width] +
          x.page[7:11].to_owned().map(@tactics.accept_tac) +
          [rw([run, arith("!(1 == 2) && !(1 == 3)")]), rw([run, arith("!(1 == 4)")])] +
          x.page[13:15].to_owned().map(@tactics.accept_tac) +
          [model],
        ),
      ),
    ]),
  )
  let rank = tf_tac(
    tm(
      ti_rank +
      " == se_rank(" +
      left +
      ",LENGTH(" +
      u.fields[9] +
      ")," +
      ti_phase +
      " == 1)",
    ),
    seq([
      rw([x.lim[4], run, thm("se_rank"), @lists.thm("LENGTH_APPEND"), n]),
      tx_assume(facts),
      @int.asm_arith_tac,
    ]),
  )
  let phase = @bool.disj1(
    run,
    tm(
      tu_next +
      " == (n : Num) && (if " +
      ti_phase +
      " == 4 { (action : Num) == 2 } else { (action : Num) == 1 })",
    ),
  )
  [end, x.lim[1], phase, x.lim[3], rank, page]
}

///|
fn tu_slide(
  x : Tick,
  take : @kernel.Thm,
  h : @kernel.Thm,
  lim : Array[@kernel.Thm],
) -> Piece raise {
  let t = tu_full()
  let nil = x.cond[0]
  let drained = @bool.mp(x.page[14], nil)
  let norm = ths([nil, drained, x.cond[2]])
  let bound = se_fields(at("se_min_le", [tu_left, tu_room]))
  let facts = tu_facts(x, take)
  let n = ts_take(tu_src, tu_k, facts)
  let full = ts_arith(
    "LENGTH(" + t.fields[9] + ") == 32768",
    facts + [n, h, bound[2], bound[3]],
  )
  let back = tx_back(x, false, t, lim.map(@simp.pure_rewrite_rule(norm)), [
    h, full,
  ])
  let total = @logic.total_g(back.safe, back.term)
  let a = parts(@kernel.concl(total))
  a[5] = tx_st(t, [])
  let target = @basics.list_mk_icomb("sl_total_g", @list.List(a))
  se_split_total(
    tf_tac(
      target,
      seq([@simp.pure_rewrite_tac(norm), @tactics.accept_tac(total)]),
    ),
  )
}

///|
fn tu_fill(x : Tick) -> @tactics.Tactic raise {
  let loop_ = tx_code()
  let t = ti_first()
  let n = "(n : Num)"
  let cond = "word_igt(" + word("word(" + n + ")") + ",word(" + ti_take + "))"
  let head = tx_walk(
    "has_input",
    loop_[18:21].to_owned(),
    tx_st(t, []),
    tx_st(t, ["wasm_bool(" + cond + ")"]),
    0,
  )
  let gt = ts_infer(at("se_signed_gt", [ti_take, n]), [
    x.req[9],
    x.req[17],
    x.lim[0],
  ])
  tx_cases(ti_take + " < " + n, (has, h) => {
    let go = tx_rewrite(head, [ts_bool(cond, has, [h], [gt])])
    if !has {
      let end = ts_num(ti_take + " == " + n, [h, x.lim[0]])
      let skip = tx_next(4, t, 1, x.cond + [end], x.lim)
      return tx_decide(3, x, go.then_(skip.only(loop_[21], z, false)))
    }
    let code = tu_code()
    let u = tu_full()
    let lim = tu_limits(x, h)
    let copy = tu_copy(x, h)
    let check = tc_checks(x, h)
    let save = tc_size(x, h)
    let test_ = "word_ilt(" +
      word("word(" + tu_next + ")") +
      ",word(" +
      n +
      "))"
    let count = tx_walk(
      "input_remaining",
      code[45:51].to_owned(),
      save.exit_(),
      tx_st(u, ["wasm_bool(" + test_ + ")"]),
      1,
      rws=[@equal.gsym(@words.thm("WORD_ADD"))],
    )
    let lt = ts_infer(at("se_signed_lt", [tu_next, n]), [
      x.req[9],
      x.req[17],
      lim[0],
    ])
    let before = copy.then_(check).then_(save)
    tx_cases(tu_next + " < " + n, (partial_, left) => {
      let arm = if partial_ {
        tu_slide(x, h, left, lim)
      } else {
        let end = ts_num(tu_next + " == " + n, [left, lim[0]])
        tx_next(4, u, 2, x.cond + [end], lim)
      }
      let decide = arm.only(
        code[51],
        if partial_ {
          "word(1)"
        } else {
          z
        },
        partial_,
      )
      let commit = tx_rewrite(count, [ts_bool(test_, partial_, [left], [lt])])
      let branch_ = before.then_(commit).then_(decide)
      tx_decide(3, x, go.then_(branch_.only(loop_[21], "word(1)", true)))
    })
  })
}
