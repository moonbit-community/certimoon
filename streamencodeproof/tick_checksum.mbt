// The checksum is committed before the size and block counters. Keep
// the old counters and every byte outside the checksum cell framed.

///|
fn tc_sum(t : Turn) -> String {
  "se_sum(" + se_cfg[0] + "," + t.accepted() + ")"
}

///|
fn tc_mid() -> @kernel.Term raise {
  ts_cell(tu_copied().frame([9]), [put_cell(36, tc_sum(tu_sized()))])
}

///|
fn tc_regs() -> @kernel.Term raise {
  tm(values(tu_copied().registers()))
}

///|
fn tc_state(vs : Array[String]) -> @kernel.Term raise {
  tf_st(vs, tc_regs(), tc_mid())
}

///|
fn tc_equation(fmt : Int32, eq : @kernel.Thm) -> @kernel.Thm raise {
  let s = tc_sum(tu_copied())
  let new_ = tc_sum(tu_sized())
  let updated = if fmt == 0 {
    s
  } else if fmt == 1 {
    "word(adler32_seed_update(val(" + s + ")," + tu_part + "))"
  } else {
    "crc32_public(" + s + "," + tu_part + ")"
  }
  let adler = @bool.mp(
    at("zval", ["adler32(" + ti_first().accepted() + ")"]),
    at("store_adler_bound", [ti_first().accepted()]),
  )
  tf_tac(
    tm(updated + " == " + new_),
    rw([
      tu_add(),
      thm("se_sum"),
      eq,
      arith("!(0 == 1) && !(0 == 2) && !(1 == 2) && !(2 == 1)"),
      adler,
      thm("se_adler_append"),
      thm("se_crc_append"),
    ]),
  )
}

///|
fn tc_plain(fmt : @kernel.Thm) -> Piece raise {
  let t = tu_copied()
  let rule = tx_vars(
    tx_env() + parts(tx_st(t, [])) + [tc_state([]), tm(tx_labels(3))],
    thm("sl_nil_st_g"),
  )
  let sum = tc_equation(0, fmt)
  let safe = tx_apply(
    rule,
    seq([
      gen,
      rw([thm("st"), thm("se_contents")]),
      @logic.beta_goal(),
      rw([@equal.sym(sum)] + se_stars()),
    ]),
  )
  { safe, term: @logic.term_of_bound(module_ok(), safe), }
}

///|
fn tc_call(
  x : Tick,
  take : @kernel.Thm,
  fmt : Int32,
  eq : @kernel.Thm,
) -> Piece raise {
  let t = tu_copied()
  let lc = tc_regs()
  let adler = fmt == 1
  let name = if adler { "adler" } else { "crc" }
  let depth = if adler { 2 } else { 3 }
  let op = tu_code()[30]
  let code = tx_body(if adler { op } else { tx_body(op, arm=2)[3] })
  let prefix_ = [word("p"), word("word(36)")]
  let seed = tc_sum(t)
  let result = tc_sum(tu_sized())
  let load = ts_read(x, t, 9, seed, depth, prefix_)
  let get = tx_walk(
    name + "_seed",
    code[:4].to_owned(),
    tx_st(t, []),
    load.entry(),
    depth,
  )
  let facts = tu_facts(x, take)
  let off = word("word(" + tu_i + ")")
  let len = word("word(" + tu_k + ")")
  let tab = word("table")
  let args = [seed, word("src"), off]
  let span = tu_split(facts)
  let sum = tc_equation(fmt, eq)
  let (update, need, params) = if adler {
    let frame = ts_cell(t.frame([31]), tu_input())
    let addr = "word_add(" + word("src") + "," + off + ")"
    let call = tf_call(
      "update",
      (args + [addr, tu_part, "32768", "true"]).map(tm) + [frame],
      lc,
      prefix=prefix_,
    )
    (call, facts + span + [sum], args + [len])
  } else {
    let frame = ts_cell(t.frame([31, 33]), [
      "pts(val(" + tab + ")+8192,drop(8192," + se_step_args[5] + "))",
    ])
    let good = se_fields(@bool.mp(x.req[19], eq))
    let suffix = @bool.mp(
      at("se_input_split", [se_step_args[5], "val(" + tab + ")", "8192"]),
      good[0],
    )
    let shape = @simp.pure_rewrite_rule(ths([thm("crc_table_ok")]))(good[1])
    let call = tf_call(
      "crc_slice",
      (args + [len, tab, input_arg]).map(tm) + [frame],
      lc,
      prefix=prefix_,
    )
    let req = facts +
      [
        sum,
        suffix,
        shape,
        x.req[16],
        good[0],
        span[4],
        ts_infer(at("zval", [tu_i]), facts),
      ]
    (call, req, args + [len, tab])
  }
  let top = tx_st(t, prefix_ + params)
  let entry = tx_st(t, prefix_ + [result])
  let result_stack = seq([
    arw([]),
    @tactics.repeat_tac(@tactics.conj_tac),
    tp_cells([]),
  ])
  let trans = ts_call(
    x,
    depth,
    update,
    top,
    entry,
    params,
    need,
    seq([arw([]), ts_copy_pre([])]),
    result_stack,
  )
  let k = if adler { 8 } else { 9 }
  let pushed = tx_walk(
    name + "_slice",
    code[5:k].to_owned(),
    load.exit_(),
    top,
    depth,
  )
  let save = tf_call(
    "write",
    (prefix_ + [result, seed]).map(tm) + [t.frame([9])],
    lc,
  )
  let set = tx_placed(
    save.switch_view(entry, tc_state([]), tf_pre(prefix_ + [result]), tf_post()),
    depth,
    x,
  )
  get.then_(load).then_(pushed).then_(trans).then_(set)
}

///|
fn tc_checks(x : Tick, take : @kernel.Thm) -> Piece raise {
  let t = tu_copied()
  let code = tu_code()
  let op = code[30]
  let inner = tx_body(op, arm=2)
  let test_ = (k : Int32) => {
    word("word(" + se_cfg[0] + ")") + " == word(" + k.to_string() + ")"
  }
  let check = (k : Int32, ops : Array[@kernel.Term]) => {
    tx_walk(
      "format_" + k.to_string(),
      ops,
      tx_st(t, []),
      tx_st(t, ["wasm_bool(" + test_(k) + ")"]),
      k,
    )
  }
  let one = check(1, code[27:30].to_owned())
  let two = check(2, inner[:3].to_owned())
  let goal = @basics.list_mk_icomb(
    "sl_total_g",
    @list.List(
      tx_env() +
      [
        tx_st(t, []),
        tf_code(code[27:31].to_owned()),
        tc_state([]),
        tm(tx_labels(1)),
        tm("10000000000"),
      ],
    ),
  )
  let facts = tu_facts(x, take)
  let val_ = ts_infer(at("zval", [tu_k]), facts)
  let run = (fmt : Int32, eq : @kernel.Thm) => {
    let wrap = (body : Piece, k : Int32, pre : Piece, b : @kernel.Term) => {
      let choose = fmt == k
      let arm = body.only(b, if choose { "word(1)" } else { z }, choose)
      let guard_ = tx_cond(
        test_(k),
        choose,
        seq([rw([eq]), @tactics.conv_tac(@words.word_reduce_conv), rw([])]),
      )
      tx_rewrite(pre, [guard_]).then_(arm)
    }
    let action = if fmt == 0 { tc_plain(eq) } else { tc_call(x, take, fmt, eq) }
    let test_two = if fmt == 1 {
      action
    } else {
      wrap(action, 2, two, inner[3])
    }
    let piece = wrap(test_two, 1, one, op)
    let mono = tx_vars(
      parts(@kernel.concl(piece.term)) + [tm("10000000000")],
      thm("enc_term_mono"),
    )
    let upper = tx_apply(
      mono,
      seq([
        rw([val_]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        tx_assume(facts),
        @int.asm_arith_tac,
      ]),
    )
    @tactics.accept_tac(@logic.total_g(piece.safe, @bool.mp(upper, piece.term)))
  }
  let cases = @bool.mp(at("se_tick_formats", [se_cfg[0]]), x.req[2])
  se_split_total(
    tf_tac(
      goal,
      @tactics.disj_cases_then2(
        eq => run(0, eq),
        @tactics.disj_cases_then2(eq => run(1, eq), eq => run(2, eq)),
      )(cases),
    ),
  )
}

///|
fn tc_before(params : Array[String]) -> @tactics.Tactic raise {
  seq([
    gen,
    @logic.beta_goal(),
    rw([thm("st")]),
    @logic.beta_goal(),
    strip,
    se_witness([values(params)]),
    arw([@lists.thm("APPEND")]),
    @tactics.first_x_assum(f => {
      if @logic.head_name(@kernel.concl(f)) == "star" {
        seq([@tactics.mp_tac(f), rw(se_stars())])
      } else {
        @tactics.no_tac
      }
    }),
  ])
}

///|
fn tc_size(x : Tick, take : @kernel.Thm) -> Piece raise {
  let code = tu_code()
  let t = tu_copied()
  let u = tu_sized()
  let v = tu_full()
  let lc = tc_regs()
  let old = word("word(LENGTH(" + t.accepted() + "))")
  let size = word("word(LENGTH(" + u.accepted() + "))")
  let i = word("p")
  let head = [i, word("word(40)")]
  let frame = ts_cell(t.frame([9, 10]), [put_cell(36, tc_sum(u))])
  let get = tf_call("read", (head + [old]).map(tm) + [frame], lc, prefix=head)
  let push = tx_walk(
    "size_read",
    code[31:35].to_owned(),
    tc_state([]),
    tc_state(head + head),
    1,
  )
  let read = tx_placed(
    get.switch_view(
      tc_state(head + head),
      tc_state(head + [old]),
      tc_before(head),
      tf_post(),
    ),
    1,
    x,
  )
  let args = head + [size]
  let put = tf_call("write", (args + [old]).map(tm) + [frame], lc)
  let interim = tf_st([], lc, tm(u.contents()))
  let write = tx_placed(
    put.switch_view(tc_state(args), interim, tc_before(args), tf_post()),
    1,
    x,
  )
  let actual = word("word_add(" + old + ",word(" + tu_k + "))")
  let plus = tx_walk(
    "size_add",
    code[36:38].to_owned(),
    read.exit_(),
    tc_state(head + [actual]),
    1,
  )
  let len = ts_take(tu_src, tu_k, tu_facts(x, take))
  let adjust = tf_tac(
    tm(actual + " == " + size),
    seq([
      rw([tu_add()]),
      rw([@lists.thm("LENGTH_APPEND"), @words.thm("WORD_ADD"), len]),
    ]),
  )
  let n = word("word(" + tu_raw + "+" + tu_k + ")")
  let final_ = [i, word("word(60)"), n]
  let raw = tf_call(
    "write",
    (final_ + [word("word(" + tu_raw + ")")]).map(tm) + [u.frame([15])],
    lc,
  )
  let commit = tx_placed(
    raw.switch_view(
      tf_st(final_, lc, tm(u.contents())),
      tf_st([], lc, tm(v.contents())),
      tf_pre(final_),
      seq([
        gen,
        @logic.beta_goal(),
        rw([thm("st"), @lists.thm("APPEND")]),
        strip,
        arw([thm("se_contents")]),
        @logic.beta_goal(),
        tp_cells([len]),
      ]),
    ),
    1,
    x,
  )
  let count = tx_walk(
    "length_add",
    code[39:44].to_owned(),
    interim,
    commit.entry(),
    1,
    rws=[@equal.gsym(@words.thm("WORD_ADD")), @arith.thm("ADD_SYM")],
  )
  push
  .then_(read)
  .then_(tx_rewrite(plus, [adjust]))
  .then_(write)
  .then_(count)
  .then_(commit)
}

///|
fn tc_formats() -> Unit raise {
  let _ = lemma(
    "se_tick_formats", "∀ fmt : Num, fmt <= 2 → fmt == 0 || fmt == 1 || fmt == 2",
    @int.arith_tac,
  )
}
