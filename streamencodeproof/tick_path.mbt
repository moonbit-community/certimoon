// Split a traversal only where the operand stack is empty.

///|
let tx_starts : Array[Int32] = [0, 10, 14, 18, 22, 25, 29, 37]

///|
let tx_prices : Array[String] = [
  "200000000000", "200000000000", "200", "30000000000000", "200",
  "2000000001000", "2000000000100",
]

///|
let tx_req : String = "se_natives(inst,fs) && mode <= 2 && fmt <= 2 && val(p)+LENGTH(state) <= 4294967296 && val(p)+98656 <= " +
  te_mem +
  " && " +
  ti_bound +
  " && action <= 2 && (phase == 1 || (n == 0 && (if phase == 4 { action == 2 } else { action == 1 }))) && " +
  abi_allocation("src", "input") +
  " && " +
  abi_allocation("dst", "buf") +
  " && " +
  abi_allocation("table", "tab") +
  " && off+n <= LENGTH(input) && pos+cap <= LENGTH(buf) && (fmt == 2 → 8192 <= LENGTH(tab) && crc_table_ok(take(8192,tab)))" +
  " && val(src)+LENGTH(input) <= " +
  te_mem +
  " && val(dst)+LENGTH(buf) <= " +
  te_mem

///|
priv struct Tick {
  req : Array[@kernel.Thm]
  cond : Array[@kernel.Thm]
  lim : Array[@kernel.Thm]
  page : Array[@kernel.Thm]
}

///|
fn tx_assume(f : Array[@kernel.Thm]) -> @tactics.Tactic {
  seq(f.map(t => seq([@tactics.mp_tac(t), @tactics.disch_tac])))
}

///|
fn tx_rewrite(p : Piece, rules : Array[@kernel.Thm]) -> Piece raise {
  let cv = @simp.pure_rewrite_rule(ths(rules))
  { safe: cv(p.safe), term: cv(p.term), }
}

///|
fn tx_apply(rule : @kernel.Thm, tac : @tactics.Tactic) -> @kernel.Thm raise {
  @bool.mp(rule, tf_tac(@basics.dest_imp(@kernel.concl(rule)).0, tac))
}

///|
fn tx_back(
  x : Tick,
  last : Bool,
  t : Turn,
  lim : Array[@kernel.Thm],
  more : Array[@kernel.Thm],
) -> Piece raise {
  let vars = mod_args +
    se_cursor_args() +
    [ti_rank, t.took, t.sent] +
    t.tmp +
    t.fields[:11].to_owned() +
    t.fields[13:].to_owned() +
    (if last { [] } else { [tx_label(1), tx_label(2)] })
  let fact = tx_inst(
    if last {
      "se_branch_final"
    } else {
      "se_branch_slide"
    },
    vars.map(tm),
  )
  se_split_total(@bool.mp(fact, se_pack(x.req[:5].to_owned() + lim + more)))
}

///|
fn tx_finish(x : Tick) -> @tactics.Tactic raise {
  let nil = x.cond[0]
  let drained = @bool.mp(x.page[14], nil)
  let norm = @simp.pure_rewrite_rule(ths([nil, drained, x.cond[2]]))
  let lim = x.lim.map(norm)
  let back = tx_back(x, true, te_input(), lim, [x.cond[5], x.cond[3]])
  seq([
    @simp.pure_rewrite_tac(ths([nil, drained, x.cond[2]])),
    @tactics.accept_tac(tx_limit(back, tx_prices[6], x.req[0])),
  ])
}

///|
fn tx_stage(k : Int32, handler : (Tick) -> @tactics.Tactic raise) -> Unit raise {
  let code = tx_code()[tx_starts[k]:tx_starts[k + 1]].to_owned()
  let vars = mod_args + se_cursor_args() + [ti_rank]
  let post = if k == 6 { @logic.sa_false } else { ti_stage(k + 1) }
  let target = @basics.list_mk_icomb(
    "sl_total_g",
    @list.List(
      tx_env() +
      [
        tm(ti_stage(k)),
        tf_code(code),
        tm(post),
        tm(tx_labels(0)),
        tm(tx_prices[k]),
      ],
    ),
  )
  let goal = @basics.strip_forall(tm(tick_bind(vars) + tx_req)).1
  let _ = @logic.lemma_term(
    "se_traverse_" + k.to_string(),
    @bool.list_mk_forall(@list.List(vars.map(tm)), @bool.mk_imp(goal, target)),
    seq([
      gen,
      @tactics.disch_then(admit => {
        seq([
          @tactics.match_mp_tac(thm("se_total_local")),
          gen,
          @simp.pure_rewrite_tac(ths([thm("se_stage_" + k.to_string())])),
          @tactics.disch_then(
            se_open(ti_vars, h => {
              let (cond, body) = @bool.conj_pair(h)
              let (limits, point) = @bool.conj_pair(body)
              let lim = se_fields(@kernel.assume_rule(@kernel.concl(limits)))
              let page = se_fields(
                @simp.pure_rewrite_rule(ths([thm("se_page")]))(lim[5]),
              )
              let x = Tick::{
                req: se_fields(admit),
                cond: se_fields(@kernel.assume_rule(@kernel.concl(cond))),
                lim,
                page,
              }
              seq([
                @tactics.exists_tac(tx_st(ti_first(), [])),
                @tactics.thenl(
                  @tactics.conj_tac,
                  @list.List([
                    @tactics.accept_tac(point),
                    seq([
                      @tactics.assume_tac(limits),
                      @tactics.assume_tac(cond),
                      handler(x),
                    ]),
                  ]),
                ),
              ])
            }),
          ),
        ])
      }),
    ]),
    kind="theorem",
  )
}

///|
fn tx_next(
  k : Int32,
  t : Turn,
  depth : Int32,
  conditions : Array[@kernel.Thm],
  limits : Array[@kernel.Thm],
) -> Piece raise {
  let rule = tx_vars(
    tx_env() + parts(tx_st(t, [])) + [tm(ti_stage(k)), tm(tx_labels(depth))],
    thm("sl_nil_st_g"),
  )
  let safe = tx_apply(
    rule,
    seq([
      gen,
      @tactics.disch_then(m => {
        seq([
          @simp.pure_rewrite_tac(ths([thm("se_stage_" + k.to_string())])),
          se_witness(t.tuple()),
          @simp.pure_rewrite_tac(ths([thm("st")])),
          @tactics.accept_tac(
            se_pack([
              se_pack(conditions),
              se_pack(limits),
              @kernel.refl(tm("(NIL : List[Value])")),
              @kernel.refl(tm(values(t.registers()))),
              m,
            ]),
          ),
        ])
      }),
    ]),
  )
  { safe, term: @logic.term_of_bound(module_ok(), safe), }
}

///|
fn tx_report_fl(
  x : Tick,
  t : Turn,
  lc : Array[String],
  status : Int32,
  code : Array[@kernel.Term],
  depth : Int32,
  fl_reply : String,
  prove : @tactics.Tactic,
  tag~ : String = "",
) -> Piece raise {
  let regs = tm(values(lc))
  let rc = status.to_string()
  let args = mod_args +
    [ti_reply(), tx_labels(depth)] +
    se_cursor_args() +
    t.tuple()
  let call = se_split_total(
    @bool.mp(tx_inst("se_turn_report", args.map(tm) + [regs, tm(rc)]), x.req[0]),
  )
  let from = tf_st([], regs, tm(t.contents()))
  let load = tx_walk(
    "report_" + rc + tag,
    code[:4].to_owned(),
    from,
    call.entry(),
    depth,
  )
  let before = parts(call.exit_())
  let after = tm(
    if status == 2 {
      @logic.sa_false
    } else if status == 4 {
      ti_stage(2)
    } else if status == 0 {
      ti_stage(3)
    } else {
      ti_stage(5)
    },
  )
  let rule = tx_vars(
    tx_env() + before + [tm("(NIL : List[B_e])"), after, tm(tx_labels(depth))],
    thm("sl_return_st_g"),
  )
  let supply = tx_inst(
    "se_reply_ready",
    (se_cursor_args() + [t.took, t.sent, t.ph, rc] + t.fields[3:].to_owned()).map(
      tm,
    ) +
    [regs] +
    tv_heap.map(tm),
  )
  let safe = tx_apply(
    rule,
    seq([
      gen,
      @tactics.disch_then(mem => {
        let echo = tf_tac(
          @basics.mk_eq(
            tm(t.report(rc).page_fl(fl_reply)),
            tm(t.page_fl(fl_reply)),
          ),
          rw([thm("se_page")]),
        )
        let ok = tx_apply(
          supply,
          seq([@simp.pure_rewrite_tac(ths([echo])), rw([mem, x.req[5]]), prove]),
        )
        seq([
          @tactics.exists_tac(tm("(NIL : List[Value])")),
          @tactics.exists_tac(before[0]),
          rw([@lists.thm("APPEND"), ok]),
        ])
      }),
    ]),
  )
  let ret = Piece::{ safe, term: @logic.term_of_bound(module_ok(), safe), }
  load.then_(call).then_(ret)
}

///|
fn tx_report(
  x : Tick,
  t : Turn,
  lc : Array[String],
  status : Int32,
  code : Array[@kernel.Term],
  depth : Int32,
  prove : @tactics.Tactic,
) -> Piece raise {
  let rc = status.to_string()
  let fl_reply = "(if (phase : Num) == 1 && (action : Num) == 2 && (" +
    rc +
    " == 4 || " +
    t.ph +
    " == 4) { (flushes : Num)+1 } else { (flushes : Num) })"
  tx_report_fl(x, t, lc, status, code, depth, fl_reply, prove)
}

///|
fn tx_cases(
  test_ : String,
  action : (Bool, @kernel.Thm) -> @tactics.Tactic raise,
) -> @tactics.Tactic raise {
  @tactics.thenl(
    @class.asm_cases_tac(tm(test_)),
    @list.List([true, false].map(k => @tactics.pop_assum(h => action(k, h)))),
  )
}

///|
fn tx_decide(k : Int32, x : Tick, p : Piece) -> @tactics.Tactic raise {
  @tactics.accept_tac(tx_limit(p, tx_prices[k], x.req[0]))
}

///|
fn tx_cond(
  guard_ : String,
  taken : Bool,
  tac : @tactics.Tactic,
) -> @kernel.Thm raise {
  let truth = if taken { "word(1)" } else { z }
  tf_tac(
    tm("wasm_bool(" + guard_ + ") == " + truth),
    seq([rw([@wasm.thm("wasm_bool")]), tac]),
  )
}

///|
fn tx_action(x : Tick) -> @tactics.Tactic raise {
  let loop_ = tx_code()
  let t = ti_first()
  let test_ = word("word((action : Num))") + " == word(0)"
  let head = tx_walk(
    "action",
    loop_[22:24].to_owned(),
    tx_st(t, []),
    tx_st(t, ["wasm_bool(" + test_ + ")"]),
    0,
  )
  tx_cases("(action : Num) == 0", (take, h) => {
    let arm = if take {
      let reply = seq([
        rw([x.lim[0], x.lim[1], arith("!(1 == 4)"), x.lim[5]]),
        rw(x.cond + [h, arith("!(1 == 4)")]),
        @tactics.mp_tac(x.lim[3]),
        rw(x.cond + [h]),
        @int.arith_tac,
      ])
      tx_report(x, t, t.registers(), 1, tx_body(loop_[24]), 1, reply)
    } else {
      tx_next(5, t, 1, x.cond + [h], x.lim)
    }
    let chosen = arm.only(loop_[24], if take { "word(1)" } else { z }, take)
    let set = if take {
      tx_cond(
        test_,
        true,
        seq([rw([h]), @tactics.conv_tac(@words.word_reduce_conv), rw([])]),
      )
    } else {
      let eq = tf_tac(
        tm("!(" + test_ + ")"),
        seq([
          @tactics.disch_then(same => {
            let num = @equal.ap_term(tm("(val : (Word[32]) -> Num)"), same)
            seq([
              tx_assume([h, x.req[6]]),
              tp_use(at("zval", ["(action : Num)"])),
              @tactics.mp_tac(num),
              arw([]),
              @tactics.conv_tac(@words.word_reduce_conv),
              @int.asm_arith_tac,
            ])
          }),
        ]),
      )
      tx_cond(test_, false, rw([eq]))
    }
    tx_decide(4, x, tx_rewrite(head, [set]).then_(chosen))
  })
}

///|
fn tx_placed(p : Piece, depth : Int32, x : Tick) -> Piece raise {
  let q = p.instantiate([(tf_rp, ti_reply()), (tf_labs, tx_labels(depth))])
  { safe: q.safe, term: @bool.prove_hyp(x.req[0], q.term), }
}

///|
fn tx_seal(x : Tick, h : @kernel.Thm) -> Piece raise {
  let t = ti_first()
  let u = { ..t, ph: "3", }
  let regs = t.registers()
  let lc = tm(values(regs))
  let code = tx_body(tx_code()[17])
  let args = [word("p"), word("word(12)"), word("word(3)")]
  let post = seq([
    @tactics.assume_tac(h),
    @tactics.assume_tac(x.cond[1]),
    @tactics.assume_tac(arith("!(3 == 1) && !(3 == 4)")),
  ])
  let write = tf_call(
    "write",
    (args + [word("word(" + t.ph + ")")]).map(tm) + [t.frame([3])],
    lc,
  )
  let set = tx_placed(
    write.switch_view(
      tx_st(t, args),
      tf_st([], lc, tm(u.contents())),
      tf_pre(args),
      tf_post(extra=post),
    ),
    1,
    x,
  )
  let head = tx_walk(
    "set_done",
    code[:3].to_owned(),
    tx_st(t, []),
    set.entry(),
    1,
  )
  let fl_reply = "(if (phase : Num) == 1 && (action : Num) == 2 && (0 == 4 || 3 == 4) { (flushes : Num)+1 } else { (flushes : Num) })"
  let page = tf_tac(
    tm(u.page_fl(fl_reply)),
    seq([
      @tactics.mp_tac(x.lim[5]),
      rw([
        thm("se_page"),
        h,
        x.cond[1],
        arith("!(3 == 1) && !(3 == 4) && !(0 == 4) && 1 <= 3 && 3 <= 4"),
        x.cond[0],
      ]),
      @tactics.disch_tac,
      @logic.split_conjs(),
      have(
        ti_phase + " == 2 || " + ti_phase + " == 3",
        seq([tx_assume([h, x.cond[1]]), @int.asm_arith_tac]),
      ),
      @tactics.pop_assum(p23 => {
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([p23])))
      }),
      arw([]),
    ]),
  )
  let reply = seq([
    rw([x.lim[0], x.lim[1], page]),
    @tactics.mp_tac(x.req[7]),
    @tactics.mp_tac(x.lim[0]),
    @tactics.mp_tac(x.lim[2]),
    @tactics.mp_tac(x.lim[3]),
    rw([h, x.cond[1], @equal.gsym(@lists.thm("LENGTH_EQ_NIL"))]),
    @tactics.repeat_tac(@class.cond_cases_tac),
    @int.arith_tac,
  ])
  let out = tx_report(x, u, regs, 0, code[4:].to_owned(), 1, reply)
  head.then_(set).then_(out)
}

///|
fn tx_phase(x : Tick) -> @tactics.Tactic raise {
  let loop_ = tx_code()
  let t = ti_first()
  let test_ = "!(" + word("word(" + ti_phase + ")") + " == word(1))"
  let head = tx_walk(
    "phase",
    loop_[14:17].to_owned(),
    tx_st(t, []),
    tx_st(t, ["wasm_bool(" + test_ + ")"]),
    0,
  )
  tx_cases(ti_phase + " == 1", (running, h) => {
    let arm = if running {
      tx_next(3, t, 1, x.cond + [h], x.lim)
    } else {
      tx_seal(x, h)
    }
    let chosen = arm.only(
      loop_[17],
      if running {
        z
      } else {
        "word(1)"
      },
      !running,
    )
    let eq = if running {
      h
    } else {
      tf_tac(
        tm(test_),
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
    }
    let set = tx_cond(test_, !running, rw([eq]))
    tx_decide(2, x, tx_rewrite(head, [set]).then_(chosen))
  })
}
