// Actual instruction sequences leading from an iteration to a branch or
// a Return. The only loop label is below the local If labels.

///|
fn tx_code() -> Array[@kernel.Term] raise {
  @basics.dest_list(@kernel.rand(ops(validation_contract())[59])).to_array()
}

///|
fn tx_body(op : @kernel.Term, arm~ : Int32 = 1) -> Array[@kernel.Term] raise {
  @basics.dest_list(parts(op)[arm]).to_array()
}

///|
fn tx_label(i : Int32) -> String {
  "(inner_" + i.to_string() + " : " + @logic.sassn + ")"
}

///|
fn tx_labels(depth : Int32) -> String {
  let labels = ["se_step_back(" + se_cursor() + "," + ti_rank + ")", ti_reply()]
  for k in 1..<=depth {
    labels.insert(0, tx_label(k))
  }
  "[" + labels.join(",") + "]"
}

///|
fn tx_env() -> Array[@kernel.Term] raise {
  (tf_env[:4].to_owned() + [ti_reply()]).map(tm)
}

///|
fn tx_st(t : Turn, vs : Array[String]) -> @kernel.Term raise {
  tf_st(vs, tm(values(t.registers())), tm(t.contents()))
}

///|
fn tx_vars(xs : Array[@kernel.Term], th : @kernel.Thm) -> @kernel.Thm raise {
  @bool.ispecl(@list.List(xs), th)
}

///|
fn tx_walk(
  name : String,
  ops : Array[@kernel.Term],
  from : @kernel.Term,
  until : @kernel.Term,
  depth : Int32,
  rws~ : Array[@kernel.Thm] = [],
  vcs~ : Array[@tactics.Tactic] = [],
) -> Piece raise {
  let fp = tm(tp_fp)
  let before = parts(from)
  let after = parts(until)
  let raw = (xs : Array[@kernel.Term]) => {
    @basics.list_mk_icomb("st", @list.List([xs[0], xs[1], fp]))
  }
  let goal = @basics.list_mk_icomb(
    "sl_triple_g",
    @list.List(
      tf_env.map(tm) + [raw(before), tf_code(ops), raw(after), tm(tf_labs)],
    ),
  )
  let vars = @kernel.frees(goal)
  let proof = @logic.sym_prove_term(
    "se_tick_" + name,
    @bool.list_mk_forall(vars, goal),
    [],
    vcs,
    rules=["enc_select"] + @logic.step_rules,
    rws=[thm("st"), @class.thm("ETA_AX")] + rws,
    kind="lemma",
  )
  let sub = [
    (before[2], fp),
    (tm(ti_reply()), tm(tf_rp)),
    (tm(tx_labels(depth)), tm(tf_labs)),
  ]
  let safe = @kernel.inst_rule(@list.List(sub), @bool.specl(vars, proof))
  { safe, term: @logic.term_of_bound(module_ok(), safe), }
}

///|
fn tx_limit(
  p : Piece,
  limit : String,
  native : @kernel.Thm,
) -> @kernel.Thm raise {
  let mono = tx_vars(
    parts(@kernel.concl(p.term)) + [tm(limit)],
    thm("enc_term_mono"),
  )
  let le = tf_tac(
    @basics.dest_imp(@kernel.concl(mono)).0,
    seq([@tactics.conv_tac(@calc_num.num_reduce_conv), rw([]), @int.arith_tac]),
  )
  let ok = @bool.mp(at("se_module_specs", mod_args), native)
  @bool.prove_hyp(
    ok,
    @logic.total_g(p.safe, @bool.mp(@bool.mp(mono, le), p.term)),
  )
}

///|
fn tx_branch(
  start : @kernel.Term,
  depth : Int32,
  post : @kernel.Term,
) -> Piece raise {
  let ls = tm(tx_labels(depth))
  let rule = tx_vars(
    tx_env() + parts(start) + [tm(depth.to_string()), post, ls],
    thm("sl_br_st_g"),
  )
  let need = @basics.dest_imp(@kernel.concl(rule)).0
  let nil = "(NIL : List[Value])"
  let ready = tf_tac(
    need,
    seq([
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            rw([@lists.thm("LENGTH")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
          ]),
          seq([
            gen,
            @logic.beta_goal(),
            @tactics.disch_tac,
            se_witness([nil, nil]),
            rw([@lists.thm("EL_CONS"), @lists.thm("APPEND")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            arw([]),
          ]),
        ]),
      ),
    ]),
  )
  let safe = @bool.mp(rule, ready)
  { safe, term: @logic.term_of_bound(module_ok(), safe), }
}

///|
fn tx_emit(last : Bool) -> Unit raise {
  let depth = if last { 0 } else { 2 }
  let loop_ = tx_code()
  let arm = if last {
    loop_[21:].to_owned()
  } else {
    tx_body(tx_body(loop_[17])[51])
  }
  let t = te_input()
  let name = if last { "final" } else { "slide" }
  let post = tm(if last { @logic.sa_false } else { ti_stage(3) })
  let ctx = te_context()
  let args = ctx[:3].to_owned() +
    [ti_reply(), tx_labels(depth)] +
    ctx[5:].to_owned()
  let terms = args.map(tm)
  let fact = tx_inst("se_turn_" + name, terms)
  let (conditions, total) = @basics.dest_imp(@kernel.concl(fact))
  let initial = tx_st(t, [])
  let head = tx_walk(
    name + "_args",
    arm[:4].to_owned(),
    initial,
    parts(total)[5],
    depth,
  )
  let result = parts(total)[7]
  let after = if last {
    let regs = t.registers()
    regs[12] = "word(2)"
    tf_st([], tm(values(regs)), parts(result)[2])
  } else {
    result
  }
  let back = tx_branch(after, depth, post)
  let suffix = if last {
    tx_walk("draining", arm[5:7].to_owned(), result, after, depth).then_(back)
  } else {
    back
  }
  let vars = ctx[:3].to_owned() +
    ctx[5:].to_owned() +
    (if last { [] } else { [tx_label(1), tx_label(2)] })
  let target = @basics.list_mk_icomb(
    "sl_total_g",
    @list.List(
      tx_env() +
      [initial, tf_code(arm), post, tm(tx_labels(depth)), tm("2000000000100")],
    ),
  )
  let _ = @logic.lemma_term(
    "se_branch_" + name,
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
fn tx_inst(name : String, args : Array[@kernel.Term]) -> @kernel.Thm raise {
  let proof = thm(name)
  let vars = @basics.strip_forall(@kernel.concl(proof)).0
  assert_eq(vars.length(), args.length())
  let xs = vars.to_array()
  let pairs = args.mapi((k, t) => (t, xs[k])).filter(x => x.0 != x.1)
  for k, t in args {
    if @kernel.type_of(t) != @kernel.type_of(xs[k]) {
      raise Failure(
        "specializing " +
        name +
        " " +
        @logic.show(xs[k]) +
        " with " +
        @logic.show(t),
      )
    }
  }
  @kernel.inst_rule(@list.List(pairs), @bool.specl(vars, proof))
}
