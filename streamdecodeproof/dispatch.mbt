// The only persistent control variable kept in a local is the phase.
// On every nonterminal pass the body reloads both counts and the ring
// index before choosing among stored, pending-output, and parser paths.

///|
fn sd_pass_code() -> Array[@kernel.Term] raise {
  sd_arms(sd_arms(ops(Control::Done.contract())[37], 1)[0], 1)
}

///|
fn sd_pass_regs() -> Array[String] {
  let regs = sd_dispatch_regs()
  regs[12] = word(sd_cell_value("0"))
  regs[11] = word(sd_cell_value("4"))
  regs[15] = word(sd_cell_value("60"))
  regs
}

///|
fn sd_pass_active(ctx : Calls) -> Piece raise {
  let body = sd_dispatch_context()
  let ins = sd_pass_code()
  let regs = sd_dispatch_regs()
  let memory = sd_dispatch_mem()
  let pre = sd_exp_view(regs, [], memory)
  let tests = [10, 11].map(i => "wasm_bool(\{regs[10]} == word(\{i}))")
  let active = sd_active_tests()
  let parts_ = []
  let rules = sd_exp_rws() +
    [0, 4, 60].map(i => {
      @words.word_reduce_conv(tm("val(\{word("word(\{i})")})"))
    })
  for k, test_ in tests {
    let start = 4 * k
    let no = scalar_piece("dispatch_skip_\{k}", body, pre, [], pre, rws=rules)
    let off = @bool.conjuncts_rule(@kernel.assume_rule(active)).to_array()[k]
    let on = @kernel.assume_rule(@bool.mk_neg(@kernel.concl(off)))
    let bad = @bool.mp(@bool.not_elim(on), off)
    let yes = sd_impossible(body, ins[start + 3], true, pre, pre, bad)
    let gate = branch(ins[start + 3], test_, yes, no, pre, hyp=active)
    let cmp = scalar_piece(
      "dispatch_test_\{k}",
      body,
      pre,
      ins[start:start + 3].to_owned(),
      gate.entry(),
      rws=rules,
    )
    parts_.push(cmp.then_(gate))
  }
  for k, (i, j) in [(0, 12), (4, 11), (60, 15)] {
    let start = 8 + 4 * k
    let load = ctx.call(
      body,
      "header_read",
      [word("p"), word("word(\{i})"), sd_xs, "(fp : \{rty})"],
      regs,
    )
    let arg = scalar_piece(
      "dispatch_read_\{i}",
      body,
      sd_exp_view(regs, [], memory),
      ins[start:start + 2].to_owned(),
      load.entry(),
      rws=rules,
      vcs=[@int.arith_tac],
    )
    regs[j] = word(sd_cell_value(i.to_string()))
    let save = scalar_piece(
      "dispatch_save_\{i}",
      body,
      load.exit_(),
      [ins[start + 3]],
      sd_exp_view(regs, [], memory),
      rws=rules,
    )
    parts_.push(arg.then_(load).then_(save))
  }
  assert_eq(regs, sd_pass_regs())
  let last = parts_.pop().unwrap()
  let full = parts_.rev_fold(init=last, (rest, p) => p.then_(rest))
  let prefix = @lists.mk_list(
    @list.List(ins[:20].to_owned()),
    @kernel.type_of(tm("Drop")),
  )
  assert_true(@basics.aconv(parts(@kernel.concl(full.safe))[6], prefix))
  sd_fragment_total("sd_loop_active_total", full.guarded(active))
  full
}

///|
fn sd_is_phase(k : Int32) -> String {
  "wasm_bool(\{word("r10")} == word(\{k}))"
}

///|
let sd_pending_literal = "wasm_bool(\{word(sd_cell_value("108"))} == word(1))"

///|
let sd_pending_token = "if \{sd_is_phase(8)} == word(0) { word(0) } else { \{sd_pending_literal} }"

///|
let sd_pending_copy = "if \{sd_is_phase(9)} == word(0) { \{sd_pending_token} } else { word(1) }"

///|
fn sd_copy_choice(ctx : Calls) -> Piece raise {
  let body = sd_dispatch_context()
  let regs = sd_pass_regs()
  let memory = sd_dispatch_mem()
  let pre = sd_exp_view(regs, [], memory)
  let after = (w : String) => sd_exp_view(regs, [w], memory)
  let other = sd_arms(sd_pass_code()[23], 2)
  let select = other[3]
  let not_copy = sd_arms(select, 2)
  let token = not_copy[3]
  let check = sd_arms(token, 1)
  let read = ctx.call(
    body,
    "header_read",
    [word("p"), word("word(108)"), sd_xs, "(fp : \{rty})"],
    regs,
  )
  let rules = sd_exp_rws() +
    [@words.word_reduce_conv(tm("val(\{word("word(108)")})"))]
  let args = scalar_piece(
    "pending_mode",
    body,
    pre,
    check[:2].to_owned(),
    read.entry(),
    rws=rules,
    vcs=[@int.arith_tac],
  )
  let literal = scalar_piece(
    "pending_literal",
    body,
    read.exit_(),
    check[3:].to_owned(),
    after(sd_pending_literal),
    rws=rules,
  )
  let skip = scalar_piece(
    "pending_header",
    body,
    pre,
    sd_arms(token, 2),
    after("word(0)"),
    rws=rules,
  )
  let choose = branch(
    token,
    sd_is_phase(8),
    args.then_(read).then_(literal),
    skip,
    after(sd_pending_token),
  )
  let cmp = scalar_piece(
    "pending_token",
    body,
    pre,
    not_copy[:3].to_owned(),
    choose.entry(),
    rws=rules,
  )
  let match_ = scalar_piece(
    "pending_copy",
    body,
    pre,
    sd_arms(select, 1),
    after("word(1)"),
    rws=rules,
  )
  let which = branch(
    select,
    sd_is_phase(9),
    match_,
    cmp.then_(choose),
    after(sd_pending_copy),
  )
  let head = scalar_piece(
    "pending_match",
    body,
    pre,
    other[:3].to_owned(),
    which.entry(),
    rws=rules,
  )
  let run = head.then_(which)
  let _ = lemma(
    "sd_pending_choice",
    "∀ r10 : Word[32], ∀ xs : \{bs}, !(\{word(sd_pending_copy)} == word(0)) == " +
    "(val(r10) == 9 || (val(r10) == 8 && sd_at(xs,108) == 1))",
    seq([
      gen,
      rw([thm("wasm_bool_zero")]),
      @tactics.repeat_tac(
        seq([@class.cond_cases_tac, rw([thm("wasm_bool_zero")])]),
      ),
      @tactics.rule_assum_tac(
        @simp.rewrite_rule(
          ths([@equal.gsym(@words.thm("VAL_EQ")), thm("sd_cell_val")]),
        ),
      ),
      rw([@equal.gsym(@words.thm("VAL_EQ")), thm("sd_cell_val")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      @tactics.pop_assum_list(ts => seq(ts.to_array().map(@tactics.mp_tac))),
      @tactics.conv_tac(@words.word_reduce_conv),
      @int.arith_tac,
    ]),
  )
  sd_fragment_total("sd_pending_choice_total", run)
  run
}

///|
fn sd_active_tests() -> @kernel.Term raise {
  tm([10, 11].map(i => "\{sd_is_phase(i)} == word(0)").join(" && "))
}

///|
fn Piece::with_return(self : Piece, rp : @kernel.Term) -> Piece raise {
  let sub = @list.List([(rp, tm("(rp : \{@logic.sassn})"))])
  {
    safe: normal(@kernel.inst_rule(sub, self.safe)),
    term: normal(@kernel.inst_rule(sub, self.term)),
  }
}

///|
/// Use an explicit member of a path's guard. Both arms remain in
/// the checked code, including a skipped arm with unreachable calls.
fn sd_pass_arm(
  body : @kernel.Term,
  op : @kernel.Term,
  c : String,
  yes : Bool,
  arm : Piece,
  h : @kernel.Term,
) -> Piece raise {
  let test_ = tm("\{word(c)} == word(0)")
  let cond = if yes { @bool.mk_neg(test_) } else { test_ }
  let guards = @bool.conjuncts_rule(@kernel.assume_rule(h))
  let right = guards
    .to_array()
    .filter(t => @basics.aconv(@kernel.concl(t), cond))[0]
  let contradiction = if yes {
    @bool.mp(@bool.not_elim(right), @kernel.assume_rule(test_))
  } else {
    @bool.mp(@bool.not_elim(@kernel.assume_rule(@bool.mk_neg(test_))), right)
  }
  let bad = sd_impossible(
    body,
    op,
    !yes,
    arm.entry(),
    arm.exit_(),
    contradiction,
  )
  if yes {
    branch(op, c, arm, bad, arm.exit_(), hyp=h)
  } else {
    branch(op, c, bad, arm, arm.exit_(), hyp=h)
  }
}

///|
/// In the stored branch, input starvation takes precedence over
/// backpressure. Only the fall-through branch can report status 2.
fn sd_have_stored(
  body : @kernel.Term,
  ins : Array[@kernel.Term],
  test_ : String,
  pre : @kernel.Term,
  h : @kernel.Term,
  name~ : String = "stored_available",
) -> Piece raise {
  let a = parts(@basics.strip_forall(body).1)
  let rule = @bool.ispecl(
    @list.List(
      a[:5].to_owned() +
      parts(pre) +
      [tm(word(test_)), tm("1"), tm("(NIL : List[B_e])"), pre, a[8]],
    ),
    thm("sl_br_if_st_g"),
  )
  let need = @basics.dest_imp(@kernel.concl(rule)).0
  let pass = @tactics.prove(
    @bool.mk_imp(h, need),
    seq([
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          arw([]),
          seq([
            @tactics.disch_tac,
            @tactics.match_mp_tac(thm("sl_nil_st_g")),
            rw([thm("st")]),
          ]),
        ]),
      ),
    ]),
  )
  let safe = normal(
    @simp.rewrite_rule(ths([@lists.thm("APPEND")]))(
      @bool.mp(rule, @bool.undisch(pass)),
    ),
  )
  let step = Piece::{ safe, term: @logic.term_of_bound(module_ok(), safe), }
  scalar_piece(
    name,
    body,
    pre,
    ins[:3].to_owned(),
    step.entry(),
    rws=sd_exp_rws(),
  ).then_(step)
}

///|
fn sd_back_pressure(
  ctx : Calls,
  pass : Piece,
  choice : Piece,
  stored : Bool,
) -> Unit raise {
  let code = ops(Control::Done.contract())
  let block = sd_arms(code[37], 1)[0]
  let ins = sd_pass_code()
  let top = ins[23]
  let other = sd_arms(top, 2)
  let arm = if stored { sd_arms(top, 1) } else { sd_arms(other[4], 1) }
  let regs = sd_pass_regs()
  let status = "word(2)"
  let post = sd_exp_view(
    regs,
    [status],
    sd_owned(sd_publish(sd_xs, "r10", status)),
  )
  let (vars, t) = @basics.strip_forall(sd_dispatch_context())
  let a = parts(t)
  a[4] = post
  a[7] = tm(@logic.sa_false)
  let body = @bool.list_mk_forall(
    vars,
    @basics.list_mk_icomb("sl_triple_g", @list.List(a)),
  )
  let name = if stored { "stored_full" } else { "pending_full" }
  let check = if stored { 7 } else { 3 }
  let op = arm[check]
  let eq = (x : String) => "\{word(x)} == word(0)"
  let full = "wasm_bool(\{word("cap")} == \{regs[11]})"
  let have = "wasm_bool(\{word("n")} == \{regs[12]})"
  let raw = sd_is_phase(4)
  let h = if stored {
    tm("!(\{eq(raw)}) && \{eq(have)} && !(\{eq(full)})")
  } else {
    tm("\{eq(raw)} && !(\{eq(sd_pending_copy)}) && !(\{eq(full)})")
  }
  let report = sd_publish_arm(
    ctx,
    body,
    sd_arms(op, 1),
    regs,
    "r10",
    status,
    name,
  )
  let ret = sd_return_piece(body, report, status)
  let gate = sd_pass_arm(body, op, full, true, ret, h)
  let pre = report.entry()
  let cmp = scalar_piece(
    name + "_check",
    body,
    pre,
    arm[check - 3:check].to_owned(),
    gate.entry(),
    rws=sd_exp_rws(),
  )
  let stop = cmp
    .then_(gate)
    .then_(sd_dead_code(body, arm[check + 1:].to_owned()))
  let selected = if stored {
    sd_have_stored(body, arm, have, pre, h).then_(stop)
  } else {
    let select = sd_pass_arm(body, other[4], sd_pending_copy, true, stop, h)
    choice.with_return(post).then_(select)
  }
  let test_ = sd_pass_arm(body, top, raw, stored, selected, h)
  let begin = scalar_piece(
    name + "_dispatch",
    body,
    pre,
    ins[20:23].to_owned(),
    test_.entry(),
    rws=sd_exp_rws(),
  )
  let dead = sd_dead_code(body, ins[24:].to_owned())
  let run = pass
    .with_return(post)
    .then_(begin)
    .then_(test_)
    .then_(dead)
    .block(@kernel.rand(parts(block)[0]))
  assert_true(
    @basics.aconv(parts(@kernel.concl(run.safe))[6], parts(code[37])[1]),
    msg=name,
  )
  let exit = run.guarded(h).guarded(sd_active_tests())
  sd_fragment_total("sd_" + name + "_total", exit)
  sd_last_pass(name, exit, sd_dead_code(body, code[38:].to_owned()))
}

///|
/// For a pass that must exit, the loop label is unreachable. Instantiate
/// it with false, giving the body a rank of zero. Check the concrete
/// Loop and its complete suffix, including dead instructions after a
/// return, before recording an execution bound.
fn sd_last_pass(name : String, pass : Piece, suffix : Piece) -> Unit raise {
  let labs = "(labs : List[\{@logic.sassn}])"
  let run = pass.specialize([("CONS((\{@logic.sa_false}),\{labs})", labs)])
  let intro = seq([
    rw([thm("st")]),
    gen,
    @tactics.disch_tac,
    @logic.split_conjs(),
    arw([]),
    @tactics.exists_tac(tm("0")),
    arw([]),
    @int.arith_tac,
  ])
  let loop_ = run.ranked(
    "sd_" + name + "_exit",
    "rank",
    "0",
    @term_syntax.print_term(run.entry()),
    rw([]),
    intro,
  )
  let all = loop_.then_(suffix)
  let code = ops(Control::Done.contract())
  let expected = @lists.mk_list(
    @list.List(code[37:].to_owned()),
    @kernel.type_of(tm("Drop")),
  )
  assert_true(
    @basics.aconv(parts(@kernel.concl(all.safe))[6], expected),
    msg=name,
  )
  sd_fragment_total("sd_" + name + "_exit_total", all)
}
