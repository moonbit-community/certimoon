// Accepted calls that return in the first iteration. A short output
// slice can return NeedOutput before the encoder inspects any input.

///|
fn Piece::instantiate(
  self : Piece,
  subs : Array[(String, String)],
) -> Piece raise {
  let pairs = @list.List(subs.map(p => (tm(p.1), tm(p.0))))
  let sub = (t : @kernel.Thm) => normal(@kernel.inst_rule(pairs, t))
  { safe: sub(self.safe), term: sub(self.term), }
}

///|
fn Piece::one_trip(self : Piece) -> Piece raise {
  let a = parts(@kernel.concl(self.safe))
  let rank = tm("(rank : Num)")
  let limit = tm("0")
  let label = @basics.list_mk_icomb("CONS", @list.List([a[7], a[8]]))
  let supply = @kernel.inst_rule(@list.List([(label, a[8])]), self.safe)
  let args = a[:5].to_owned() +
    [
      @kernel.mk_abs(rank, a[5]),
      @kernel.mk_abs(rank, a[7]),
      a[6],
      a[7],
      a[8],
      limit,
      a[5],
    ]
  let rule = normal(@bool.ispecl(@list.List(args), thm("crc_loop_safe")))
  let (all, conditions) = @basics.dest_conj(
    @basics.dest_imp(@kernel.concl(rule)).0,
  )
  let (decrease, enter) = @basics.dest_conj(conditions)
  let base = seq([
    rw([thm("st")]),
    strip,
    arw([]),
    @tactics.exists_tac(limit),
    arw([]),
    @int.arith_tac,
    @logic.show_goal("rank"),
  ])
  let proved = @tactics.prove(all, @tactics.accept_tac(@bool.gen(rank, supply)))
  let safe = @bool.mp(
    rule,
    @bool.conj(
      proved,
      @bool.conj(@tactics.prove(decrease, rw([])), @tactics.prove(enter, base)),
    ),
  )
  let term = @logic.loop_term(
    module_ok(),
    @logic.total_g(supply, self.term),
    rank,
    limit,
    a[5],
    rw([]),
    base,
  )
  { safe, term, }
}

///|
priv struct FirstExit {
  // Zero denotes any accepted phase on the short output path.
  phase : Int32
  pending : Bool
  fill : Int32?
}

///|
fn FirstExit::tag(i : FirstExit) -> String {
  if i.fill is Some(fmt) {
    return ["fill_raw", "fill_zlib", "fill_gzip"][fmt]
  }
  if i.pending {
    ["need_output", "flush_continue", "flush_finish"][i.phase]
  } else {
    ["", "need_input", "drained", "done"][i.phase]
  }
}

///|
fn FirstExit::params(i : FirstExit) -> Array[String] {
  if i.phase == 0 {
    return step_regs
  }
  let args = step_regs.copy()
  args[3] = i.consumed()
  args[8] = if i.phase == 1 { z } else { "word(1)" }
  args
}

///|
fn FirstExit::vars(i : FirstExit) -> Array[String] {
  if i.fill is Some(_) {
    return validation_vars().filter(v => {
        !["act", "phase", "format", "endpos"].contains(v)
      }) +
      previous +
      ["sum0", "size0"]
  }
  let fixed = if i.phase == 0 {
    []
  } else if i.pending {
    ["n", "act", "phase"]
  } else {
    ["n", "act", "phase", "endpos"]
  }
  validation_vars().filter(v => !fixed.contains(v)) + previous
}

///|
fn FirstExit::special(i : FirstExit, x : String) -> String {
  if i.phase == 0 {
    return x
  }
  let x = if i.fill is Some(fmt) {
    x.replace_all(old=word("format"), new=word("word(\{fmt})"))
  } else {
    x
  }
  let y = x
    .replace_all(old=word("n"), new=word(i.consumed()))
    .replace_all(old=word("act"), new=word(i.params()[8]))
    .replace_all(old=word("phase"), new=word("word(\{i.phase})"))
  if i.pending {
    y
  } else {
    y.replace_all(old=word("endpos"), new=word("drainoff"))
  }
}

///|
fn FirstExit::reply(i : FirstExit) -> String {
  if i.phase == 0 {
    "word(2)"
  } else if i.phase == 1 {
    "word(1)"
  } else {
    z
  }
}

///|
fn FirstExit::base(i : FirstExit, done : Bool) -> Array[String] {
  let mem = validation_cells().map(x => i.special(x))
  if done && i.fill is Some(_) {
    mem[5] = put_cell(60, fill_len)
  }
  if done && i.phase >= 2 {
    mem[2] = put_cell(12, "word(3)")
  }
  if done && i.pending {
    mem[7] = put_cell(64, if i.phase == 0 { advanced } else { z })
    if i.phase != 0 {
      mem[6] = put_cell(68, z)
    }
  }
  mem + i.transfer(done)
}

///|
fn FirstExit::cells(i : FirstExit, done : Bool) -> Array[String] {
  let counts = if done {
    [i.consumed(), i.produced(), i.reply()]
  } else {
    previous
  }
  counts.mapi((k, v) => put_cell(reports[k], v)) + i.base(done)
}

///|
fn FirstExit::requires(i : FirstExit, ms~ : String = "ms") -> String {
  let check = i.special(verdict(0)) + " == word(0)"
  if i.fill is Some(fmt) {
    return check + " && " + fill_guard(fmt, ms)
  }
  if i.pending {
    check + " && " + i.guard_(ms)
  } else {
    check
  }
}

///|
fn FirstExit::contract(i : FirstExit) -> Contract {
  let extra = if i.fill is Some(_) {
    ["input : " + bs, "prior : " + bs]
  } else if i.pending {
    ["chunk : " + bs, "prior : " + bs]
  } else {
    []
  }
  exact_contract(
    26,
    i.vars(),
    extra,
    i.params(),
    [i.reply()],
    region(i.cells(false)),
    region(i.cells(true)),
    req=i.requires(),
    name="step_entry_" + i.tag(),
  )
}

///|
fn FirstExit::setup(i : FirstExit) -> Array[String] {
  let lc = i.params() + Array::make(17, z)
  lc[10] = if i.phase == 0 { "phase" } else { "word(\{i.phase})" }
  lc[12] = if i.fill is Some(fmt) { "word(\{fmt})" } else { "format" }
  lc[13] = "mode"
  lc[20] = "len"
  lc
}

///|
fn FirstExit::at_regs(i : FirstExit, lc : Array[String]) -> @kernel.Term raise {
  tm("st((NIL : List[Value]),\{values(lc)},\{i.keep(i.cells(false))})")
}

///|
fn exit_report(
  ctx : Calls,
  i : FirstExit,
  body : @kernel.Term,
  lc : Array[String],
  code : Array[@kernel.Term],
) -> Piece raise {
  let a = parts(@basics.strip_forall(body).1)
  let done = impossible(a, [])
  let mut start = tm(
    "st((NIL : List[Value]),\{values(lc)},\{region(i.before_report())})",
  )
  let out = []
  let last = i.phase >= 2
  if last {
    let extra = i.before_report()
    ignore(extra.remove(5))
    let args = [
      word("p"),
      word("word(12)"),
      word("word(3)"),
      word(lc[10]),
      region(extra),
    ]
    let set = ctx.call(body, "write", args, lc)
    let push = scalar_piece(
      i.tag() + "_phase",
      body,
      start,
      code[:3].to_owned(),
      set.entry(),
      rws=[thm("st")],
    )
    out.push(push.then_(set))
    start = set.exit_()
  }
  let args = ["p", i.consumed(), i.produced(), i.reply()].map(word) +
    previous.map(word) +
    [region(i.base(true))]
  let call = ctx.call(body, "report", args, lc)
  let first = if last { 4 } else { 0 }
  let load = scalar_piece(
    i.tag() + "_report",
    body,
    start,
    code[first:first + 4].to_owned(),
    call.entry(),
    rws=[thm("st")],
  )
  let ret = scalar_piece(
    i.tag() + "_status",
    body,
    call.exit_(),
    code[first + 5:].to_owned(),
    done.entry(),
    vcs=[early()],
  )
  out.rev_fold(init=load.then_(call).then_(ret), (p, x) => x.then_(p))
}

///|
fn exit_iteration(
  ctx : Calls,
  i : FirstExit,
  body : @kernel.Term,
  op : @kernel.Term,
) -> Piece raise {
  let code = @basics.dest_list(@kernel.rand(op)).to_array()
  let lc = i.setup()
  let start = i.at_regs(lc)
  let read = (k : Int32, prefix_ : Array[String]) => {
    let fr = i.cells(false)
    ignore(fr.remove(if k == 64 { 10 } else { 9 }))
    let v = if k == 64 || !i.pending { "drainoff" } else { "endpos" }
    ctx
    .call(
      body,
      "read",
      [word("p"), word("word(\{k})"), word(v), i.keep(fr)],
      lc,
      prefix=prefix_,
    )
    .frame_norm()
  }
  let drain = read(64, [])
  let begin = scalar_piece(
    i.tag() + "_begin",
    body,
    start,
    code[:2].to_owned(),
    drain.entry(),
    rws=[thm("st")],
  )
  lc[14] = "drainoff"
  let end = read(68, ["drainoff"])
  let pair = scalar_piece(
    i.tag() + "_second",
    body,
    drain.exit_(),
    code[3:6].to_owned(),
    end.entry(),
  )
  lc[17] = if i.pending { "endpos" } else { "drainoff" }
  let clean = i.at_regs(lc)
  let view = tm(se_point(lc, [], "true", i.keep(i.cells(false))))
  let arm = if i.pending {
    drain_arm(ctx, i, body, lc, parts(code[9])[1])
  } else {
    scalar_piece(i.tag() + "_skip", body, clean, [], view, rws=[thm("st")])
  }
  let choose = arm.only(
    code[9],
    if i.pending {
      "word(1)"
    } else {
      z
    },
    i.pending,
  )
  let rules = if i.pending {
    [thm("st"), @wasm.thm("wasm_bool")]
  } else {
    [
      thm("st"),
      @words.thm("WORD_ILT"),
      @int.thm("INT_LT_REFL"),
      @wasm.thm("wasm_bool"),
    ]
  }
  let empty = scalar_piece(
    i.tag() + "_empty",
    body,
    end.exit_(),
    code[7:9].to_owned(),
    choose.entry(),
    rws=rules,
  )
  let prior = begin
    .then_(drain)
    .then_(pair)
    .then_(end)
    .then_(empty)
    .then_(choose)
  let mut from = prior.exit_()
  let pieces = [prior]
  let next = i.before_report()
  let base = tm("st((NIL : List[Value]),\{values(lc)},\{region(next)})")
  let clean_view = tm(se_point(lc, [], "true", region(next)))
  let nop = scalar_piece(i.tag() + "_fallthrough", body, base, [], clean_view, rws=[
    thm("st"),
  ])
  let stop = if i.phase == 1 { 24 } else { 17 }
  let mut cut = 10
  for k in (if i.phase == 0 { [] } else { [13, 17, 21, 24] }) {
    let exit = k == stop
    let fill = k == 21 && i.fill is Some(_)
    let arm = if (k == 13 || k == 17) && i.fill is Some(_) {
      arm
    } else if fill {
      fill_arm(
        ctx,
        i,
        body,
        lc,
        @basics.dest_list(parts(code[k])[1]).to_array(),
      )
    } else if exit {
      exit_report(
        ctx,
        i,
        body,
        lc,
        @basics.dest_list(parts(code[k])[1]).to_array(),
      )
    } else {
      nop
    }
    let choose = arm.only(
      code[k],
      if exit || fill {
        "word(1)"
      } else {
        z
      },
      exit || fill,
    )
    let get = scalar_piece(
      i.tag() + "_test_\{k}",
      body,
      from,
      code[cut:k].to_owned(),
      choose.entry(),
      vcs=if k == 13 || (exit && k == 17) {
        [seq([@tactics.conv_tac(@words.word_reduce_conv), rw([])])]
      } else {
        []
      },
      rws=if i.fill is Some(_) {
        [thm("st"), @wasm.thm("wasm_bool")]
      } else {
        [
          thm("st"),
          @wasm.thm("wasm_bool"),
          @words.thm("WORD_IGT"),
          @int.thm("INT_LT_REFL"),
          @int.thm("INT_GT"),
        ]
      },
    )
    pieces.push(get.then_(choose))
    from = choose.exit_()
    cut = k + 1
    if exit {
      break
    }
  }
  let a = parts(@basics.strip_forall(body).1)
  a[7] = impossible(a, []).entry()
  let tail = impossible(a, code[cut:].to_owned())
  pieces.rev_fold(init=tail, (p, x) => x.then_(p)).one_trip()
}

///|
fn exit_body(ctx : Calls, i : FirstExit, prefix_ : Piece) -> @kernel.Thm raise {
  let f = i.contract()
  let body = arbitrary_labels(tm(f.goal()))
  let a = parts(@basics.strip_forall(body).1)
  let frame = i.keep(
    previous.mapi((k, v) => put_cell(reports[k], v)) + i.transfer(false),
  )
  let subs = [
    ("(fp : " + rty + ")", frame),
    ("(rp : " + @logic.sassn + ")", @term_syntax.print_term(a[4])),
  ]
  if i.phase != 0 {
    subs.push((word("phase"), word("word(\{i.phase})")))
    subs.push((word("act"), word(i.params()[8])))
    if i.fill is Some(fmt) {
      subs.push((word("format"), word("word(\{fmt})")))
    } else {
      subs.push((word("n"), word(z)))
    }
  }
  if !i.pending {
    subs.push((word("endpos"), word("drainoff")))
  }
  let prefix_ = prefix_.instantiate(subs).frame_norm()
  let enter = scalar_piece(
    i.tag() + "_enter",
    body,
    a[5],
    [],
    prefix_.entry(),
    rws=[thm("st")],
  )
  let code = ops(f)
  let loop_ = exit_iteration(ctx, i, body, code[53])
  let bridge = scalar_piece(
    i.tag() + "_validated",
    body,
    prefix_.exit_(),
    [],
    loop_.entry(),
    rws=[thm("st")],
  )
  let tail = dead_end(body, code[54:].to_owned())
  let run = enter.then_(prefix_).then_(bridge).then_(loop_).then_(tail)
  ctx.finish(f, restrict_labels(f, run))
}
