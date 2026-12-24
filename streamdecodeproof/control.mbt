// These four paths end before the parsing loop. Each derives a total
// triple for the original body, including its unreachable suffix.

///|
#derive(Eq)
priv enum Control {
  Short
  Reject
  Failed
  Done
}

///|
let sd_stops : Array[Control] = [Short, Reject, Failed, Done]

///|
fn Control::check(c : Control) -> String {
  let screen = "\{sd_slice_result(0)} == word(0)"
  match c {
    Short => sd_size_check
    Reject => "!(\{screen})"
    Failed => "(\{screen}) && \{sd_phase_word} == word(11)"
    Done => "(\{screen}) && \{sd_phase_word} == word(10)"
  }
}

///|
fn Control::req(c : Control) -> String {
  if c == Short {
    return sd_size_check
  }
  sd_entry_fact.replace_all(old="(keep_ : Bool)", new="(\{c.check()})")
}

///|
fn Control::answer(c : Control) -> String {
  match c {
    Short => "word(4294967288)"
    Reject | Failed => "word(4294967295)"
    Done => "word(0)"
  }
}

///|
fn sd_cleared(data : String) -> String {
  "sd_write(sd_write(\{data},0,word(0)),4,word(0))"
}

///|
fn Control::contract(c : Control) -> Contract {
  let label = match c {
    Short => "undersized"
    Reject => "rejected"
    Failed => "failed"
    Done => "done"
  }
  let next = if c == Short || c == Reject { sd_xs } else { sd_cleared(sd_xs) }
  exact_contract(
    13,
    sd_body_regs,
    sd_check_extra,
    sd_body_regs,
    [c.answer()],
    region(sd_checked_cells(sd_xs)),
    region(sd_checked_cells(next)),
    req=c.req(),
    name="step_" + label,
  )
}

///|
fn sd_dead_code(body : @kernel.Term, tail : Array[@kernel.Term]) -> Piece raise {
  let a = parts(@basics.strip_forall(body).1)
  let code = @lists.mk_list(@list.List(tail), @kernel.type_of(tm("Drop")))
  let safe = normal(
    @bool.ispecl(
      @list.List(a[:5].to_owned() + [code, a[7], a[8]]),
      thm("sl_false_g"),
    ),
  )
  let empty = @basics.list_mk_icomb(
    "sl_term",
    @list.List(
      a[1:4].to_owned() + [parts(@kernel.concl(safe))[5], code, tm("0")],
    ),
  )
  {
    safe,
    term: @tactics.prove(
      empty,
      rw(["sl_term", "keep", "lift", "star"].map(thm)),
    ),
  }
}

///|
fn sd_early() -> @tactics.Tactic raise {
  seq([
    @tactics.exists_tac(tm("(NIL : List[Value])")),
    rw([@lists.thm("APPEND")]),
  ])
}

///|
fn sd_control_body(
  ctx : Calls,
  f : Contract,
  c : Control,
  prefix_ : Piece,
) -> @kernel.Thm raise {
  let body = tm(f.goal())
  let a = parts(@basics.strip_forall(body).1)
  let ins = ops(f)
  let regs = sd_body_regs +
    Array::make(decoder_manifest.functions[13].locals.length(), "word(0)")
  let cells = sd_checked_cells(sd_xs)
  let rws = sd_gate_ruleset()
  let cut = match c {
    Short => 5
    Reject => 13
    Failed => 25
    Done => 29
  }
  let tail = sd_dead_code(body, ins[cut:].to_owned())
  if c == Short {
    cells.remove(1) |> ignore
    let frame = sd_keep_frame(sd_size_check, cells)
    let call = ctx.call(
      body,
      "length",
      [word("p"), word("word(LENGTH(\{sd_xs}))"), frame],
      regs,
    )
    let load = scalar_piece(
      "undersized_load",
      body,
      a[5],
      ins[:1].to_owned(),
      call.entry(),
      rws~,
    )
    let ret = scalar_piece(
      "undersized_stop",
      body,
      call.exit_(),
      ins[2:cut].to_owned(),
      tail.entry(),
      rws~,
      vcs=[sd_early(), sd_absurd()],
    )
    return ctx.finish(f, load.then_(call).then_(ret).then_(tail))
  }
  let sub = @list.List([
    (tm(c.check()), tm("(keep_ : Bool)")),
    (a[4], tm("(rp : \{@logic.sassn})")),
    (a[8], tm("(labs : List[\{@logic.sassn}])")),
  ])
  let head = Piece::{
    safe: normal(@kernel.inst_rule(sub, prefix_.safe)),
    term: normal(@kernel.inst_rule(sub, prefix_.term)),
  }
  if c == Reject {
    let ret = scalar_piece(
      "screen_reject_stop",
      body,
      head.exit_(),
      [ins[12]],
      tail.entry(),
      rws~,
      vcs=[sd_early(), sd_absurd()],
    )
    return ctx.finish(f, head.then_(ret).then_(tail))
  }
  let run = sd_reset(ctx, body, ins, head, c.req(), f.name, cut - 4)
  let rules = sd_reset_rules()
  let ret = scalar_piece(
    f.name + "_stop",
    body,
    run.exit_(),
    ins[cut - 4:cut].to_owned(),
    tail.entry(),
    rws=rules,
    vcs=[sd_early(), sd_absurd()],
  )
  ctx.finish(f, run.then_(ret).then_(tail))
}

///|
/// Both terminal calls and active calls pass through these stores.
/// Stop just before the selected return or before dictionary setup.
fn sd_reset(
  ctx : Calls,
  body : @kernel.Term,
  ins : Array[@kernel.Term],
  head : Piece,
  req : String,
  label : String,
  stop : Int32,
) -> Piece raise {
  let regs = sd_body_regs +
    Array::make(decoder_manifest.functions[13].locals.length(), "word(0)")
  let cells = sd_checked_cells(sd_xs)
  regs[10] = sd_phase_word
  cells.remove(0) |> ignore
  let frame = sd_keep_frame(req, cells)
  let hold = (data : String) => {
    let fr = sd_keep_frame(req, sd_checked_cells(data))
    tm("st(NIL,\{values(regs)},\{fr})")
  }
  let clear = (data : String, k : String) => {
    ctx.call(
      body,
      "write_at",
      [word("p"), word("word(\{k})"), word("word(0)"), data, frame],
      regs,
    )
  }
  let low = clear(sd_xs, "0")
  let high = clear("sd_write(\{sd_xs},0,word(0))", "4")
  let rules = sd_reset_rules()
  let check = scalar_piece(
    label + "_pass",
    body,
    head.exit_(),
    [ins[12]],
    hold(sd_xs),
    rws=rules,
    vcs=[sd_absurd()],
  )
  let args0 = scalar_piece(
    label + "_zero",
    body,
    check.exit_(),
    ins[13:16].to_owned(),
    low.entry(),
    rws=rules,
    vcs=[@int.asm_arith_tac],
  )
  let length4 = seq([
    @tactics.mp_tac(at("sd_write_view", [sd_xs, "0", word("word(0)")])),
    @int.asm_arith_tac,
  ])
  let args4 = scalar_piece(
    label + "_again",
    body,
    low.exit_(),
    ins[17:20].to_owned(),
    high.entry(),
    rws=rules,
    vcs=[length4],
  )
  let mut run = head
    .then_(check)
    .then_(args0)
    .then_(low)
    .then_(args4)
    .then_(high)
  for i in [21, 25] {
    if i >= stop {
      break
    }
    let skip = scalar_piece(
      label + "_skip_\{i}",
      body,
      run.exit_(),
      ins[i:i + 4].to_owned(),
      hold(sd_cleared(sd_xs)),
      rws=rules,
      vcs=[sd_absurd()],
    )
    run = run.then_(skip)
  }
  run
}

///|
fn sd_absurd() -> @tactics.Tactic {
  @tactics.first_x_assum(t => {
    @logic.solve(
      seq([
        @tactics.mp_tac(t),
        arw([]),
        @tactics.conv_tac(@words.word_reduce_conv),
        rw([]),
      ]),
    )
  })
}

///|
fn sd_clear_rules() -> Unit raise {
  let add = @arith.thm("ADD_CLAUSES")
  let drop = @wasm.thm("drop")
  let _ = lemma(
    "sd_drop_twice",
    "∀ n : Num, ∀ xs : \{bs}, ∀ i : Num, drop(n,drop(i,xs)) == drop(i+n,xs)",
    seq([
      @nums.induct_tac,
      rw([drop, add]),
      @lists.list_induct_tac,
      @nums.induct_tac,
      arw([drop, add]),
    ]),
  )
  let suc4 = "SUC(SUC(SUC(SUC(0))))"
  let suc8 = suc4.replace_all(old="0", new=suc4)
  let zeros = lemma(
    "sd_serial_zero",
    "serialise_i32(word(0)) == REPLICATE(4,(word(0) : Word[8]))",
    seq([
      rw([
        @wasm.thm("serialise_i32"),
        @words.thm("VAL_WORD_0"),
        arith("4 == \{suc4}"),
        @wasm.thm("le_bytes"),
        @lists.thm("REPLICATE"),
      ]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
  let _ = lemma(
    "sd_clear_view",
    "∀ xs : \{bs}, \{sd_cleared("xs")} == APPEND(REPLICATE(8,(word(0) : Word[8])),drop(8,xs))",
    seq([
      rw([
        thm("sd_write"),
        zeros,
        @wasm.thm("take"),
        drop,
        @lists.thm("APPEND"),
        arith("4 == \{suc4}"),
        arith("8 == \{suc8}"),
        @lists.thm("REPLICATE"),
      ]),
      rw([thm("sd_drop_twice")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "sd_clear_length",
    "∀ xs : \{bs}, 8 <= LENGTH(xs) → LENGTH(\{sd_cleared("xs")}) == LENGTH(xs)",
    seq([
      rw([
        thm("sd_clear_view"),
        @lists.thm("LENGTH_APPEND"),
        @lists.thm("LENGTH_REPLICATE"),
        thm("length_drop"),
      ]),
      @int.arith_tac,
    ]),
  )
}

///|
fn sd_reset_rules() -> Array[@kernel.Thm] raise {
  sd_gate_ruleset() +
  [
    @words.thm("VAL_WORD_0"),
    @words.word_reduce_conv(tm("val((word(4) : Word[32]))")),
    @words.word_reduce_conv(tm("((word(10) : Word[32]) == word(11))")),
    thm("sd_room"),
  ]
}
