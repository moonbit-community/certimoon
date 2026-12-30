// These six control paths end before active decoding in step_body (function 16).
// Each derives a total triple for the full body, including its unreachable suffix.

///|
#derive(Eq)
priv enum Control {
  Short
  BadState
  ShortCrc
  BadSlices
  Done
  Failed
}

///|
let sd_stops : Array[Control] = [
  Short,
  BadState,
  ShortCrc,
  BadSlices,
  Done,
  Failed,
]

///|
fn Control::keep(c : Control) -> String {
  let slices = "\{sd_slice_result(1)} == word(0)"
  match c {
    Short => sd_size_check
    BadState => "sd_verdict(\{sd_xs}) == word(0)"
    ShortCrc => "!(\{sd_crc_test} == word(0))"
    BadSlices => "!(\{slices})"
    Done => "(\{slices}) && \{sd_phase_word} == word(10)"
    Failed => "(\{slices}) && \{sd_phase_word} == word(11)"
  }
}

///|
fn Control::req(c : Control) -> String {
  match c {
    Short => sd_size_check
    BadState => sd_entry_fact.replace_all(old="(keep_ : Bool)", new="(\{c.keep()})")
    ShortCrc => sd_after_valid_fact.replace_all(old="(keep_ : Bool)", new="(\{c.keep()})")
    BadSlices | Done | Failed =>
      sd_after_crc_fact.replace_all(old="(keep_ : Bool)", new="(\{c.keep()})")
  }
}

///|
fn Control::answer(c : Control) -> String {
  match c {
    Short => "word(4294967288)"
    BadState | BadSlices => "word(4294967295)"
    ShortCrc => "word(4294967292)"
    Done => "word(0)"
    Failed => word(sd_cell_value("32"))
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
    BadState => "bad_state"
    ShortCrc => "short_crc"
    BadSlices => "bad_slices"
    Done => "done"
    Failed => "failed"
  }
  let next = if c == Done || c == Failed { sd_cleared(sd_xs) } else { sd_xs }
  exact_contract(
    18,
    sd_regs,
    sd_check_extra,
    sd_regs,
    [c.answer()],
    region(sd_checked_cells(sd_xs)),
    region(sd_checked_cells(next)),
    req=c.req(),
    name="step_" + label,
  )
}

///|
fn sd_dead_to(
  body : @kernel.Term,
  tail : Array[@kernel.Term],
  post : @kernel.Term,
) -> Piece raise {
  let a = parts(@basics.strip_forall(body).1)
  let code = @lists.mk_list(@list.List(tail), @kernel.type_of(tm("Drop")))
  let safe = normal(
    @bool.ispecl(
      @list.List(a[:5].to_owned() + [code, post, a[8]]),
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
fn sd_dead_code(body : @kernel.Term, tail : Array[@kernel.Term]) -> Piece raise {
  let a = parts(@basics.strip_forall(body).1)
  sd_dead_to(body, tail, a[7])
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
  pre_valid : Piece,
  pre_crc : Piece,
  screen : Piece,
) -> @kernel.Thm raise {
  let body = tm(f.goal())
  let a = parts(@basics.strip_forall(body).1)
  let ins = ops(f)
  let regs = sd_regs +
    Array::make(decoder_manifest.functions[18].locals.length(), "word(0)")
  let cells = sd_checked_cells(sd_xs)
  let rws = sd_gate_ruleset()
  let cut = match c {
    Short => 5
    BadState => 17
    ShortCrc => 22
    BadSlices => 27
    Done => 39
    Failed => 43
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
  let prefix_ = match c {
    BadState => pre_valid
    ShortCrc => pre_crc
    _ => screen
  }
  let sub = @list.List([
    (tm(c.keep()), tm("(keep_ : Bool)")),
    (a[4], tm("(rp : \{@logic.sassn})")),
    (a[8], tm("(labs : List[\{@logic.sassn}])")),
  ])
  let head = Piece::{
    safe: normal(@kernel.inst_rule(sub, prefix_.safe)),
    term: normal(@kernel.inst_rule(sub, prefix_.term)),
  }
  if c == BadState || c == ShortCrc || c == BadSlices {
    let ret = scalar_piece(
      f.name + "_stop",
      body,
      head.exit_(),
      [ins[cut - 1]],
      tail.entry(),
      rws~,
      vcs=[sd_early(), sd_absurd()],
    )
    return ctx.finish(f, head.then_(ret).then_(tail))
  }
  let rules = sd_reset_rules()
  if c == Done {
    let run = sd_reset(ctx, body, ins, head, c.req(), f.name, 35)
    let ret = scalar_piece(
      f.name + "_stop",
      body,
      run.exit_(),
      ins[35:39].to_owned(),
      tail.entry(),
      rws=rules,
      vcs=[sd_early(), sd_absurd()],
    )
    return ctx.finish(f, run.then_(ret).then_(tail))
  }
  // Failed: cut = 43. ins[39:42] pushes wasm_bool(phase == 11), ins[42] calls header_read(p, 32) and returns.
  let f_body = arbitrary_labels(body)
  let f_a = parts(@basics.strip_forall(f_body).1)
  let f_sub = @list.List([
    (tm(c.keep()), tm("(keep_ : Bool)")),
    (f_a[4], tm("(rp : \{@logic.sassn})")),
    (f_a[8], tm("(labs : List[\{@logic.sassn}])")),
  ])
  let f_head = Piece::{
    safe: normal(@kernel.inst_rule(f_sub, screen.safe)),
    term: normal(@kernel.inst_rule(f_sub, screen.term)),
  }
  let f_tail = sd_dead_code(f_body, ins[cut:].to_owned())
  let run = sd_reset(ctx, f_body, ins, f_head, c.req(), f.name, 39)
  let regs_f = regs.copy()
  regs_f[12] = sd_fmt_word
  regs_f[11] = sd_phase_word
  let hold_cl = (top : Array[String]) => {
    let fr = sd_keep_frame(c.req(), sd_checked_cells(sd_cleared(sd_xs)))
    @equal.rhs(
      @kernel.concl(sd_beta()(tm("st(\{values(top)},\{values(regs_f)},\{fr})"))),
    )
  }
  let t11 = "wasm_bool(\{sd_phase_word} == word(11))"
  let cmp11 = scalar_piece(
    "failed_cmp11",
    f_body,
    run.exit_(),
    ins[39:42].to_owned(),
    hold_cl([t11]),
    rws=rules,
  )
  let cl_cells = sd_checked_cells(sd_cleared(sd_xs))
  cl_cells.remove(0) |> ignore
  let frame_cl = sd_keep_frame(c.req(), cl_cells)
  let rd32 = ctx.call(
    f_body,
    "header_read",
    [word("p"), word("word(32)"), sd_cleared(sd_xs), frame_cl],
    regs_f,
  )
  let arm_ops = sd_arms(ins[42], 1)
  let rd_rws = rules +
    [
      @words.word_reduce_conv(tm("val((word(32) : Word[32]))")),
      arith("32+4 <= 140"),
      thm("sd_clear_status32"),
      thm("sd_clear_length"),
    ]
  let prep32 = scalar_piece(
    "failed_prep32",
    f_body,
    hold_cl([]),
    arm_ops[:2].to_owned(),
    rd32.entry(),
    rws=rd_rws,
    vcs=[
      seq([
        @tactics.mp_tac(at("sd_clear_length", [sd_xs])),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let ret32 = scalar_piece(
    "failed_ret32",
    f_body,
    rd32.exit_(),
    [arm_ops[3]],
    f_tail.entry(),
    rws=rd_rws,
    vcs=[
      seq([
        @tactics.mp_tac(at("sd_clear_status32", [sd_xs])),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            @int.asm_arith_tac,
            @tactics.disch_then(u => seq([rw([u]), sd_early(), arw([])])),
          ]),
        ),
      ]),
    ],
  )
  let yes_arm = prep32.then_(rd32).then_(ret32)
  let no_arm = sd_guard_pre(
    sd_dead_to(f_body, sd_arms(ins[42], 2), f_tail.entry()),
    hold_cl([]),
    tm("\{t11} == word(0)"),
    rules,
  )
  let br11 = branch(ins[42], t11, yes_arm, no_arm, f_tail.entry())
  let full = run.then_(cmp11).then_(br11).then_(f_tail)
  let safe = @kernel.inst_rule(@list.List([(a[8], f_a[8])]), full.safe)
  ctx.finish(f, { ..full, safe, })
}

///|
/// Both terminal calls and active calls pass through these stores (ops 26..34)
/// and optionally skip Done (35..38) and Failed (39..42).
fn sd_reset(
  ctx : Calls,
  body : @kernel.Term,
  ins : Array[@kernel.Term],
  head : Piece,
  req : String,
  label : String,
  stop : Int32,
) -> Piece raise {
  let regs = sd_regs +
    Array::make(decoder_manifest.functions[18].locals.length(), "word(0)")
  regs[11] = sd_phase_word
  regs[12] = sd_fmt_word
  let cells = sd_checked_cells(sd_xs)
  cells.remove(0) |> ignore
  let frame = sd_keep_frame(req, cells)
  let hold_top = (data : String, top : Array[String]) => {
    let fr = sd_keep_frame(req, sd_checked_cells(data))
    @equal.rhs(
      @kernel.concl(sd_beta()(tm("st(\{values(top)},\{values(regs)},\{fr})"))),
    )
  }
  let hold = (data : String) => hold_top(data, [])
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
    [ins[26]],
    hold(sd_xs),
    rws=rules,
    vcs=[sd_absurd()],
  )
  let args0 = scalar_piece(
    label + "_zero",
    body,
    check.exit_(),
    ins[27:30].to_owned(),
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
    ins[31:34].to_owned(),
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
  if 35 < stop {
    let skip10 = scalar_piece(
      label + "_skip_35",
      body,
      run.exit_(),
      ins[35:39].to_owned(),
      hold(sd_cleared(sd_xs)),
      rws=rules,
      vcs=[sd_absurd()],
    )
    run = run.then_(skip10)
  }
  if 39 < stop {
    let t11 = "wasm_bool(\{sd_phase_word} == word(11))"
    let cmp11 = scalar_piece(
      label + "_cmp_39",
      body,
      run.exit_(),
      ins[39:42].to_owned(),
      hold_top(sd_cleared(sd_xs), [t11]),
      rws=rules,
    )
    let yes_dead = sd_guard_pre(
      sd_dead_to(body, sd_arms(ins[42], 1), hold(sd_cleared(sd_xs))),
      hold(sd_cleared(sd_xs)),
      tm("!(\{t11} == word(0))"),
      rules,
    )
    let no_live = scalar_piece(
      label + "_skip_42",
      body,
      hold(sd_cleared(sd_xs)),
      sd_arms(ins[42], 2),
      hold(sd_cleared(sd_xs)),
      rws=rules,
    )
    let skip11 = branch(ins[42], t11, yes_dead, no_live, hold(sd_cleared(sd_xs)))
    run = run.then_(cmp11).then_(skip11)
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
  let _ = lemma(
    "sd_clear_status32",
    "∀ xs : \{bs}, 140 <= LENGTH(xs) → sd_at(\{sd_cleared("xs")},32) == sd_at(xs,32)",
    seq([
      strip,
      sd_fact("sd_write_view", [sd_xs, "0", word("word(0)")], @int.asm_arith_tac),
      sd_fact("sd_write_other32", [sd_xs, "0", word("word(0)"), "32"], @int.asm_arith_tac),
      sd_fact("sd_write_other32", ["sd_write(\{sd_xs},0,word(0))", "4", word("word(0)"), "32"], @int.asm_arith_tac),
      arw([]),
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
