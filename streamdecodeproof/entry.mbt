// Reuse the checked slice guards and the two counter stores for the
// active entry. The scratch contents and all unrelated regions are
// framed throughout the dictionary copy and its two header updates.

///|
fn sd_entry_context(proto : Contract) -> @kernel.Term raise {
  let (vars, t) = @basics.strip_forall(arbitrary_labels(tm(proto.goal())))
  let a = parts(t)
  let rp = tm("(rp : \{@logic.sassn})")
  a[4] = rp
  a[7] = rp
  @bool.list_mk_forall(
    vars,
    @bool.mk_forall(rp, @basics.list_mk_icomb("sl_triple_g", @list.List(a))),
  )
}

///|
fn sd_boot_regs() -> Array[String] {
  let regs = sd_body_regs.map(word) +
    Array::make(decoder_manifest.functions[13].locals.length(), word("word(0)"))
  regs[10] = word("rphase")
  regs
}

///|
fn sd_dict_frame(xs : String, omit~ : Array[Int32] = []) -> String {
  let cells = [
    "pts(val(\{word("p")}),\{xs})",
    "pts(val(\{word("dict")}),\{sd_bulk_ys})",
    sd_length_cell("dict", sd_dict_len),
  ]
  let parts = []
  for i, el in cells {
    if !omit.contains(i) {
      parts.push(el)
    }
  }
  sd_keep_frame("\{sd_dict_limit} && \{sd_dict_ms}", parts)
}

///|
fn sd_dict_written() -> String {
  "sd_write(sd_write(\{sd_dict_after(sd_xs)},56,\{sd_dict_k}),60,\{sd_dict_pos})"
}

///|
fn sd_dict_copy(
  ctx : Calls,
  body : @kernel.Term,
  ins : Array[@kernel.Term],
) -> Piece raise {
  let regs = sd_boot_regs()
  let memory = sd_dict_frame(sd_xs)
  let start = sd_exp_view(regs, [], memory)
  let take = ctx.call(
    body,
    "length",
    [word("dict"), sd_dict_len, sd_dict_frame(sd_xs, omit=[2])],
    regs,
  )
  let rules = sd_exp_rws() +
    [8192, 56, 60].map(i => {
      @words.word_reduce_conv(tm("val((word(\{i}) : Word[32]))"))
    })
  let first = scalar_piece(
    "dict_args",
    body,
    start,
    ins[:1].to_owned(),
    take.entry(),
    rws=rules,
  ).then_(take)
  regs[19] = sd_dict_len
  let empty = sd_exp_view(regs, [], memory)
  let op = ins[5]
  let yes = scalar_piece(
    "dict_long",
    body,
    empty,
    sd_arms(op, 1),
    sd_exp_view(regs, ["word(32768)"], memory),
    rws=rules,
  )
  let no = scalar_piece(
    "dict_short",
    body,
    empty,
    sd_arms(op, 2),
    sd_exp_view(regs, [sd_dict_len], memory),
    rws=rules,
  )
  let check = branch(
    op,
    sd_dict_test,
    yes,
    no,
    sd_exp_view(regs, [sd_dict_k], memory),
  )
  let choose = scalar_piece(
    "dict_compare",
    body,
    first.exit_(),
    ins[2:5].to_owned(),
    check.entry(),
    rws=rules,
  ).then_(check)
  regs[14] = sd_dict_k
  let copy = ctx.call(
    body,
    "copy_slice_entry",
    sd_dict_args + [sd_xs, sd_bulk_ys, sd_dict_frame(sd_xs, omit=[0, 1])],
    regs,
  )
  let bounds = seq([
    sd_fact(
      "sd_dict_bounds",
      [word("p"), word("dict"), sd_xs, sd_bulk_ys, "(ms : Num)"],
      arw([]),
    ),
    arw([]),
    @int.asm_arith_tac,
  ])
  let load = scalar_piece(
    "dict_copy",
    body,
    choose.exit_(),
    ins[6:14].to_owned(),
    copy.entry(),
    rws=rules,
    vcs=[bounds],
  ).then_(copy)
  let fr = sd_dict_frame(sd_xs, omit=[0])
  let updated = sd_dict_after(sd_xs)
  let put = ctx.call(
    body,
    "write_at",
    [word("p"), word("word(56)"), sd_dict_k, updated, fr],
    regs,
  )
  let n = seq([
    sd_fact("sd_dict_written", [sd_xs, sd_bulk_ys], arw([])),
    @int.asm_arith_tac,
  ])
  let count = scalar_piece(
    "dict_hist",
    body,
    load.exit_(),
    ins[15:18].to_owned(),
    put.entry(),
    rws=rules,
    vcs=[n],
  ).then_(put)
  let pos = ctx.call(
    body,
    "write_at",
    [
      word("p"),
      word("word(60)"),
      word(sd_dict_pos),
      "sd_write(\{updated},56,\{sd_dict_k})",
      fr,
    ],
    regs,
  )
  let at = seq([
    sd_fact("sd_dict_written", [sd_xs, sd_bulk_ys], arw([])),
    sd_fact("sd_write_view", [updated, "56", sd_dict_k], @int.asm_arith_tac),
    @int.asm_arith_tac,
  ])
  let index = scalar_piece(
    "dict_pos",
    body,
    count.exit_(),
    ins[19:24].to_owned(),
    pos.entry(),
    rws=rules,
    vcs=[at],
  ).then_(pos)
  let finish = scalar_piece(
    "dict_return",
    body,
    index.exit_(),
    [],
    sd_exp_view(regs, [], sd_dict_frame(sd_dict_written())),
    rws=rules,
  )
  first.then_(choose).then_(load).then_(count).then_(index).then_(finish)
}

///|
fn sd_fragment_total(name : String, proof : Piece) -> Unit raise {
  let table = @kernel.assume_rule(tm(native_fact))
  let ok = @bool.mp(@bool.spec_all(thm("sd_module_specs")), table)
  let result = @bool.gen_all(
    @bool.disch(
      @kernel.concl(table),
      @bool.prove_hyp(ok, @logic.total_g(proof.safe, proof.term)),
    ),
  )
  assert_true(@kernel.hyp(result).is_empty(), msg=name)
  @logic.record(name, result, kind="theorem")
}

///|
fn sd_active_entry(ctx : Calls, screen : Piece) -> Unit raise {
  let proto = exact_contract(
    13,
    sd_body_regs + ["rphase"],
    sd_check_extra + ["ys : " + bs],
    sd_body_regs,
    [],
    "fp",
    "fp",
  )
  let body = sd_entry_context(proto)
  let verdict = "(\{sd_slice_result(0)} == word(0)) && !(\{sd_phase_word} == word(11)) && !(\{sd_phase_word} == word(10))"
  let conditions = sd_entry_fact.replace_all(
    old="(keep_ : Bool)",
    new="(\{verdict})",
  )
  let sub = @list.List([(tm(verdict), tm("(keep_ : Bool)"))])
  let pass = Piece::{
    safe: normal(@kernel.inst_rule(sub, screen.safe)),
    term: normal(@kernel.inst_rule(sub, screen.term)),
  }
  let reset = sd_reset(
    ctx,
    body,
    ops(proto),
    pass,
    conditions,
    "step_active",
    29,
  )
  sd_fragment_total("sd_active_reset_total", reset)
  let init = sd_arms(ops(proto)[32], 1)
  let dict = sd_dict_copy(ctx, body, sd_arms(init[1], 1))
  sd_fragment_total("sd_dictionary_total", dict)
  let ins = ops(proto)
  assert_eq(@logic.head_name(ins[37]), "Loop")
  let before_loop = @lists.mk_list(
    @list.List(ins[:37].to_owned()),
    @kernel.type_of(tm("Drop")),
  )
  for path in [Existing, Empty, Seeded] {
    let seeded = path.seed(ctx, body, ins, dict)
    let first = path.checked(body, reset, seeded)
    assert_true(
      @basics.aconv(parts(@kernel.concl(first.safe))[6], before_loop),
      msg=path.name(),
    )
    sd_fragment_total("sd_entry_" + path.name() + "_total", first)
  }
}

///|
fn sd_known_arm(
  body : @kernel.Term,
  op : @kernel.Term,
  c : String,
  yes : Bool,
  arm : Piece,
  guard_ : @kernel.Term,
) -> Piece raise {
  let wrong = tm(
    if yes {
      "\{word(c)} == word(0)"
    } else {
      "!(\{word(c)} == word(0))"
    },
  )
  let bad = @bool.undisch(
    @bool.undisch(
      @class.taut(@bool.mk_imp(guard_, @bool.mk_imp(wrong, tm("false")))),
    ),
  )
  let other = sd_impossible(body, op, !yes, arm.entry(), arm.exit_(), bad)
  if yes {
    branch(op, c, arm, other, arm.exit_(), hyp=guard_)
  } else {
    branch(op, c, other, arm, arm.exit_(), hyp=guard_)
  }
}

///|
#derive(Eq)
priv enum StartPath {
  Existing
  Empty
  Seeded
}

///|
fn StartPath::name(path : StartPath) -> String {
  match path {
    Existing => "resume"
    Empty => "empty"
    Seeded => "seeded"
  }
}

///|
fn StartPath::guard_(path : StartPath) -> String {
  let eq = "wasm_bool(\{word("rphase")} == word(1)) == word(0)"
  let none = "\{word("has")} == word(0)"
  match path {
    Existing => eq
    Empty => "!(\{eq}) && \{none}"
    Seeded => "!(\{eq}) && !(\{none})"
  }
}

///|
fn StartPath::seed(
  path : StartPath,
  ctx : Calls,
  body : @kernel.Term,
  ins : Array[@kernel.Term],
  dict : Piece,
) -> Piece raise {
  let guard_ = tm(path.guard_())
  let name = "entry_" + path.name()
  let regs = sd_boot_regs()
  let code = sd_arms(ins[32], 1)
  let before = dict.entry()
  let rules = sd_exp_rws() +
    [@words.word_reduce_conv(tm("val((word(20) : Word[32]))"))]
  let data = if path == Seeded { sd_dict_written() } else { sd_xs }
  let skip = () => {
    scalar_piece(name + "_skip", body, before, [], before, rws=rules)
  }
  let active = if path == Existing {
    skip()
  } else {
    let invoke = sd_known_arm(
      body,
      code[1],
      word("has"),
      path == Seeded,
      if path == Seeded {
        dict
      } else {
        skip()
      },
      guard_,
    )
    let decide = scalar_piece(
      name + "_flag",
      body,
      before,
      [code[0]],
      invoke.entry(),
      rws=rules,
    )
    if path == Seeded {
      regs[19] = sd_dict_len
      regs[14] = sd_dict_k
    }
    regs[10] = word("word(2)")
    let phase = scalar_piece(
      name + "_phase",
      body,
      invoke.exit_(),
      code[2:].to_owned(),
      sd_exp_view(regs, [], sd_dict_frame(data)),
      rws=rules,
    )
    decide.then_(invoke).then_(phase)
  }
  let gate = sd_known_arm(
    body,
    ins[32],
    "wasm_bool(\{word("rphase")} == word(1))",
    path != Existing,
    active,
    guard_,
  )
  let intro = scalar_piece(
    name + "_test",
    body,
    before,
    ins[29:32].to_owned(),
    gate.entry(),
    rws=rules,
  )
  let eof = ctx.call(
    body,
    "write_at",
    [
      word("p"),
      word("word(20)"),
      word("eof"),
      data,
      sd_dict_frame(sd_xs, omit=[0]),
    ],
    regs,
  )
  let room = if path == Seeded {
    let copy = sd_dict_after(sd_xs)
    seq([
      sd_fact("sd_dict_written", [sd_xs, sd_bulk_ys], arw([])),
      sd_fact("sd_write_view", [copy, "56", sd_dict_k], @int.asm_arith_tac),
      sd_fact(
        "sd_write_view",
        ["sd_write(\{copy},56,\{sd_dict_k})", "60", word(sd_dict_pos)],
        @int.asm_arith_tac,
      ),
      @int.asm_arith_tac,
    ])
  } else {
    @int.asm_arith_tac
  }
  let args = scalar_piece(
    name + "_eof",
    body,
    gate.exit_(),
    ins[33:36].to_owned(),
    eof.entry(),
    rws=rules,
    vcs=[room],
  )
  let ready = sd_exp_view(
    regs,
    [],
    sd_dict_frame("sd_write(\{data},20,\{word("eof")})"),
  )
  let start = scalar_piece(
    name + "_ready",
    body,
    eof.exit_(),
    [],
    ready,
    rws=rules,
  )
  intro.then_(gate).then_(args).then_(eof).then_(start).guarded(guard_)
}

///|
fn Piece::specialize(
  self : Piece,
  pairs : Array[(String, String)],
) -> Piece raise {
  let subs = @list.List(pairs.map(pair => (tm(pair.0), tm(pair.1))))
  {
    safe: normal(@kernel.inst_rule(subs, self.safe)),
    term: normal(@kernel.inst_rule(subs, self.term)),
  }
}

///|
/// At the boundary between the prefix and the optional copy the state
/// already contains zero counters. Exchange the borrowed length cells
/// with the dictionary cells in the frame. Keep the initial state as
/// the witness for the state allocation's original length.
fn StartPath::checked(
  path : StartPath,
  body : @kernel.Term,
  reset : Piece,
  after : Piece,
) -> Piece raise {
  let guard_ = path.guard_().replace_all(old=word("rphase"), new=sd_phase_word)
  let frame = "(fp : \{rty})"
  let dict = sd_dict_frame(sd_xs, omit=[0])
  let saved = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{guard_}) && (\{dict})(gs,ms,h)"
  let prefix_ = reset.specialize([(saved, frame)])
  let rest = region(sd_checked_cells(sd_xs)[1:].to_owned())
  let seed = after.specialize([
    (rest, frame),
    (sd_cleared(sd_xs), sd_xs),
    (sd_phase_word, word("rphase")),
  ])
  let room = seq([
    sd_fact("sd_clear_length", [sd_xs], @int.asm_arith_tac),
    arw(sd_stars()),
    @int.asm_arith_tac,
  ])
  let join = scalar_piece(
    "entry_" + path.name() + "_frame",
    body,
    prefix_.exit_(),
    [],
    seed.entry(),
    rws=sd_exp_rws(),
    vcs=[room],
  )
  prefix_.then_(join).then_(seed)
}
