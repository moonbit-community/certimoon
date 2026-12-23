// Consume a complete nonempty input slice in Running. Filling the last
// byte of a block is legal. Only *more* input triggers nonfinal emit.

///|
fn FirstExit::consumed(i : FirstExit) -> String {
  if i.fill is Some(_) {
    "n"
  } else {
    z
  }
}

///|
let input_arg : String = "(input : " + bs + ")"

///|
let fill_from = "val(word_add(\{word("src")},\{word("i")}))"

///|
let fill_offset = "word_add(\{word("rawlen")},word(33024))"

///|
let fill_to = "val(word_add(\{word("p")},\{fill_offset}))"

///|
let fill_len = "word_add(\{word("n")},\{word("rawlen")})"

///|
let fill_size = "word_add(\{word("size0")},\{word("n")})"

///|
let fill_part = "take(val(\{word("n")}),drop(val(\{word("i")}),\{input_arg}))"

///|
let fill_src = "pts(val(\{word("src")}),\{input_arg})"

///|
let input_before = "pts(val(\{word("src")}),take(val(\{word("i")}),\{input_arg}))"

///|
let input_after = "pts(\{fill_from}+val(\{word("n")}),drop(val(\{word("n")}),drop(val(\{word("i")}),\{input_arg})))"

///|
let space_left = "word_sub(\{word("word(32768)")},\{word("rawlen")})"

///|
let input_limits : String = "val(\{word("i")})+val(\{word("n")}) <= LENGTH(\{input_arg}) && " +
  "\{fill_from} == val(\{word("src")})+val(\{word("i")})"

///|
fn fill_rules() -> Unit raise {
  let vars = "∀ src : Word[32], ∀ i : Word[32], ∀ n : Word[32], ∀ input : \{bs}, "
  let split = lemma(
    "se_input_split",
    "∀ xs : \{bs}, ∀ b : Num, ∀ m : Num, m <= LENGTH(xs) → " +
    "pts(b,xs) == star(pts(b,take(m,xs)),pts(b+m,drop(m,xs)))",
    seq([
      strip,
      @tactics.mp_tac(at("bulk_join", ["(xs : " + bs + ")", "(m : Num)"])),
      @tactics.disch_then(t => {
        @tactics.conv_tac(
          @equal.land_conv(@equal.rand_conv(_ => @equal.sym(t))),
        )
      }),
      @simp.asm_simp_tac(ths([thm("pts_split"), thm("length_take")])),
    ]),
  )
  let _ = lemma(
    "se_input_focus",
    vars +
    input_limits +
    " → " +
    "\{fill_src} == star(\{input_before},star(pts(\{fill_from},\{fill_part}),\{input_after})) && LENGTH(\{fill_part}) == val(n)",
    seq([
      strip,
      have("val(\{word("i")}) <= LENGTH(\{input_arg})", @int.asm_arith_tac),
      have(
        "val(\{word("n")}) <= LENGTH(drop(val(\{word("i")}),\{input_arg}))",
        seq([rw([thm("length_drop")]), @int.asm_arith_tac]),
      ),
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List([
            tm(input_arg),
            tm("val(" + word("src") + ")"),
            tm("val(" + word("i") + ")"),
          ]),
          split,
        ),
      ),
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List(
            [
              "drop(val(" + word("i") + ")," + input_arg + ")",
              fill_from,
              "val(" + word("n") + ")",
            ].map(tm),
          ),
          split,
        ),
      ),
      arw([]),
      strip,
      @simp.asm_simp_tac(ths([thm("length_take")])),
    ]),
  )
}

///|
fn fill_guard(fmt : Int32, ms : String) -> String {
  let k = "val(\{word("n")})"
  let n = word("n")
  let left = space_left
  let req = [
    "word_igt(\{n},word(0))",
    "(if !word_igt(\{left},\{n}) { \{left} } else { \{n} }) == \{n}",
    input_limits,
    "LENGTH(\{input_arg}) < 2147483648",
    "val(\{word("src")})+LENGTH(\{input_arg}) <= 4294967296",
    "LENGTH((prior : \{bs})) == \{k}",
    "\{fill_to}+\{k} <= 4294967296",
    "\{fill_from}+\{k} <= 4294967296",
    "\{fill_to}+\{k} <= \{ms}",
    "\{fill_from}+\{k} <= \{ms}",
  ]
  if fmt == 2 {
    req.push("val(\{word("tab")})+8192 <= 4294967296")
  }
  req.join(" && ")
}

///|
fn fill_sum(fmt : Int32) -> String {
  let seed = word("sum0")
  if fmt == 1 {
    "word(adler32_seed_update(val(\{seed}),\{fill_part}))"
  } else if fmt == 2 {
    "crc32_public(\{seed},\{fill_part})"
  } else {
    "sum0"
  }
}

///|
fn fill_cells(fmt : Int32, done : Bool) -> Array[String] {
  let out = if done { fill_part } else { "(prior : " + bs + ")" }
  let cells = [
    put_cell(36, if done { fill_sum(fmt) } else { "sum0" }),
    put_cell(40, if done { fill_size } else { "size0" }),
    "pts(\{fill_to},\{out})",
    fill_src,
  ]
  if fmt == 2 {
    cells.push("pts(val(\{word("tab")}),words_bytes(crc_slices))")
  }
  cells
}

///|
fn fill_live(fmt : Int32, cells : Array[String]) -> String {
  "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{fill_guard(fmt,"ms")}) && (\{region(cells)})(gs,ms,h)"
}

///|
fn focus_slice() -> @tactics.Tactic raise {
  seq([
    apply_fact("se_input_focus", [word("src"), word("i"), word("n"), input_arg]),
    arw([@words.thm("WORD_VAL")] + se_stars()),
    @tactics.repeat_tac(@tactics.conj_tac),
    @tactics.first(
      @list.List([
        @logic.solve(
          @tactics.first_x_assum(t => {
            if @logic.head_name(@kernel.concl(t)) != "star" {
              return @tactics.no_tac
            }
            seq([@tactics.mp_tac(t), arw(se_stars())])
          }),
        ),
        @int.asm_arith_tac,
      ]),
    ),
  ])
}

///|
fn fill_arm(
  ctx : Calls,
  i : FirstExit,
  body : @kernel.Term,
  lc : Array[String],
  ops : Array[@kernel.Term],
) -> Piece raise {
  let label = i.tag()
  let start = i.at_regs(lc)
  let cells = i.cells(false)
  let readframe = cells.copy()
  ignore(readframe.remove(8))
  let length = ctx
    .call(
      body,
      "read",
      [word("p"), word("word(60)"), word("rawlen"), i.keep(readframe)],
      lc,
      prefix=["p"],
    )
    .frame_norm()
  let get = scalar_piece(
    label + "_rawlen",
    body,
    start,
    ops[:3].to_owned(),
    length.entry(),
    rws=[thm("st")],
  )
  lc[18] = "rawlen"
  lc[20] = "i"
  lc[22] = "n"
  lc[14] = "n"
  let fr = cells[:18].to_owned() +
    cells[20:].to_owned() +
    [input_before, input_after]
  let copy = ctx
    .call(
      body,
      "copy",
      [
        word("p"),
        fill_offset,
        word("src"),
        word("i"),
        word("n"),
        "(prior : " + bs + ")",
        fill_part,
        i.keep(fr),
      ],
      lc,
    )
    .frame_norm()
  let rules = [
    thm("st"),
    @words.thm("WORD_ADD_0"),
    @words.thm("WORD_SUB_0"),
    thm("wasm_bool_zero"),
  ]
  let pick = scalar_piece(
    label + "_slice",
    body,
    length.exit_(),
    ops[4:26].to_owned(),
    copy.entry(),
    rws=rules,
    vcs=[focus_slice()],
  )
  cells[18] = "pts(\{fill_to},\{fill_part})"
  let copied = tm("st((NIL : List[Value]),\{values(lc)},\{i.keep(cells)})")
  let restore = scalar_piece(
    label + "_restore",
    body,
    copy.exit_(),
    [],
    copied,
    rws=rules,
    vcs=[focus_slice()],
  )
  let prefix_ = get.then_(length).then_(pick).then_(copy).then_(restore)
  fill_tail(ctx, i, body, lc, ops, cells, prefix_)
}

///|
fn fill_tail(
  ctx : Calls,
  i : FirstExit,
  body : @kernel.Term,
  lc : Array[String],
  ops : Array[@kernel.Term],
  cells : Array[String],
  prefix_ : Piece,
) -> Piece raise {
  let label = i.tag()
  let fmt = i.fill.unwrap()
  let check = fill_checksum(ctx, i, body, lc, cells, ops[30])
  let choose = scalar_piece(
    label + "_format",
    body,
    prefix_.exit_(),
    ops[27:30].to_owned(),
    check.entry(),
    rws=[thm("st"), @wasm.thm("wasm_bool")],
    vcs=if fmt == 1 { [] } else { [reduce_test()] },
  )
  let write = (
    off : Int32,
    slot : Int32,
    prior : String,
    next : String,
    load : Bool,
  ) => {
    let fr = cells.copy()
    ignore(fr.remove(slot))
    let args = [word("p"), word("word(\{off})")]
    if load {
      ctx.call(body, "read", args + [word(prior), region(fr)], lc, prefix=[
        "p",
        "word(\{off})",
      ])
    } else {
      cells[slot] = put_cell(off, next)
      ctx.call(body, "write", args + [word(next), word(prior), region(fr)], lc)
    }
  }
  let size = write(40, 17, "size0", fill_size, true)
  let before = scalar_piece(
    label + "_size",
    body,
    check.exit_(),
    ops[31:35].to_owned(),
    size.entry(),
    rws=[thm("st")],
  )
  let save = write(40, 17, "size0", fill_size, false)
  let advance = scalar_piece(
    label + "_isize",
    body,
    size.exit_(),
    ops[36:38].to_owned(),
    save.entry(),
  )
  let set = write(60, 8, "rawlen", fill_len, false)
  let count = scalar_piece(
    label + "_count",
    body,
    save.exit_(),
    ops[39:44].to_owned(),
    set.entry(),
  )
  lc[9] = "n"
  let here = tm("st((NIL : List[Value]),\{values(lc)},\{region(cells)})")
  let out = tm(se_point(lc, [], "true", region(cells)))
  let skip = scalar_piece(label + "_stop", body, here, [], out, rws=[thm("st")]).only(
    ops[51],
    z,
    false,
  )
  let done = scalar_piece(
    label + "_accepted",
    body,
    set.exit_(),
    ops[45:51].to_owned(),
    skip.entry(),
    rws=[
      thm("st"),
      @words.thm("WORD_ADD_0"),
      @words.thm("WORD_ILT"),
      @int.thm("INT_LT_REFL"),
      @wasm.thm("wasm_bool"),
    ],
  )
  prefix_
  .then_(choose)
  .then_(check)
  .then_(before)
  .then_(size)
  .then_(advance)
  .then_(save)
  .then_(count)
  .then_(set)
  .then_(done)
  .then_(skip)
}

///|
fn reduce_test() -> @tactics.Tactic raise {
  seq([@tactics.conv_tac(@words.word_reduce_conv), rw([])])
}

///|
fn fill_checksum(
  ctx : Calls,
  i : FirstExit,
  body : @kernel.Term,
  lc : Array[String],
  cells : Array[String],
  op : @kernel.Term,
) -> Piece raise {
  let fmt = i.fill.unwrap()
  let label = i.tag()
  let start = tm("st((NIL : List[Value]),\{values(lc)},\{i.keep(cells)})")
  let other = @basics.dest_list(parts(op)[2]).to_array()
  let inner = if fmt == 1 { op } else { other[3] }
  let chosen = if fmt == 0 {
    let end = tm(se_point(lc, [], "true", region(cells)))
    scalar_piece(label + "_raw", body, start, [], end, rws=[thm("st")]).only(
      inner, z, false,
    )
  } else {
    let code = @basics.dest_list(parts(inner)[1]).to_array()
    let rest = cells.copy()
    ignore(rest.remove(16))
    let head = [word("p"), word("word(36)")]
    let seed = ctx
      .call(body, "read", head + [word("sum0"), i.keep(rest)], lc, prefix=[
        "p", "word(36)",
      ])
      .frame_norm()
    let get = scalar_piece(
      label + "_seed",
      body,
      start,
      code[:4].to_owned(),
      seed.entry(),
      rws=[thm("st")],
    )
    let part = cells[:19].to_owned()
    let args = ["sum0", "src", "i"].map(word)
    let update = if fmt == 1 {
      ctx
      .call(
        body,
        "update",
        args +
        [
          "word_add(\{word("src")},\{word("i")})",
          fill_part,
          "2147483648",
          "true",
          i.keep(part + [input_before, input_after]),
        ],
        lc,
        prefix=["p", "word(36)"],
      )
      .frame_norm()
    } else {
      ctx.call(
        body,
        "crc_slice",
        args + [word("n"), word("tab"), input_arg, region(part)],
        lc,
        prefix=["p", "word(36)"],
      )
    }
    let len = if fmt == 1 { 8 } else { 9 }
    let args_ = scalar_piece(
      label + "_checksum",
      body,
      seed.exit_(),
      code[5:len].to_owned(),
      update.entry(),
      rws=[thm("arr")],
      vcs=if fmt == 1 { [focus_slice()] } else { [] },
    )
    let save = ctx.call(
      body,
      "write",
      head + [word(fill_sum(fmt)), word("sum0"), region(rest)],
      lc,
    )
    let seal = scalar_piece(
      label + "_write_sum",
      body,
      update.exit_(),
      [],
      save.entry(),
      rws=[thm("arr")],
      vcs=if fmt == 1 { [focus_slice()] } else { [] },
    )
    cells[16] = put_cell(36, fill_sum(fmt))
    get
    .then_(seed)
    .then_(args_)
    .then_(update)
    .then_(seal)
    .then_(save)
    .only(inner, "word(1)", true)
  }
  if fmt == 1 {
    return chosen
  }
  let match_ = scalar_piece(
    label + "_gzip",
    body,
    start,
    other[:3].to_owned(),
    chosen.entry(),
    rws=[thm("st"), @wasm.thm("wasm_bool")],
    vcs=if fmt == 2 { [] } else { [reduce_test()] },
  )
  match_.then_(chosen).only(op, z, false)
}
