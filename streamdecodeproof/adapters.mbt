///|
fn ops(f : Contract) -> Array[@kernel.Term] raise {
  @basics.dest_list(@wasm.code_of_wat(decoder_manifest.functions[f.index].wat)).to_array()
}

///|
fn word(s : String) -> String {
  "(\{s} : Word[32])"
}

///|
fn put_cell(off : Int32, x : String) -> String {
  "pts(val(word_add((p : Word[32]),word(\{off}))),serialise_i32(\{word(x)}))"
}

///|
let reports : Array[Int32] = [12, 32]

///|
let counters : Array[String] = ["phase", "status"]

///|
let previous : Array[String] = ["phase0", "status0"]

///|
fn report_contract() -> Contract {
  let params = ["p"] + counters
  let mem = (xs : Array[String]) => {
    region(xs.mapi((i, x) => put_cell(reports[i], x)))
  }
  exact_contract(
    29,
    params + previous,
    [],
    params,
    ["status"],
    mem(previous),
    mem(counters),
  )
}

///|
fn Piece::entry(self : Piece) -> @kernel.Term raise {
  @logic.triple_l_terms(@kernel.concl(self.safe)).0
}

///|
fn Piece::exit_(self : Piece) -> @kernel.Term raise {
  @logic.triple_l_terms(@kernel.concl(self.safe)).2
}

///|
fn report_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let body = tm(f.goal())
  let a = parts(@basics.strip_forall(body).1)
  let instructions = ops(f)
  let regs = ["p"] + counters
  let cells = previous.mapi((i, x) => put_cell(reports[i], x))
  let mut from = a[5]
  let steps = []
  for i, off in reports {
    let fr = region(cells[:i].to_owned() + cells[i + 1:].to_owned())
    let args = [
      word("p"),
      word("word(\{off})"),
      word(counters[i]),
      word(previous[i]),
      fr,
    ]
    let write = ctx.call(body, "put_entry", args, regs)
    let load = scalar_piece(
      "report_args_\{i}",
      body,
      from,
      instructions[4 * i:4 * i + 3].to_owned(),
      write.entry(),
    )
    steps.push(load.then_(write))
    from = write.exit_()
    cells[i] = put_cell(off, counters[i])
  }
  let last = scalar_piece(
    "report_result",
    body,
    from,
    instructions[8:].to_owned(),
    a[7],
  )
  ctx.finish(f, steps[0].then_(steps[1]).then_(last))
}

///|
fn end_contract() -> Contract {
  let mem = region([put_cell(16, "last")])
  exact_contract(
    23,
    ["p", "last"],
    [],
    ["p"],
    ["if last == word(1) { word(10) } else { word(2) }"],
    mem,
    mem,
  )
}

///|
fn end_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let body = tm(f.goal())
  let a = parts(@basics.strip_forall(body).1)
  let ins = ops(f)
  let read = ctx.call(
    body,
    "read",
    [word("p"), word("word(16)"), word("last"), "(fp : \{rty})"],
    ["p"],
    prefix=["word(10)", "word(2)"],
  )
  let head = scalar_piece(
    "end_args",
    body,
    a[5],
    ins[:4].to_owned(),
    read.entry(),
  )
  let tail = scalar_piece(
    "end_result",
    body,
    read.exit_(),
    ins[5:].to_owned(),
    a[7],
    rws=[
      thm("wasm_bool_zero"),
      @class.taut(
        tm("(if !b { (x : Word[32]) } else { y }) == (if b { y } else { x })"),
      ),
    ],
  )
  ctx.finish(f, head.then_(read).then_(tail))
}

///|
let sd_adv_offsets : Array[Int32] = [56, 60, 4, 40]

///|
let sd_adv_names : Array[String] = ["hist", "pos", "made", "total"]

///|
fn sd_adv_word(i : Int32) -> String {
  let sum = "word_add(\{word(sd_adv_names[i])},\{word("n")})"
  match i {
    0 => "if word_igt(\{sum},word(32768)) { word(32768) } else { \{sum} }"
    1 => "word_and(\{sum},word(32767))"
    _ => sum
  }
}

///|
fn advance_contract() -> Contract {
  let before = region(
    sd_adv_offsets.mapi((i, k) => put_cell(k, sd_adv_names[i])),
  )
  let after = region(sd_adv_offsets.mapi((i, k) => put_cell(k, sd_adv_word(i))))
  exact_contract(
    24,
    ["p", "n"] + sd_adv_names,
    [],
    ["p", "n"],
    [],
    before,
    after,
  )
}

///|
fn advance_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let body = tm(f.goal())
  let a = parts(@basics.strip_forall(body).1)
  let ins = ops(f)
  let regs = ["p", "n", "word(0)"]
  let cells = sd_adv_offsets.mapi((i, k) => put_cell(k, sd_adv_names[i]))
  let mut from = a[5]
  let mut start = 0
  let pieces = []
  for i, k in sd_adv_offsets {
    let off = word("word(\{k})")
    let frame = region(cells[:i].to_owned() + cells[i + 1:].to_owned())
    let before = word(sd_adv_names[i])
    let data = word(sd_adv_word(i))
    let read = ctx.call(body, "read", [word("p"), off, before, frame], regs, prefix=[
      "p", off,
    ])
    let load = scalar_piece(
      "advance_load_\{k}",
      body,
      from,
      ins[start:start + 4].to_owned(),
      read.entry(),
    )
    if i == 0 {
      regs[2] = "word_add(\{word("hist")},\{word("n")})"
    }
    let write = ctx.call(
      body,
      "put_entry",
      [word("p"), off, data, before, frame],
      regs,
    )
    let end_ = start + [11, 9, 7, 7][i]
    let calc = scalar_piece(
      "advance_sum_\{k}",
      body,
      read.exit_(),
      ins[start + 5:end_].to_owned(),
      write.entry(),
      rws=[thm("wasm_bool_zero")],
    )
    pieces.push(load.then_(read).then_(calc).then_(write))
    cells[i] = put_cell(k, data)
    from = write.exit_()
    start = end_ + 1
  }
  let last = scalar_piece(
    "advance_result",
    body,
    from,
    ins[start:].to_owned(),
    a[7],
  )
  ctx.finish(f, pieces.rev_fold(init=last, (tail, piece) => piece.then_(tail)))
}
