// The pending slice is copied before any consumer of src runs. Frame the
// untouched prefix and suffix separately, including at zero capacity.

///|
let pending_address = "word_add(\{word("drainoff")},word(65792))"

///|
let unread = "word_sub(\{word("endpos")},\{word("drainoff")})"

///|
let drain_count = "(if word_igt(\{unread},\{word("cap")}) { \{word("cap")} } else { \{unread} })"

///|
let advanced = "word_add(\{word("drainoff")},\{drain_count})"

///|
let chunk_dst = "val(word_add(\{word("dst")},\{word("j")}))"

///|
let chunk_src = "val(word_add(\{word("p")},\{pending_address}))"

///|
fn FirstExit::produced(i : FirstExit) -> String {
  if i.pending {
    drain_count
  } else {
    z
  }
}

///|
fn FirstExit::transfer(i : FirstExit, done : Bool) -> Array[String] {
  if i.fill is Some(fmt) {
    return fill_cells(fmt, done)
  }
  if !i.pending {
    return []
  }
  let old = if done { "chunk" } else { "prior" }
  ["pts(\{chunk_dst},(\{old} : \{bs}))", "pts(\{chunk_src},(chunk : \{bs}))"]
}

///|
fn FirstExit::guard_(i : FirstExit, ms : String) -> String {
  let left = "word_ilt(\{advanced},\{word("endpos")})"
  let k = "val(\{drain_count})"
  [
    "word_ilt(\{word("drainoff")},\{word("endpos")})",
    if i.phase == 0 {
      left
    } else {
      "!" + left
    },
    "LENGTH((chunk : \{bs})) == \{k}",
    "LENGTH((prior : \{bs})) == \{k}",
    "\{chunk_dst}+\{k} <= 4294967296",
    "\{chunk_src}+\{k} <= 4294967296",
    "\{chunk_dst}+\{k} <= \{ms}",
    "\{chunk_src}+\{k} <= \{ms}",
  ].join(" && ")
}

///|
fn FirstExit::keep(i : FirstExit, cells : Array[String]) -> String {
  if i.fill is Some(fmt) {
    return fill_live(fmt, cells)
  }
  if !i.pending {
    return region(cells)
  }
  "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{i.guard_("ms")}) && (\{region(cells)})(gs,ms,h)"
}

///|
fn FirstExit::before_report(i : FirstExit) -> Array[String] {
  let cells = i.cells(true)
  if i.phase >= 2 {
    cells[5] = put_cell(12, "word(\{i.phase})")
  }
  for k, v in previous {
    cells[k] = put_cell(reports[k], v)
  }
  cells
}

///|
fn reset_or_report(
  ctx : Calls,
  i : FirstExit,
  body : @kernel.Term,
  lc : Array[String],
  code : Array[@kernel.Term],
  cells : Array[String],
) -> Piece raise {
  let partial_ = i.phase == 0
  let write = (pos : Int32, v : String) => {
    let fr = cells.copy()
    ignore(fr.remove(if pos == 64 { 10 } else { 9 }))
    let prior = if pos == 64 { "drainoff" } else { "endpos" }
    ctx.call(
      body,
      "write",
      [word("p"), word("word(\{pos})"), word(v), word(prior), region(fr)],
      lc,
    )
  }
  let st = tm("st((NIL : List[Value]),\{values(lc)},\{region(cells)})")
  let set = write(64, if partial_ { advanced } else { z })
  let end = if partial_ { 5 } else { 3 }
  let load = scalar_piece(
    i.tag() + "_save",
    body,
    st,
    code[:end].to_owned(),
    set.entry(),
    rws=[thm("st")],
  )
  if partial_ {
    let args = ["p", z, i.produced(), i.reply()].map(word) +
      previous.map(word) +
      [region(i.base(true))]
    let report = ctx.call(body, "report", args, lc)
    let push = scalar_piece(
      i.tag() + "_counts",
      body,
      set.exit_(),
      code[6:10].to_owned(),
      report.entry(),
    )
    let ret = scalar_piece(
      i.tag() + "_leave",
      body,
      report.exit_(),
      code[11:].to_owned(),
      dead_end(body, []).entry(),
      vcs=[early()],
    )
    load.then_(set).then_(push).then_(report).then_(ret)
  } else {
    cells[10] = put_cell(64, z)
    let last = write(68, z)
    let push = scalar_piece(
      i.tag() + "_reset",
      body,
      set.exit_(),
      code[4:7].to_owned(),
      last.entry(),
    )
    load.then_(set).then_(push).then_(last)
  }
}

///|
fn drain_arm(
  ctx : Calls,
  i : FirstExit,
  body : @kernel.Term,
  lc : Array[String],
  ops : @kernel.Term,
) -> Piece raise {
  let code = @basics.dest_list(ops).to_array()
  let start = i.at_regs(lc)
  let own = i.cells(false)
  let fr = own[:own.length() - 2].to_owned()
  let args = ["dst", "j", "p", pending_address, drain_count].map(word) +
    ["(prior : " + bs + ")", "(chunk : " + bs + ")", i.keep(fr)]
  lc[23] = "cap"
  lc[18] = drain_count
  let copy = ctx.call(body, "copy", args, lc).frame_norm()
  let rws = [
    thm("st"),
    @words.thm("WORD_ADD_0"),
    @words.thm("WORD_SUB_0"),
    thm("wasm_bool_zero"),
    @wasm.thm("wasm_bool"),
  ]
  let pick = scalar_piece(
    i.tag() + "_select",
    body,
    start,
    code[:22].to_owned(),
    copy.entry(),
    rws~,
    vcs=[
      seq([
        @class.bool_cases_tac(tm("word_igt(\{unread},\{word("cap")})")),
        rw([]),
      ]),
    ],
  )
  lc[11] = drain_count
  let cells = fr + i.transfer(true)
  let arm = if i.phase == 0 {
    reset_or_report(
      ctx,
      i,
      body,
      lc,
      @basics.dest_list(parts(code[32])[1]).to_array(),
      cells,
    )
  } else {
    let here = tm("st((NIL : List[Value]),\{values(lc)},\{region(cells)})")
    let next = tm(se_point(lc, [], "true", region(cells)))
    scalar_piece(i.tag() + "_emptied", body, here, [], next, rws=[thm("st")])
  }
  let branch_ = arm.only(
    code[32],
    if i.phase == 0 {
      "word(1)"
    } else {
      z
    },
    i.phase == 0,
  )
  let test_ = scalar_piece(
    i.tag() + "_remaining",
    body,
    copy.exit_(),
    code[23:32].to_owned(),
    branch_.entry(),
    rws~,
  )
  let prefix_ = pick.then_(copy).then_(test_).then_(branch_)
  let tail = code[33:].to_owned()
  if i.phase == 0 {
    prefix_.then_(impossible(parts(@kernel.concl(prefix_.safe)), tail))
  } else {
    let reset = reset_or_report(ctx, i, body, lc, tail, cells)
    let bridge = scalar_piece(
      i.tag() + "_prepare_reset",
      body,
      prefix_.exit_(),
      [],
      reset.entry(),
      rws=[thm("st")],
    )
    prefix_.then_(bridge).then_(reset)
  }
}
