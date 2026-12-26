// Read-only validation up to the first instruction of the step loop.
// The order here is significant. A short mode-specific allocation, for
// example, takes precedence over a malformed format or phase.

///|
let fields : Array[(Int32, String)] = [
  (28, "mode"),
  (24, "format"),
  (12, "phase"),
  (44, "blockwidth"),
  (56, "hist"),
  (60, "rawlen"),
  (68, "endpos"),
  (64, "drainoff"),
  (98604, "tailbits"),
]

///|
let buffers : Array[(String, String)] = [
  ("p", "len"),
  ("tab", "tablelen"),
  ("src", "srclen"),
  ("dst", "dstlen"),
]

///|
fn validation_vars() -> Array[String] {
  step_regs + fields.map(v => v.1) + buffers.map(v => v.1)
}

///|
fn validation_cells() -> Array[String] {
  fields.map(v => put_cell(v.0, v.1)) + buffers.map(v => length_cell(v.0, v.1))
}

///|
fn validation_regions() -> String {
  validation_cells().rev_fold(init="(rest : " + regions + ")", (acc, p) => {
    "CONS(" + p[3:].to_owned() + "," + acc + ")"
  })
}

///|
priv struct TestExpr {
  // For each Call in this straight-line operand, name the borrowed word.
  reads : Array[String]
  value : String
}

///|
priv struct Check {
  start : Int32
  stop : Int32
  tests : Array[TestExpr]
  error : String
}

///|
fn checks() -> Array[Check] {
  let bool_ = (x : String) => "wasm_bool(\{x})"
  let lt = (v : String) => "wasm_bool(word_ilt(\{word(v)},word(0)))"
  let gt = (v : String, k : Int32) => {
    "wasm_bool(word_ugt(\{word(v)},word(\{k})))"
  }
  let space = (v : String, n : String, i : String) => {
    "wasm_bool(word_ilt(word_sub(\{word(v)},\{word(n)}),\{word(i)}))"
  }
  let ws = (m : Int32, n : Int32) => {
    "word_and(wasm_bool(\{word("mode")} == word(\{m})),wasm_bool(word_ilt(\{word("len")},word(\{n}))))"
  }
  let a = "word(4294967288)"
  let b = "word(4294967295)"
  let c = "word(4294967292)"
  [
    {
      start: 0,
      stop: 5,
      tests: [{ reads: ["len"], value: bool_(minimum), }],
      error: a,
    },
    {
      start: 6,
      stop: 17,
      tests: [
        { reads: ["mode"], value: ws(1, 295264), },
        { reads: [], value: ws(2, 459104), },
      ],
      error: a,
    },
    {
      start: 18,
      stop: 30,
      tests: [
        { reads: ["format", "phase"], value: gt("mode", 2), },
        { reads: [], value: gt("format", 2), },
        {
          reads: [],
          value: "word_or(wasm_bool(word_ile(\{word("phase")},word(0))),wasm_bool(word_igt(phase,word(4))))",
        },
      ],
      error: b,
    },
    {
      start: 31,
      stop: 35,
      tests: [
        { reads: [], value: bool_("\{word("format")} == word(2)"), },
        {
          reads: ["tablelen"],
          value: bool_("word_ilt(\{word("tablelen")},word(8192))"),
        },
      ],
      error: c,
    },
    {
      start: 36,
      stop: 40,
      tests: [
        { reads: [], value: lt("i"), },
        { reads: [], value: lt("n"), },
        { reads: ["srclen"], value: space("srclen", "n", "i"), },
        { reads: [], value: lt("j"), },
        { reads: [], value: lt("cap"), },
        {
          reads: ["dstlen"],
          value: "word_or(\{space("dstlen","cap","j")},\{gt("act",2)})",
        },
      ],
      error: b,
    },
    {
      start: 41,
      stop: 45,
      tests: [
        { reads: [], value: bool_("!(\{word("phase")} == word(1))"), },
        { reads: [], value: word("n"), },
        {
          reads: [],
          value: bool_(
            "!((if wasm_bool(\{word("phase")} == word(4)) == word(0) { word(1) } else { word(2) }) == \{word("act")})",
          ),
        },
      ],
      error: b,
    },
    {
      start: 46,
      stop: 52,
      tests: [
        {
          reads: ["blockwidth"],
          value: bool_("!(\{word("blockwidth")} == word(32768))"),
        },
        { reads: ["hist"], value: gt("hist", 32768), },
        { reads: ["rawlen"], value: gt("rawlen", 32768), },
        { reads: ["endpos"], value: gt("endpos", 32800), },
        {
          reads: ["drainoff", "endpos"],
          value: bool_("word_ugt(\{word("drainoff")},\{word("endpos")})"),
        },
        { reads: ["tailbits"], value: gt("tailbits", 7), },
      ],
      error: b,
    },
  ]
}

///|
fn Check::result(c : Check, k : Int32) -> String {
  let head = c.tests[k].value
  if k + 1 == c.tests.length() {
    return head
  }
  let tail = c.result(k + 1)
  if c.start == 31 || (c.start == 41 && k == 0) {
    "if \{head} == word(0) { word(0) } else { \{tail} }"
  } else {
    "if \{head} == word(0) { \{tail} } else { word(1) }"
  }
}

///|
fn verdict(i : Int32) -> String {
  "se_check_\{i}(" + validation_vars().map(word).join(",") + ")"
}

///|
fn held(i : Int32) -> String {
  if i == 14 {
    return "true"
  }
  if i >= 7 {
    return verdict(i - 7) + " == word(0)"
  }
  "!(\{word("errcode")} == word(0)) && \{word("errcode")} == \{verdict(i)}"
}

///|
fn validation_contract() -> Contract {
  let mem = region(validation_cells())
  exact_contract(
    26,
    validation_vars() + ["errcode"],
    [],
    step_regs,
    ["errcode"],
    mem,
    mem,
    req=held(0),
    name="step_entry_reject",
  )
}

///|
fn validation_rules() -> Unit raise {
  let tests = checks()
  for k = tests.length() - 1; k >= 0; k = k - 1 {
    let next = if k + 1 == tests.length() { "word(0)" } else { verdict(k + 1) }
    let c = tests[k]
    def(
      "se_check_\{k}",
      verdict(k) +
      " == (if \{word(c.result(0))} == word(0) { \{next} } else { \{word(c.error)} })",
    )
  }
}

///|
fn preserving(stage : Int32, cells : Array[String]) -> String {
  "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{held(stage)}) && (\{region(cells)})(gs,ms,h)"
}

///|
fn test_state(
  stage : Int32,
  lc : Array[String],
  stack : Array[String],
) -> @kernel.Term raise {
  tm(
    "st(\{values(stack)},\{values(lc)},\{preserving(stage,validation_cells())})",
  )
}

///|
fn read_field(
  ctx : Calls,
  body : @kernel.Term,
  stage : Int32,
  name : String,
  lc : Array[String],
  prefix_ : Array[String],
) -> Piece raise {
  let vars = fields.map(v => v.1) + buffers.map(v => v.1)
  let k = vars.search_by(x => x == name).unwrap()
  let mem = validation_cells()
  mem.remove(k) |> ignore
  let frame = preserving(stage, mem)
  if k < fields.length() {
    ctx.call(
      body,
      "read",
      [word("p"), word("word(\{fields[k].0})"), word(name), frame],
      lc,
      prefix=prefix_,
    )
  } else {
    ctx.call(
      body,
      "length",
      [word(buffers[k - fields.length()].0), word(name), "true", frame],
      lc,
      prefix=prefix_,
    )
  }
}

///|
fn expression(
  ctx : Calls,
  body : @kernel.Term,
  stage : Int32,
  check : Check,
  k : Int32,
  code : Array[@kernel.Term],
  lc : Array[String],
) -> Piece raise {
  let test_ = check.tests[k]
  let label = "validate_\{stage}_\{k}"
  let chain = []
  let mut from = test_state(stage, lc, [])
  let mut cut = 0
  let mut read = 0
  let rules = [thm("star_pure_r"), thm("st")]
  for pos, op in code {
    if @logic.head_name(op) != "Call" {
      continue
    }
    let name = test_.reads[read]
    if name == "phase" {
      lc[12] = "format"
    }
    let call = read_field(
      ctx,
      body,
      stage,
      name,
      lc,
      if name == "endpos" && read == 1 {
        ["drainoff"]
      } else {
        []
      },
    )
    let before = scalar_piece(
      "\{label}_\{read}",
      body,
      from,
      code[cut:pos].to_owned(),
      call.entry(),
      rws=rules,
    )
    chain.push(before.then_(call))
    from = call.exit_()
    cut = pos + 1
    read = read + 1
    match name {
      "len" => lc[20] = "len"
      "mode" => lc[13] = "mode"
      "phase" => lc[10] = "phase"
      _ => ()
    }
  }
  assert_eq(read, test_.reads.length())
  let split = k + 1 < check.tests.length()
  let stop = code.length() - (if split { 1 } else { 0 })
  let target = test_state(stage, lc, [test_.value])
  let run = scalar_piece(
    "\{label}_end",
    body,
    from,
    code[cut:stop].to_owned(),
    target,
    rws=rules,
  )
  let head = chain.rev_fold(init=run, (rest, p) => p.then_(rest))
  if !split {
    return head
  }
  let op = code[stop]
  let alt = parts(op)
  let crc = check.start == 31 || (check.start == 41 && k == 0)
  let chosen = @basics.dest_list(alt[if crc { 1 } else { 2 }]).to_array()
  let other = @basics.dest_list(alt[if crc { 2 } else { 1 }]).to_array()
  let next = expression(ctx, body, stage, check, k + 1, chosen, lc)
  let immediate = if crc { "word(0)" } else { "word(1)" }
  let base = scalar_piece(
    "\{label}_const",
    body,
    test_state(stage, lc, []),
    other,
    test_state(stage, lc, [immediate]),
    rws=rules,
  )
  let post = tm(
    se_point(lc, [check.result(k)], held(stage), region(validation_cells())),
  )
  let joined = if crc {
    branch(op, test_.value, next, base, post)
  } else {
    branch(op, test_.value, base, next, post)
  }
  head.then_(joined)
}

///|
fn validation_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let body = arbitrary_labels(tm(f.goal()))
  let a = parts(@basics.strip_forall(body).1)
  let code = ops(f)
  let lc = step_regs + Array::make(17, "word(0)")
  let tail = dead_end(body, code[53:].to_owned())
  let stages = checks()
  let pieces = []
  let start = scalar_piece(
    "validate_start",
    body,
    a[5],
    [],
    test_state(0, lc, []),
    rws=[thm("st")],
  )
  pieces.push(start)
  for k, c in stages {
    let eval_ = expression(
      ctx,
      body,
      k,
      c,
      0,
      code[c.start:c.stop].to_owned(),
      lc,
    )
    let next = if k + 1 == stages.length() {
      tail.entry()
    } else {
      test_state(k + 1, lc, [])
    }
    let rule = thm("se_check_\{k}")
    let defer_ = @tactics.first_x_assum(t => {
      @logic.solve(
        seq([@tactics.mp_tac(t), arw([rule, thm("wasm_bool_zero")])]),
      )
    })
    let vcs = if c.tests.length() == 1 { [early()] } else { [early(), defer_] }
    let gate = scalar_piece(
      "validate_gate_\{k}",
      body,
      eval_.exit_(),
      [code[c.stop]],
      next,
      vcs~,
      rws=[rule, thm("st"), thm("wasm_bool_zero")],
    )
    pieces.push(eval_.then_(gate))
  }
  let run = pieces.rev_fold(init=tail, (rest, p) => p.then_(rest))
  let labels = parts(@basics.strip_forall(tm(f.goal())).1)[8]
  let safe = @kernel.inst_rule(@list.List([(labels, a[8])]), run.safe)
  ctx.finish(f, { ..run, safe, })
}

///|
/// This cut stops immediately before Loop. Its result and return labels
/// remain parametric so every successful step can reuse the same checks.
fn validated_prefix(ctx : Calls) -> Piece raise {
  let f = validation_contract()
  let body = arbitrary_labels(tm(f.goal()))
  let (vars, t) = @basics.strip_forall(body)
  let a = parts(t)
  let rp = tm("(rp : " + @logic.sassn + ")")
  a[4] = rp
  a[7] = rp
  let target = @bool.list_mk_forall(
    vars,
    @bool.mk_forall(rp, @basics.list_mk_icomb("sl_triple_g", @list.List(a))),
  )
  let code = ops(f)
  let lc = step_regs + Array::make(17, z)
  let pieces = []
  for i, c in checks() {
    let k = i + 7
    let expr = expression(
      ctx,
      target,
      k,
      c,
      0,
      code[c.start:c.stop].to_owned(),
      lc,
    )
    let rule = thm("se_check_\{i}")
    let next = test_state(k + 1, lc, [])
    let test_ = @tactics.first_x_assum(t => {
      @logic.solve(
        seq([
          @tactics.mp_tac(t),
          arw([rule, thm("wasm_bool_zero")]),
          @tactics.conv_tac(@words.word_reduce_conv),
          arw([]),
        ]),
      )
    })
    let gate = scalar_piece(
      "pass_gate_\{i}",
      target,
      expr.exit_(),
      [code[c.stop]],
      next,
      vcs=if i == 6 { [test_] } else { [test_, test_] },
      rws=[thm("st")],
    )
    pieces.push(expr.then_(gate))
  }
  let run = pieces[1:]
    .to_owned()
    .fold(init=pieces[0], (part, more) => part.then_(more))
  @logic.record("se_step_validated", @bool.gen_all(run.safe), kind="theorem")
  @logic.record(
    "se_step_validated_bound",
    @bool.gen_all(@bool.disch_all(run.term)),
  )
  run
}
