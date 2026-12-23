// Early returns are checked against the extracted entry and export,
// including the cost of the two calls. The false postcondition at the
// branch means no instruction of the suffix can be reached.

///|
let init_regs : Array[String] = ["p", "format", "mode", "dict", "present"]

///|
let step_regs : Array[String] = [
  "p", "src", "i", "n", "dst", "j", "cap", "tab", "act",
]

///|
fn length_cell(ptr : String, n : String) -> String {
  "pts(val(word_sub(\{word(ptr)},word(4))),serialise_i32(\{word(n)}))"
}

///|
fn dead_end(body : @kernel.Term, tail : Array[@kernel.Term]) -> Piece raise {
  let a = parts(@basics.strip_forall(body).1)
  impossible(a, tail)
}

///|
fn impossible(
  a : Array[@kernel.Term],
  tail : Array[@kernel.Term],
) -> Piece raise {
  let rest = @lists.mk_list(@list.List(tail), @kernel.type_of(tm("Drop")))
  let safe = normal(
    @bool.ispecl(
      @list.List(a[:5].to_owned() + [rest, a[7], a[8]]),
      thm("sl_false_g"),
    ),
  )
  let empty = @basics.list_mk_icomb(
    "sl_term",
    @list.List(
      a[1:4].to_owned() + [parts(@kernel.concl(safe))[5], rest, tm("0")],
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
fn short_contract(index : Int32) -> Contract {
  let args = if index == 29 { init_regs } else { step_regs }
  let mem = region([length_cell("p", "len")])
  exact_contract(
    index,
    args + ["len"],
    [],
    args,
    ["word(4294967288)"],
    mem,
    mem,
    req="word_ilt(len,word(98656))",
    name=roles[index] + "_short",
  )
}

///|
fn short_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let params = if f.index == 29 { init_regs } else { step_regs }
  let body = tm(f.goal())
  let a = parts(@basics.strip_forall(body).1)
  let instructions = ops(f)
  let lc = params +
    Array::make(stream_manifest.functions[f.index].locals.length(), "word(0)")
  let check = "word_ilt(\{word("len")},word(98656))"
  let call = ctx.call(
    body,
    "length",
    [word("p"), word("len"), check, "(fp : " + rty + ")"],
    lc,
  )
  let first = scalar_piece(
    f.name + "_load",
    body,
    a[5],
    instructions[:1].to_owned(),
    call.entry(),
  )
  let rest = dead_end(body, instructions[6:].to_owned())
  let gate = scalar_piece(
    f.name + "_gate",
    body,
    call.exit_(),
    instructions[2:6].to_owned(),
    rest.entry(),
    vcs=[early()],
    rws=[thm("wasm_bool_zero")],
  )
  ctx.finish(f, first.then_(call).then_(gate).then_(rest))
}

///|
fn as_export(f : Contract) -> Contract {
  let index = if f.index == 29 { 25 } else { 24 }
  { ..f, index, name: f.name.replace_all(old="_entry", new=""), }
}

///|
fn export_body(
  ctx : Calls,
  entry : Contract,
  args? : Array[String],
) -> @kernel.Thm raise {
  let f = as_export(entry)
  let params = args.unwrap_or(if f.index == 25 { init_regs } else { step_regs })
  let body = tm(f.goal())
  let a = parts(@basics.strip_forall(body).1)
  let call = ctx.call(body, entry.name, entry.terms(), params)
  let start = scalar_piece(
    f.name + "_args",
    body,
    a[5],
    ops(f)[:params.length()].to_owned(),
    call.entry(),
  )
  let end_ = scalar_piece(f.name + "_result", body, call.exit_(), [], a[7])
  ctx.finish(f, start.then_(call).then_(end_))
}

///|
fn early() -> @tactics.Tactic raise {
  seq([
    @tactics.exists_tac(tm("(NIL : List[Value])")),
    rw([@lists.thm("APPEND")]),
  ])
}

///|
let minimum = "word_ilt((len : Word[32]),word(98656))"

///|
let bad_fields : String = "word_ugt((format : Word[32]),word(2)) || word_ugt((mode : Word[32]),word(2)) || " +
  "(format == word(2) && !((present : Word[32]) == word(0)))"

///|
let short_sizes : String = "((mode : Word[32]) == word(1) && word_ilt((len : Word[32]),word(295264))) || " +
  "(mode == word(2) && word_ilt(len,word(459104)))"

///|
let invalid_config = "se_bad_config((format : Word[32]),(mode : Word[32]),(present : Word[32]))"

///|
let insufficient = "se_small_mode((mode : Word[32]),(len : Word[32]))"

///|
fn guard_rules() -> Unit raise {
  def("se_bad_config", invalid_config + " == (" + bad_fields + ")")
  def("se_small_mode", insufficient + " == (" + short_sizes + ")")
  let _ = lemma(
    "se_bool_and",
    "∀ a : Bool, ∀ b : Bool, word_and(wasm_bool(a),wasm_bool(b)) == wasm_bool(a && b)",
    seq([
      gen,
      @class.bool_cases_tac(tm("(a : Bool)")),
      @class.bool_cases_tac(tm("(b : Bool)")),
      rw([@wasm.thm("wasm_bool")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
    ]),
  )
}

///|
let rejected : String = "!(\{minimum}) && (if \{invalid_config} { true } else { \{insufficient} })"

///|
let err_word : String = "if \{invalid_config} { word(4294967295) } else { word(4294967288) }"

///|
fn rejected_init() -> Contract {
  let mem = region([length_cell("p", "len")])
  exact_contract(
    29,
    init_regs + ["len"],
    [],
    init_regs,
    [err_word],
    mem,
    mem,
    req=rejected,
    name="init_entry_reject",
  )
}

///|
fn se_point(
  lc : Array[String],
  vs : Array[String],
  fact : String,
  mem : String,
) -> String {
  "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
  "vs == \{values(vs)} && lc == \{values(lc)} && (\{fact}) && (\{mem})(gs,ms,h)"
}

///|
fn reject_init_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let body = tm(f.goal())
  let a = parts(@basics.strip_forall(body).1)
  let instructions = ops(f)
  let lc = init_regs + Array::make(4, "word(0)")
  let call = ctx.call(
    body,
    "length",
    [word("p"), word("len"), rejected, "(fp : " + rty + ")"],
    lc,
  )
  let first = scalar_piece(
    f.name + "_load",
    body,
    a[5],
    instructions[:1].to_owned(),
    call.entry(),
  )
  lc[6] = "len"
  let rest = dead_end(body, instructions[20:].to_owned())
  let mem = region([length_cell("p", "len")])
  let after = (x : String, req : String) => {
    se_point(lc, if x == "" { [] } else { ["wasm_bool(\{x})"] }, req, mem)
  }
  let size = "!(\{invalid_config}) && (\{insufficient})"
  let afters = [
    after("", rejected),
    after(invalid_config, rejected),
    after("", size),
    after(insufficient, size),
  ]
  let yes = arw([thm("se_bad_config"), @wasm.thm("wasm_bool")])
  let from_if = @tactics.first_x_assum(t => {
    @logic.solve(seq([@tactics.mp_tac(t), arw([])]))
  })
  let second = seq([
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("zand_bool")]))),
    @tactics.first_x_assum(t => {
      @logic.solve(
        seq([
          @tactics.mp_tac(t),
          arw([thm("se_small_mode")]),
          @tactics.disch_tac,
          arw([]),
        ]),
      )
    }),
  ])
  let vcs = [yes, yes, yes, early(), from_if, yes, second, early()]
  let gate = scalar_piece(
    f.name + "_gate",
    body,
    call.exit_(),
    instructions[2:20].to_owned(),
    rest.entry(),
    afters~,
    vcs~,
    rws=[thm("wasm_bool_zero"), thm("se_bool_and")],
  )
  ctx.finish(f, first.then_(call).then_(gate).then_(rest))
}
