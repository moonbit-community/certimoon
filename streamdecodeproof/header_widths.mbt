// Phase 6 commits one three-bit width in the RFC permutation. The
// adjacent bytes are framed through the one-byte fill and reunited for
// the code-length tree builder.

///|
let sd_cl_left = "(lo : \{bs})"

///|
let sd_cl_right = "(hi : \{bs})"

///|
let sd_cl_slot = "(slot0 : \{bs})"

///|
let sd_cl_rows = "(clrows : \{bs})"

///|
let sd_cl_tree = "(cltree : \{sd_ns})"

///|
let sd_cl_offset = "word_add(sd_permute(\{word("i")}),word(576))"

///|
let sd_cl_address = "val(word_add(\{word("p")},\{sd_cl_offset}))"

///|
let sd_cl_first = "val(word_add(\{word("p")},word(576)))"

///|
let sd_cl_table = "val(word_add(\{word("p")},word(640)))"

///|
fn sd_cl_field() -> String {
  let t = sd_fread_target.replace_all(old=word("need"), new=word("word(3)"))
  let rest = "SND(SND(SND(\{t})))"
  "(if word_ugt(\{word("word(3)")},SND(\{rest})) { \{sd_hshort} } else { FST(\{rest}) })"
}

///|
fn sd_cl_merge(x : String) -> String {
  "APPEND(\{sd_cl_left},APPEND(\{x},\{sd_cl_right}))"
}

///|
fn sd_cl_ready() -> String {
  let x = "REPLICATE(1,(word_zx(\{word(sd_cl_field())}) : Word[8]))"
  "sd_widths(\{sd_cl_merge(x)},0,\{sd_cl_tree}) && ALL((v : Num) => v <= 7,\{sd_cl_tree})"
}

///|
fn sd_cl_success() -> String {
  "wasm_bool(word_ilt(\{word(sd_cl_field())},word(0))) == word(0)"
}

///|
fn sd_cl_limits() -> String {
  let vs = ["len", "used0", "hold0", "bits0", "acc0", "got0"].map(word)
  "sd_cl_width_guard(\{vs.join(",")},(input : \{bs}),\{sd_cl_left},\{sd_cl_right},\{sd_cl_tree})"
}

///|
fn sd_cl_guard() -> String {
  [
    "LENGTH(\{sd_cl_slot}) == 1",
    "LENGTH(\{sd_cl_left})+(1+LENGTH(\{sd_cl_right})) == 19",
    "LENGTH(\{sd_cl_tree}) == 19",
    "\{sd_cl_first}+LENGTH(\{sd_cl_left}) == \{sd_cl_address}",
    "\{sd_cl_address}+1 <= 4294967296",
    "\{sd_cl_first}+19 <= 4294967296",
    "\{sd_cl_table}+LENGTH(\{sd_cl_rows}) <= 4294967296",
    "230 <= LENGTH(\{sd_cl_rows})",
    sd_cl_limits(),
  ].join(" && ")
}

///|
fn sd_cl_rws() -> Array[@kernel.Thm] raise {
  let rws = [
    thm("pts_split"),
    @lists.thm("LENGTH_REPLICATE"),
    @lists.thm("LENGTH_APPEND"),
    @words.thm("VAL_WORD_0"),
    @words.thm("VAL_WORD_1"),
    arith("0 < 1"),
    arith("0 < 19"),
    arith("19 <= 288"),
    arith("1 <= 7"),
    arith("7 <= 15"),
    arith("0 <= 1"),
    arith("192+2*19 == 230"),
  ]
  for n in [19, 7] {
    rws.push(@words.word_reduce_conv(tm("val(\{word("word(\{n})")})")))
  }
  rws
}

///|
let sd_cl_good = "sd_accept(\{sd_cl_tree},7,\{word("word(0)")})"

///|
fn sd_cl_after(ws : Array[String], omit~ : Array[Int32] = []) -> String {
  let cells = sd_hdr_cells(6, ws, omit=omit + [576, 640]) +
    ["pts(\{sd_cl_table},built)", "pts(\{sd_cl_first},\{sd_cl_merge(ws[16])})"]
  "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => ∃ built : \{bs}, " +
  "LENGTH(built) == LENGTH(\{sd_cl_rows}) && (\{sd_cl_good} → sd_canonical(built,0,\{sd_cl_tree},7)) && " +
  "(\{region(cells)})(gs,ms,h)"
}

///|
fn sd_cl_fill(
  args : Array[String],
  cells : Array[String],
  prefix : Array[String],
) -> (String, Array[String], Array[String]) {
  let old = cells[16]
  let frame = sd_hdr_mem(6, cells, omit=[577])
  cells[16] = "REPLICATE(1,(word_zx(\{args[2]}) : Word[8]))"
  ("fill_entry", args + [old, frame], prefix)
}

///|
fn sd_cl_build(
  args : Array[String],
  cells : Array[String],
  prefix : Array[String],
) -> (String, Array[String], Array[String]) {
  let frame = region(sd_hdr_cells(6, cells, omit=[576, 640]))
  let values = args + [sd_cl_rows, sd_cl_merge(cells[16]), sd_cl_tree, frame]
  cells.push("built")
  ("build", values, prefix)
}

///|
fn sd_cl_unfold(
  state : TokState,
  body : @kernel.Term,
  serial : Ref[Int32],
) -> Piece raise {
  let from = state.view([])
  let ready = sd_keep_frame(
    sd_hdr_guard(6) + " && " + sd_cl_ready(),
    sd_hdr_cells(6, state.cells),
  )
  let into = sd_exp_view(state.regs, [], ready)
  scalar_piece(sd_tok_id(serial), body, from, [], from, rws=sd_exp_rws()).arm_end(
    sd_cl_success(),
    into,
    seq([
      rw([thm("st")]),
      strip,
      arw([]),
      @tactics.undisch_tac(tm(sd_cl_limits())),
      arw([thm("sd_cl_width_guard")]),
      strip,
      arw([]),
    ]),
  )
}
