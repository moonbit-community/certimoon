// The return from the header check guards two signed slice checks and
// the unsigned EOF check. Keep the caller's frame through all seven tests.

///|
let sd_body_regs : Array[String] = sd_regs.filter(x => x != "table")

///|
let sd_size_check = "word_ilt(\{word("word(LENGTH(\{sd_xs}))")},word(40960))"

///|
let sd_phase_word : String = word(sd_cell_value("12"))

///|
let sd_room_check = "sd_room(\{word("p")},\{sd_xs})"

///|
fn sd_length_cell(ptr : String, v : String) -> String {
  "pts(val(word_sub(\{word(ptr)},word(4))),serialise_i32(\{word(v)}))"
}

///|
fn sd_checked_cells(data : String) -> Array[String] {
  [
    "pts(val(\{word("p")}),\{data})",
    sd_length_cell("p", "word(LENGTH(\{sd_xs}))"),
    sd_length_cell("src", "sl"),
    sd_length_cell("dst", "dl"),
  ]
}

///|
fn sd_slice_tests() -> Array[String] {
  let neg = (v : String) => "wasm_bool(word_ilt(\{word(v)},word(0)))"
  let past = (len : String, n : String, i : String) => {
    "wasm_bool(word_ilt(word_sub(\{word(len)},\{word(n)}),\{word(i)}))"
  }
  let eof = "wasm_bool(word_ugt(\{word("eof")},word(1)))"
  [
    "sd_verdict(\{sd_xs})",
    neg("i"),
    neg("n"),
    past("sl", "n", "i"),
    neg("off"),
    neg("cap"),
    "word_or(\{past("dl","cap","off")},\{eof})",
  ]
}

///|
fn sd_slice_result(k : Int32) -> String {
  let tests = sd_slice_tests()
  if k == 6 {
    return tests[k]
  }
  let onward = sd_slice_result(k + 1)
  if k == 0 {
    "(if \{tests[k]} == word(0) { word(1) } else { \{onward} })"
  } else {
    "(if \{tests[k]} == word(0) { \{onward} } else { word(1) })"
  }
}

///|
fn sd_gate_rules() -> Unit raise {
  let w = @words.thm
  let _ = lemma(
    "sd_slice_check",
    "∀ len : Word[32], ∀ i : Word[32], ∀ n : Word[32], val(len) < 2147483648 → " +
    "((!word_ilt(i,word(0)) && !word_ilt(n,word(0)) && !word_ilt(word_sub(len,n),i)) == (val(i)+val(n) <= val(len)))",
    seq([
      gen,
      @tactics.disch_tac,
      @tactics.mp_tac(@bool.ispec(tm(word("i")), w("VAL_BOUND"))),
      @tactics.mp_tac(@bool.ispec(tm(word("n")), w("VAL_BOUND"))),
      rw([
        w("WORD_ILT"),
        w("IVAL_WORD_0"),
        w("ival"),
        w("VAL_WORD_SUB_CASES"),
        w("DIMINDEX_32"),
        w("VAL_WORD_0"),
      ]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.conv_tac(@int.int_reduce_conv),
      rw([]),
      strip,
      @tactics.repeat_tac(seq([@class.cond_cases_tac, rw([])])),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_screen_start",
    "∀ ok : Bool, ∀ t : Word[32], (((if ok { word(1) } else { t }) == word(0)) == (!ok && t == word(0)))",
    seq([
      gen,
      @class.bool_cases_tac(tm("(ok : Bool)")),
      rw([]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
    ]),
  )
  let _ = lemma(
    "sd_screen_correct",
    "∀ xs : \{bs}, ∀ sl : Word[32], ∀ dl : Word[32], ∀ i : Word[32], ∀ n : Word[32], ∀ off : Word[32], ∀ cap : Word[32], ∀ eof : Word[32], " +
    "val(sl) < 2147483648 && val(dl) < 2147483648 → " +
    "((\{sd_slice_result(0)} == word(0)) == (sd_valid(xs) && val(i)+val(n) <= val(sl) && val(off)+val(cap) <= val(dl) && val(eof) <= 1))",
    seq([
      strip,
      rw([
        thm("sd_screen_start"),
        thm("sd_guard_next"),
        thm("sd_verdict_correct"),
        thm("wasm_bool_zero"),
        w("WORD_OR_EQ_0"),
        thm("val_ugt"),
        w("VAL_WORD_1"),
      ]),
      @tactics.mp_tac(at("sd_slice_check", [word("sl"), word("i"), word("n")])),
      @tactics.mp_tac(
        at("sd_slice_check", [word("dl"), word("off"), word("cap")]),
      ),
      arw([arith("∀ n : Num, !(n > 1) == (n <= 1)")]),
      @tactics.conv_tac(@class.taut),
    ]),
    kind="theorem",
  )
}

///|
fn sd_keep_frame(fact : String, cells : Array[String]) -> String {
  "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{fact}) && (\{region(cells)})(gs,ms,h)"
}

///|
let sd_check_extra : Array[String] = [
  "sl : Word[32]",
  "dl : Word[32]",
  "xs : " + bs,
]

///|
let sd_entry_fact = "\{sd_room_check} && !\{sd_size_check} && (keep_ : Bool)"

///|
fn sd_gate_view(
  regs : Array[String],
  top : Array[String],
) -> @kernel.Term raise {
  let fr = sd_keep_frame(sd_entry_fact, sd_checked_cells(sd_xs))
  @equal.rhs(
    @kernel.concl(sd_beta()(tm("st(\{values(top)},\{values(regs)},\{fr})"))),
  )
}

///|
fn sd_gate_ruleset() -> Array[@kernel.Thm] {
  [thm("star_pure_r"), thm("st"), thm("wasm_bool_zero")]
}

///|
fn sd_slice_piece(
  ctx : Calls,
  body : @kernel.Term,
  regs : Array[String],
  k : Int32,
  ins : Array[@kernel.Term],
) -> Piece raise {
  let name = "screen_\{k}"
  let tests = sd_slice_tests()
  let test_ = tests[k]
  let rws = sd_gate_ruleset()
  let stop = ins.length() - (if k == 6 { 0 } else { 1 })
  let initial = sd_gate_view(regs, [])
  let result = sd_gate_view(regs, [test_])
  let head = if k == 3 || k == 6 {
    let src = k == 3
    let mem = sd_checked_cells(sd_xs)
    mem.remove(if src { 2 } else { 3 }) |> ignore
    let frame = sd_keep_frame(sd_entry_fact, mem)
    let args = [
      word(if src { "src" } else { "dst" }),
      word(if src { "sl" } else { "dl" }),
      frame,
    ]
    let call = ctx.call(body, "length", args, regs)
    let load = scalar_piece(
      name + "_length",
      body,
      initial,
      ins[:1].to_owned(),
      call.entry(),
      rws~,
    )
    let more = scalar_piece(
      name + "_past",
      body,
      call.exit_(),
      ins[2:stop].to_owned(),
      result,
      rws~,
    )
    load.then_(call).then_(more)
  } else if k == 0 {
    let a = parts(@basics.strip_forall(body).1)
    let nil = @bool.ispecl(
      @list.List(a[:5].to_owned() + [result, a[8]]),
      thm("sl_nil_g"),
    )
    Piece::{ safe: nil, term: @logic.term_of_bound(module_ok(), nil), }
  } else {
    scalar_piece(
      name + "_neg",
      body,
      initial,
      ins[:stop].to_owned(),
      result,
      rws~,
    )
  }
  if k == 6 {
    return head
  }
  let op = ins[stop]
  let tail = sd_slice_piece(
    ctx,
    body,
    regs,
    k + 1,
    sd_arms(op, if k == 0 { 1 } else { 2 }),
  )
  let yes = scalar_piece(
    name + "_reject",
    body,
    initial,
    sd_arms(op, if k == 0 { 2 } else { 1 }),
    sd_gate_view(regs, ["word(1)"]),
    rws~,
  )
  let post = sd_gate_view(regs, [sd_slice_result(k)])
  let gate = if k == 0 {
    branch(op, test_, tail, yes, post)
  } else {
    branch(op, test_, yes, tail, post)
  }
  head.then_(gate)
}

///|
fn sd_screen(ctx : Calls) -> Piece raise {
  let mem = sd_checked_cells(sd_xs)
  let proto = exact_contract(
    13,
    sd_body_regs,
    sd_check_extra + ["keep_ : Bool"],
    sd_body_regs,
    [],
    region(mem),
    region(mem),
    req=sd_entry_fact,
  )
  let body = sd_entry_context(proto)
  let a = parts(@basics.strip_forall(body).1)
  let regs = sd_body_regs +
    Array::make(decoder_manifest.functions[13].locals.length(), "word(0)")
  let lc = regs.copy()
  lc[10] = sd_phase_word
  let code = ops(proto)
  let frame = (i : Int32) => {
    let cells = mem.copy()
    cells.remove(i) |> ignore
    sd_keep_frame(sd_entry_fact, cells)
  }
  let length = ctx.call(
    body,
    "length",
    [word("p"), word("word(LENGTH(\{sd_xs}))"), frame(1)],
    regs,
  )
  let read = ctx.call(
    body,
    "header_read",
    [word("p"), word("word(12)"), sd_xs, frame(0)],
    regs,
    prefix=["p"],
  )
  let valid = ctx.call(
    body,
    "valid",
    [word("p"), sd_xs, "sd_verdict(\{sd_xs})", frame(0)],
    lc,
  )
  let rws = sd_gate_ruleset() +
    [
      @words.word_reduce_conv(tm("val((word(12) : Word[32]))")),
      arith("12+4 <= 120"),
    ]
  let load = scalar_piece(
    "screen_load",
    body,
    a[5],
    code[:1].to_owned(),
    length.entry(),
    rws~,
  )
  let size = scalar_piece(
    "screen_size",
    body,
    length.exit_(),
    code[2:5].to_owned(),
    sd_gate_view(regs, []),
    rws~,
    vcs=[seq([@tactics.undisch_tac(tm("!\{sd_size_check}")), arw([])])],
  )
  let start = scalar_piece(
    "screen_phase",
    body,
    size.exit_(),
    code[5:8].to_owned(),
    read.entry(),
    rws~,
  )
  let check = scalar_piece(
    "screen_state",
    body,
    read.exit_(),
    code[9:10].to_owned(),
    valid.entry(),
    rws~,
  )
  let slices = sd_slice_piece(ctx, body, lc, 0, [code[11]])
  let out = scalar_piece(
    "screen_slices",
    body,
    valid.exit_(),
    [],
    slices.entry(),
    rws~,
  )
  [load, length, size, start, read, check, valid, out].rev_fold(init=slices, (
    acc,
    p,
  ) => p.then_(acc))
}
