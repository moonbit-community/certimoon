// Prefix validation pieces for step_body (function 16):
//   1. sd_pre_valid : ops 0..15 (size check, header_read(24)/(12), valid, i32.eqz)
//   2. sd_pre_crc   : ops 0..20 (+ pass valid, Gzip crc_table length check)
//   3. sd_screen    : ops 0..25 (+ pass crc_table, 6 slice/EOF checks)

///|
let sd_size_check = "word_ilt(\{word("word(LENGTH(\{sd_xs}))")},word(40960))"

///|
let sd_phase_word : String = word(sd_cell_value("12"))

///|
let sd_fmt_word : String = word(sd_cell_value("24"))

///|
let sd_room_check = "sd_room(\{word("p")},\{sd_xs})"

///|
let sd_crc_test : String = "(if wasm_bool(\{sd_fmt_word} == word(2)) == word(0) { word(0) } else { wasm_bool(word_ilt(\{word("cl")},word(8192))) })"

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
    sd_length_cell("table", "cl"),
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
    "sd_slices_correct",
    "∀ sl : Word[32], ∀ dl : Word[32], ∀ i : Word[32], ∀ n : Word[32], ∀ off : Word[32], ∀ cap : Word[32], ∀ eof : Word[32], " +
    "val(sl) < 2147483648 && val(dl) < 2147483648 → " +
    "((\{sd_slice_result(1)} == word(0)) == (val(i)+val(n) <= val(sl) && val(off)+val(cap) <= val(dl) && val(eof) <= 1))",
    seq([
      strip,
      rw([
        thm("sd_guard_next"),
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
  let _ = lemma(
    "sd_crc_test_correct",
    "∀ xs : \{bs}, ∀ cl : Word[32], val(cl) < 2147483648 → " +
    "((\{sd_crc_test} == word(0)) == !(sd_at(xs,24) == 2 && val(cl) < 8192))",
    seq([
      strip,
      rw([thm("wasm_bool_zero")]),
      @logic.have(
        "(\{sd_fmt_word} == word(2)) == (sd_at(\{sd_xs},24) == 2)",
        seq([
          rw([@equal.gsym(w("VAL_EQ")), thm("sd_cell_val")]),
          @tactics.conv_tac(@words.word_reduce_conv),
          rw([]),
        ]),
      ),
      @logic.have(
        "word_ilt(\{word("cl")},word(8192)) == (val(\{word("cl")}) < 8192)",
        seq([
          rw([w("WORD_ILT"), w("ival"), w("DIMINDEX_32")]),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          @tactics.conv_tac(@words.word_reduce_conv),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          @tactics.conv_tac(@int.int_reduce_conv),
          @class.cond_cases_tac,
          @int.asm_arith_tac,
        ]),
      ),
      arw([]),
      @class.cond_cases_tac,
      arw([thm("wasm_bool_zero")]),
      @tactics.conv_tac(@class.taut),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "sd_screen_correct",
    "∀ xs : \{bs}, ∀ sl : Word[32], ∀ dl : Word[32], ∀ i : Word[32], ∀ n : Word[32], ∀ off : Word[32], ∀ cap : Word[32], ∀ eof : Word[32], " +
    "val(sl) < 2147483648 && val(dl) < 2147483648 → " +
    "((\{sd_slice_result(0)} == word(0)) == (sd_valid(xs) && val(i)+val(n) <= val(sl) && val(off)+val(cap) <= val(dl) && val(eof) <= 1))",
    seq([
      strip,
      rw([thm("sd_screen_start"), thm("sd_verdict_correct")]),
      @simp.asm_simp_tac(ths([thm("sd_slices_correct")])),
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
  "cl : Word[32]",
  "xs : " + bs,
]

///|
let sd_entry_fact = "\{sd_room_check} && !\{sd_size_check} && (keep_ : Bool)"

///|
let sd_after_valid_fact = "\{sd_room_check} && !\{sd_size_check} && !(sd_verdict(\{sd_xs}) == word(0)) && (keep_ : Bool)"

///|
let sd_after_crc_fact = "\{sd_room_check} && !\{sd_size_check} && !(sd_verdict(\{sd_xs}) == word(0)) && \{sd_crc_test} == word(0) && (keep_ : Bool)"

///|
fn sd_gate_view_fact(
  regs : Array[String],
  top : Array[String],
  fact : String,
) -> @kernel.Term raise {
  let fr = sd_keep_frame(fact, sd_checked_cells(sd_xs))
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
  fact : String,
) -> Piece raise {
  let name = "screen_\{k}"
  let tests = sd_slice_tests()
  let test_ = tests[k]
  let rws = sd_gate_ruleset()
  let stop = ins.length() - (if k == 6 { 0 } else { 1 })
  let initial = sd_gate_view_fact(regs, [], fact)
  let result = sd_gate_view_fact(regs, [test_], fact)
  let head = if k == 3 || k == 6 {
    let src = k == 3
    let mem = sd_checked_cells(sd_xs)
    mem.remove(if src { 2 } else { 3 }) |> ignore
    let frame = sd_keep_frame(fact, mem)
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
    sd_arms(op, 2),
    fact,
  )
  let yes = scalar_piece(
    name + "_reject",
    body,
    initial,
    sd_arms(op, 1),
    sd_gate_view_fact(regs, ["word(1)"], fact),
    rws~,
  )
  let post = sd_gate_view_fact(regs, [sd_slice_result(k)], fact)
  let gate = branch(op, test_, yes, tail, post)
  head.then_(gate)
}

///|
fn sd_step_prefix_proto(fact : String) -> Contract {
  let mem = sd_checked_cells(sd_xs)
  exact_contract(
    16,
    sd_regs,
    sd_check_extra + ["keep_ : Bool"],
    sd_regs,
    [],
    region(mem),
    region(mem),
    req=fact,
  )
}

///|
fn sd_pre_valid(ctx : Calls) -> Piece raise {
  let mem = sd_checked_cells(sd_xs)
  let proto = sd_step_prefix_proto(sd_entry_fact)
  let body = sd_entry_context(proto)
  let a = parts(@basics.strip_forall(body).1)
  let regs = sd_regs +
    Array::make(decoder_manifest.functions[16].locals.length(), "word(0)")
  let lc1 = regs.copy()
  lc1[12] = sd_fmt_word
  let lc2 = lc1.copy()
  lc2[11] = sd_phase_word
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
  let read_fmt = ctx.call(
    body,
    "header_read",
    [word("p"), word("word(24)"), sd_xs, frame(0)],
    regs,
    prefix=["p"],
  )
  let read_ph = ctx.call(
    body,
    "header_read",
    [word("p"), word("word(12)"), sd_xs, frame(0)],
    lc1,
    prefix=["p", sd_fmt_word],
  )
  let valid = ctx.call(
    body,
    "valid",
    [word("p"), sd_xs, "sd_verdict(\{sd_xs})", frame(0)],
    lc2,
  )
  let rws = sd_gate_ruleset() +
    [
      @words.word_reduce_conv(tm("val((word(24) : Word[32]))")),
      @words.word_reduce_conv(tm("val((word(12) : Word[32]))")),
      arith("24+4 <= 140"),
      arith("12+4 <= 140"),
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
    sd_gate_view_fact(regs, [], sd_entry_fact),
    rws~,
    vcs=[seq([@tactics.undisch_tac(tm("!\{sd_size_check}")), arw([])])],
  )
  let s_fmt = scalar_piece(
    "screen_fmt",
    body,
    size.exit_(),
    code[5:8].to_owned(),
    read_fmt.entry(),
    rws~,
  )
  let s_ph = scalar_piece(
    "screen_phase",
    body,
    read_fmt.exit_(),
    code[9:12].to_owned(),
    read_ph.entry(),
    rws~,
  )
  let s_val = scalar_piece(
    "screen_state",
    body,
    read_ph.exit_(),
    code[13:14].to_owned(),
    valid.entry(),
    rws~,
  )
  let s_eqz = scalar_piece(
    "screen_eqz",
    body,
    valid.exit_(),
    [code[15]],
    sd_gate_view_fact(lc2, ["wasm_bool(sd_verdict(\{sd_xs}) == word(0))"], sd_entry_fact),
    rws~,
  )
  [load, length, size, s_fmt, read_fmt, s_ph, read_ph, s_val, valid].rev_fold(
    init=s_eqz,
    (acc, p) => p.then_(acc),
  )
}

///|
fn sd_pre_crc(ctx : Calls, pre_valid : Piece) -> Piece raise {
  let mem = sd_checked_cells(sd_xs)
  let proto = sd_step_prefix_proto(sd_after_valid_fact)
  let body = sd_entry_context(proto)
  let code = ops(proto)
  let regs = sd_regs +
    Array::make(decoder_manifest.functions[16].locals.length(), "word(0)")
  regs[12] = sd_fmt_word
  regs[11] = sd_phase_word
  let rws = sd_gate_ruleset()
  let head = pre_valid.specialize([
    ("!(sd_verdict(\{sd_xs}) == word(0)) && (keep_ : Bool)", "(keep_ : Bool)"),
  ])
  let pass = scalar_piece(
    "crc_pass_valid",
    body,
    head.exit_(),
    [code[16]],
    sd_gate_view_fact(regs, [], sd_after_valid_fact),
    rws~,
    vcs=[sd_absurd()],
  )
  let cmp = scalar_piece(
    "crc_cmp_fmt",
    body,
    pass.exit_(),
    code[17:20].to_owned(),
    sd_gate_view_fact(regs, ["wasm_bool(\{sd_fmt_word} == word(2))"], sd_after_valid_fact),
    rws~,
  )
  let frame4 = {
    let cells = mem.copy()
    cells.remove(4) |> ignore
    sd_keep_frame(sd_after_valid_fact, cells)
  }
  let y_ops = sd_arms(code[20], 1)
  let tlen = ctx.call(body, "length", [word("table"), word("cl"), frame4], regs)
  let y_pre = scalar_piece(
    "crc_tlen_load",
    body,
    sd_gate_view_fact(regs, [], sd_after_valid_fact),
    y_ops[:1].to_owned(),
    tlen.entry(),
    rws~,
  )
  let y_cmp = scalar_piece(
    "crc_tlen_cmp",
    body,
    tlen.exit_(),
    y_ops[2:4].to_owned(),
    sd_gate_view_fact(regs, ["wasm_bool(word_ilt(\{word("cl")},word(8192)))"], sd_after_valid_fact),
    rws~,
  )
  let yes = y_pre.then_(tlen).then_(y_cmp)
  let no = scalar_piece(
    "crc_skip",
    body,
    sd_gate_view_fact(regs, [], sd_after_valid_fact),
    sd_arms(code[20], 2),
    sd_gate_view_fact(regs, ["word(0)"], sd_after_valid_fact),
    rws~,
  )
  let check = branch(
    code[20],
    "wasm_bool(\{sd_fmt_word} == word(2))",
    yes,
    no,
    sd_gate_view_fact(regs, [sd_crc_test], sd_after_valid_fact),
  )
  head.then_(pass).then_(cmp).then_(check)
}

///|
fn sd_screen(ctx : Calls, pre_crc : Piece) -> Piece raise {
  let proto = sd_step_prefix_proto(sd_after_crc_fact)
  let body = sd_entry_context(proto)
  let code = ops(proto)
  let regs = sd_regs +
    Array::make(decoder_manifest.functions[16].locals.length(), "word(0)")
  regs[12] = sd_fmt_word
  regs[11] = sd_phase_word
  let rws = sd_gate_ruleset()
  let head = pre_crc.specialize([
    ("\{sd_crc_test} == word(0) && (keep_ : Bool)", "(keep_ : Bool)"),
  ])
  let pass = scalar_piece(
    "screen_pass_crc",
    body,
    head.exit_(),
    [code[21]],
    sd_gate_view_fact(regs, [], sd_after_crc_fact),
    rws~,
    vcs=[sd_absurd()],
  )
  let slices = sd_slice_piece(
    ctx,
    body,
    regs,
    1,
    code[22:26].to_owned(),
    sd_after_crc_fact,
  )
  head.then_(pass).then_(slices)
}
