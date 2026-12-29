// The last header arm has two legal entry points. A fresh run reads
// the code-length symbol. A saved repeat already has that symbol in
// word 104. Both paths use exactly the same extra-field suffix.

///|
let sd_rle_extra : Array[String] = [
  "input : " + bs,
  "clrows : " + bs,
  "prior : " + bs,
  "old : " + bs,
  "pad : Word[8]",
  "ll : " + sd_ns,
  "dd : " + sd_ns,
  "ls : " + bs,
  "ds : " + bs,
  "left : " + bs,
  "right : " + bs,
]

///|
fn sd_rle_choice(phase : Int32) -> String {
  let test_ = "wasm_bool(\{word("repeat0")} == word(0)) == word(0)"
  if phase == 7 {
    "!(\{test_})"
  } else {
    test_
  }
}

///|
fn sd_rle_guard(phase : Int32) -> String {
  let used = "FST(sd_search(15-val(\{word("depth0")}),\{word("len")},(input : \{bs}),\{sd_cl_rows},word(19),\{sd_hinitial.map(word).join(",")}))"
  let next = if phase == 7 {
    "val(\{used}) <= val(\{word("len")}) && "
  } else {
    ""
  }
  "\{next}val(\{word("depth0")}) < 15 && \{sd_cl_table}+LENGTH(\{sd_cl_rows}) <= 4294967296 && " +
  "192+2*val(\{word("word(19)")}) <= LENGTH(clrows) && (\{sd_run_room}) && FST(\{sd_hdr_output(phase)})"
}

///|
fn sd_run_bind(expr : String, sym : String, extra : String) -> String {
  expr
  .replace_all(old=word("sym"), new=word(sym))
  .replace_all(old=word("extra"), new=word(extra))
}

///|
fn sd_rle_frame(ws : Array[String]) -> String {
  region(sd_hdr_cells(7, ws, omit=[100, 88, 92, 256]))
}

///|
fn sd_rle_state_args(sym : String, x : String, fr : String) -> Array[String] {
  [
    word("p"),
    word(sym),
    word(x),
    word("i"),
    word("nl"),
    word("nd"),
    sd_prior,
    sd_old_run,
    sd_padding,
    sd_ll,
    sd_dd,
    sd_lwidth,
    sd_dwidth,
    sd_lrows,
    sd_drows,
    fr,
  ]
}

///|
fn sd_rle_defs() -> Unit raise {
  let args = sd_rle_state_args("sym", "extra", "(fp : \{rty})")
  let ans = "if \{sd_run_over} == word(0) { \{sd_run_status} } else { word(11) }"
  def(
    "sd_run_response",
    "sd_run_response(\{args[:3].to_owned().join(",")},\{args[3:6].to_owned().join(",")},\{sd_ll},\{sd_dd},\{sd_lwidth}) == (\{ans})",
  )
  let mem = sd_region_if(sd_run_over, sd_run_after(), region(sd_run_input))
  def("sd_run_result_mem", "sd_run_result_mem(\{args.join(",")}) == (\{mem})")
}

///|
fn sd_rle_expand(
  args : Array[String],
  cells : Array[String],
  stack : Array[String],
  prefix : Array[String],
) -> (String, Array[String], Array[String]) {
  let xs = sd_rle_state_args(args[1], args[2], sd_rle_frame(cells))
  cells.push(args[1])
  cells.push(args[2])
  stack.push(
    "sd_run_response(\{xs[:6].to_owned().join(",")},\{sd_ll},\{sd_dd},\{sd_lwidth})",
  )
  ("expand", xs, prefix)
}

///|
fn sd_rle_memory(ws : Array[String]) -> String {
  let xs = sd_rle_state_args(ws[25], ws[26], sd_rle_frame(ws))
  "sd_run_result_mem(\{xs.join(",")})"
}

///|
fn sd_rle_limit(ws : Array[String]) -> String {
  if ws.length() == 27 {
    sd_run_bind(sd_run_limits, ws[25], ws[26])
  } else {
    "true"
  }
}

///|
fn sd_rle_enter(
  span : TokSpan,
  body : @kernel.Term,
  serial : Ref[Int32],
  from : @kernel.Term,
  code : Array[@kernel.Term],
  args : Array[String],
  call : Piece,
) -> Piece raise {
  let ws = span.end_.cells[:25].to_owned()
  let phase = span.first.phase
  let stack = args[:3].to_owned()
  let pre = sd_exp_view(span.end_.regs, stack, sd_hdr_mem(phase, ws))
  let leaf = TokPath::Result(span, true)
  let result = leaf.result()
  let run = scalar_piece(
    sd_tok_id(serial),
    body,
    from,
    code,
    pre,
    rws=sd_exp_rws(),
  )
  run.arm_end(
    "\{sd_hdr_output(phase)} == \{result}",
    call.entry(),
    seq([
      gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      sd_witness([values(stack)]),
      arw(sd_stars() + [@lists.thm("APPEND")]),
      @tactics.undisch_tac(tm("FST(\{sd_hdr_output(phase)})")),
      arw([@pair.thm("FST")]),
      @tactics.disch_tac,
      arw([]),
      sd_fx_normalize(),
    ]),
  )
}

///|
fn TokPath::resume_after(
  path : TokPath,
  more : Array[@kernel.Term],
) -> TokPath raise {
  match path {
    Result(span, false) => Resume(span, sd_token_path(more, span.end_))
    Test(span, op, y, n, true) => Test(span, op, y, n.resume_after(more), true)
    _ => raise Failure("no fallthrough in repeat decoder")
  }
}

///|
fn TokPath::resumption(path : TokPath) -> TokPath raise {
  match path {
    Resume(_, remainder) => remainder
    Test(_, _, _, rest, true) => rest.resumption()
    _ => raise Failure("missing repeat continuation")
  }
}

///|
fn sd_rle_path(code : Array[@kernel.Term], state : TokState) -> TokPath raise {
  let (prefix, k) = sd_token_span(code[16:].to_owned(), state)
  let op = code[16 + k]
  let more = code[17 + k:].to_owned()
  if state.phase == 7 {
    sd_token_path(sd_arms(op, 1), prefix.end_).resume_after(more)
  } else {
    sd_token_path(more, prefix.end_)
  }
}

///|
fn sd_rle_dispatch(
  ctx : Calls,
  body : @kernel.Term,
  path : TokPath,
  code : Array[@kernel.Term],
  state : TokState,
  serial : Ref[Int32],
) -> Piece raise {
  let phase = state.phase
  let (prefix, k) = sd_token_span(code[16:].to_owned(), state)
  let op = code[16 + k]
  let c = word(prefix.stack[0])
  let intro = prefix.prove(ctx, body, serial)
  let pre = prefix.end_.view([])
  let post = normal_target(body)
  let h = tm(sd_rle_choice(phase))
  let remaining = if phase == 7 { path.resumption() } else { path }
  let suffix = remaining.prove(ctx, body, serial, post)
  let next = if phase == 7 {
    suffix.guarded(remaining.expected())
  } else {
    suffix
  }
  let into = if phase == 7 { next.entry() } else { pre }
  let pos = tm("!(\{c} == word(0))")
  let neg = tm("\{c} == word(0)")
  let wrong = if phase == 7 { neg } else { pos }
  let bad = @bool.undisch(
    @bool.undisch(
      @class.taut(@bool.mk_imp(h, @bool.mk_imp(wrong, tm("false")))),
    ),
  )
  let dead = sd_impossible(body, op, phase != 7, pre, into, bad)
  let active = if phase == 7 {
    path.prove(ctx, body, serial, into)
  } else {
    scalar_piece(sd_tok_id(serial), body, pre, [], pre, rws=sd_exp_rws())
  }
  let result = @bool.spec_all(thm("sd_\{sd_hdr_name(phase)}_result"))
  let live = Piece::{
    safe: @bool.prove_hyp(result, active.safe),
    term: @bool.prove_hyp(result, active.term),
  }
  let gate = if phase == 7 {
    branch(op, c, live, dead, into, hyp=h)
  } else {
    branch(op, c, dead, live, into, hyp=h)
  }
  let run = intro.then_(gate).then_(next)
  {
    safe: @bool.prove_hyp(result, run.safe),
    term: @bool.prove_hyp(result, run.term),
  }
}

///|
fn normal_target(body : @kernel.Term) -> @kernel.Term raise {
  let post = parts(@basics.strip_forall(body).1)[7]
  @equal.rhs(@kernel.concl(sd_beta()(post)))
}
