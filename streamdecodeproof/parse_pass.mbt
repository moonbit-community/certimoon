// The helper arguments use "off" for the input offset. In the outer
// decoder "off" is the destination offset, and "i" is the source offset.
// Keep the dynamic alphabet index distinct from both of them.

///|
fn sd_parse_bind(expr : String, frame : String) -> String raise {
  let sub = @list.List([
    (tm(word("i")), tm(word("off"))),
    (tm(word("n")), tm(word("len"))),
    (tm(word("idx0")), tm(word("i"))),
    (tm(frame), tm("(fp : \{rty})")),
  ])
  @term_syntax.print_term(@kernel.vsubst(sub, tm(expr)))
}

///|
fn sd_parse_test(
  body : @kernel.Term,
  before : @kernel.Term,
  test_ : String,
  guard_ : @kernel.Term,
) -> Piece raise {
  let a = parts(@basics.strip_forall(body).1)
  let rule = normal(
    @bool.ispecl(
      @list.List(
        a[:5].to_owned() +
        parts(before) +
        [tm(word(test_)), tm("2"), tm("(NIL : List[B_e])"), before, a[8]],
      ),
      thm("sl_br_if_st_g"),
    ),
  )
  let need = @basics.dest_imp(@kernel.concl(rule)).0
  let h = @tactics.prove(
    @bool.mk_imp(guard_, need),
    seq([
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          arw([]),
          seq([
            @tactics.disch_tac,
            @tactics.match_mp_tac(thm("sl_nil_st_g")),
            rw([thm("st")]),
          ]),
        ]),
      ),
    ]),
  )
  let safe = normal(
    @simp.rewrite_rule(ths([@lists.thm("APPEND")]))(
      @bool.mp(rule, @bool.undisch(h)),
    ),
  )
  { safe, term: @logic.term_of_bound(module_ok(), safe), }
}

///|
fn sd_parse_pass(ctx : Calls, f : Contract, phase : Int32) -> Unit raise {
  let token = phase == 0
  let name = "parse_" + f.name
  let vars = ["c4 : Word[32]", "c60 : Word[32]"] +
    f.vars[4:f.vars.length() - 1]
    .to_owned()
    .map(x => if x == "i : Word[32]" { "idx0 : Word[32]" } else { x })
  let body = sd_pass_context(vars)
  let fr = region([put_cell(4, "c4"), put_cell(60, "c60")])
  let bind = (s : String) => sd_parse_bind(s, fr)
  let input = if token {
    sd_tok_cells(sd_tok_initial, omit=[0, 108])
  } else {
    sd_hdr_cells(phase, sd_hdr_initial(phase).cells, omit=[0, 108])
  }
  let checks = if token {
    sd_tok_guard
  } else if phase >= 7 {
    sd_hdr_guard(phase) + " && " + sd_rle_choice(phase)
  } else {
    sd_hdr_guard(phase)
  }
  let ph = if phase >= 7 { 7 } else { phase }
  let fact = if token {
    bind(checks)
  } else {
    "\{word("r10")} == word(\{ph}) && (\{bind(checks)})"
  }
  let regs = sd_dispatch_regs()
  let fields = Map([
    (0, word("used0")),
    (4, word("c4")),
    (60, word("c60")),
    (108, word("sub")),
  ])
  let path : OutputPath = {
    name,
    body,
    regs,
    fields,
    stores: input.map(bind),
    guard_: fact,
    serial: 0,
  }
  let code = sd_pass_code()
  let other = sd_arms(code[23], 2)
  let parser = sd_arms(other[4], 2)
  let op = parser[3]
  let arm = sd_arms(op, if token { 1 } else { 2 })
  let response = bind(if token { sd_tok_output } else { sd_hdr_output(phase) })
  let result = if phase >= 7 { "SND(\{response})" } else { response }
  let next = "FST(\{result})"
  let written = "SND(\{result})"
  let pending = if token {
    "wasm_bool(\{word("sub")} == word(1))"
  } else {
    "word(0)"
  }
  let starved = "wasm_bool(\{word(next)} == word(0))"
  let tests = [10, 11, 4, 9].map(k => sd_on(sd_is_phase(k), false)) +
    [sd_on(sd_is_phase(8), token), sd_on(pending, false)]
  let guard_ = tm(tests.join(" && "))
  let start = path.prefix(ctx, guard_)
  let choice = path.pending(ctx, false, token, guard_)
  let call = ctx.call(body, f.name, f.terms().map(bind), regs)
  let args = scalar_piece(
    name + "_args",
    body,
    start.exit_(),
    arm[:arm.length() - 1].to_owned(),
    call.entry(),
    rws=sd_exp_rws() + [@words.thm("WORD_ADD_0"), @arith.thm("ADD_CLAUSES")],
  )
  let returned = sd_exp_view(regs, [next], written)
  let pop = path.scalar(call.exit_(), [], returned)
  let choose = path.gate(
    parser,
    3,
    sd_is_phase(8),
    token,
    args.then_(call).then_(pop),
    guard_,
  )
  regs[26] = word(next)
  let saved = sd_exp_view(regs, [], written)
  let more = tm(sd_on(starved, false))
  let test_ = sd_parse_test(body, saved, starved, more)
  let tee = path.scalar(returned, parser[4:6].to_owned(), test_.entry())
  regs[10] = word(next)
  let reload = path.scalar(
    saved,
    parser[7:].to_owned(),
    sd_exp_view(regs, [], written),
  )
  let read = choose.then_(tee)
  let h = @bool.mk_conj(guard_, more)
  let update = read.then_(test_).then_(reload).under_pair(h)
  let parsed = sd_pass_arm(body, other[4], pending, false, update, h)
  let selected = path.gate(
    code,
    23,
    sd_is_phase(4),
    false,
    choice.under_pair(h).then_(parsed),
    h,
  )
  sd_pass_back(name, start.under_pair(h).then_(selected), h)
  path.parse_exit(start, choice, read, saved, pending, starved, guard_)
}

///|
/// The two paths share their guards up to the last Br_if. Keep that
/// common proof and introduce the corresponding outcome in each arm.
fn Piece::under_pair(self : Piece, h : @kernel.Term) -> Piece raise {
  let (x, y) = @bool.conj_pair(@kernel.assume_rule(h))
  let apply_pair = (t : @kernel.Thm) => {
    @bool.prove_hyp(x, @bool.prove_hyp(y, t))
  }
  { safe: apply_pair(self.safe), term: apply_pair(self.term), }
}
