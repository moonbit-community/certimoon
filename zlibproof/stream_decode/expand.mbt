// The byte preceding the staging area can be borrowed together with the
// previous widths. This gives a single region even at index zero. The
// parser rejects repeat-previous (16) at zero before it calls expand.

///|
let sd_pre_addr = "word_add(\{word("p")},word(255))"

///|
let sd_prior = "(prior : \{bs})"

///|
let sd_old_run = "(old : \{bs})"

///|
let sd_run_base = "word_add(\{word("i")},word(256))"

///|
let sd_run_last = "(word_zx(EL(val(\{word("i")}),\{sd_prior})) : Word[32])"

///|
let sd_run_count = "sd_repeat_count(\{word("sym")},\{word("extra")})"

///|
let sd_run_byte = "sd_repeat_byte(\{word("sym")},\{sd_run_last})"

///|
let sd_run_end = "word_add(\{word("i")},\{sd_run_count})"

///|
let sd_run_total = "word_add(\{word("nl")},\{word("nd")})"

///|
let sd_run_over = "wasm_bool(word_igt(word_add(\{sd_run_count},\{word("i")}),\{sd_run_total}))"

///|
let sd_run_more = "wasm_bool(word_ilt(\{sd_run_end},\{sd_run_total}))"

///|
let sd_run_literal = "wasm_bool(word_ilt(\{word("sym")},word(16)))"

///|
let sd_run_again = "wasm_bool(\{word("sym")} == word(16))"

///|
let sd_run_repeat = "(if wasm_bool(\{word("sym")} == word(18)) == word(0) { word_add(\{word("extra")},word(3)) } else { word_add(extra,word(11)) })"

///|
let sd_run_value = "(if \{sd_run_again} == word(0) { word(0) } else { \{sd_run_last} })"

///|
let sd_run_output = "REPLICATE(val(\{sd_run_count}),(word_zx(\{sd_run_byte}) : Word[8]))"

///|
let sd_padding = "(pad : Word[8])"

///|
fn sd_run_head(index : String) -> Array[String] {
  [put_cell(100, index), put_cell(88, "nl"), put_cell(92, "nd")]
}

///|
fn sd_run_bytes(index : String, widths : String) -> Array[String] {
  sd_run_head(index) +
  [
    "pts(val(\{sd_pre_addr}),\{sd_prior})",
    "pts(val(word_add(\{word("p")},\{sd_run_base})),\{widths})",
  ] +
  sd_table_cells(sd_lrows, sd_drows)[2:].to_owned()
}

///|
fn sd_run_saved() -> Array[String] {
  sd_run_head(sd_run_end) + ["pts(val(\{sd_pre_addr}),[\{sd_padding}])"]
}

///|
let sd_run_input : Array[String] = sd_run_bytes("i", sd_old_run)

///|
let sd_run_filled : Array[String] = sd_run_bytes(sd_run_end, sd_run_output)

///|
let sd_run_room = "val(\{sd_pre_addr})+LENGTH(\{sd_prior}) <= 4294967296 && val(\{word("i")}) < LENGTH(prior)"

///|
let sd_run_writable : String = "0 < val(\{sd_run_count}) && LENGTH(\{sd_old_run}) == val(\{sd_run_count}) && " +
  "val(word_add(\{word("p")},\{sd_run_base}))+val(\{sd_run_count}) <= 4294967296"

///|
let sd_run_complete : String = "APPEND(\{sd_prior},\{sd_run_output}) == APPEND([\{sd_padding}],APPEND(\{sd_lwidth},\{sd_dwidth})) && " +
  "val(\{sd_pre_addr})+LENGTH(prior) == val(word_add(p,\{sd_run_base})) && " +
  "val(\{sd_pre_addr})+1 == val(\{sd_ll_base}) && val(\{sd_ll_base})+LENGTH(ls) == val(\{sd_dd_base}) && " +
  "(\{sd_table_guard})"

///|
let sd_run_limits = "sd_repeat_memory(\{word("p")},\{word("sym")},\{word("extra")},\{word("i")},\{word("nl")},\{word("nd")},\{sd_prior},\{sd_old_run},\{sd_padding},\{sd_ll},\{sd_dd},\{sd_lwidth},\{sd_dwidth},\{sd_lrows},\{sd_drows})"

///|
let sd_run_guard = "(\{sd_run_room}) && \{sd_run_limits}"

///|
let sd_run_ready = "\{sd_run_over} == word(0) && (\{sd_run_guard})"

///|
let sd_run_table_status = "(if wasm_bool(\{sd_table_good}) == word(0) { word(11) } else { word(8) })"

///|
let sd_run_status = "(if \{sd_run_more} == word(0) { \{sd_run_table_status} } else { word(7) })"

///|
fn sd_run_built() -> String {
  "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => ∃ a : \{bs}, ∃ b : \{bs}, " +
  "LENGTH(a) == LENGTH(\{sd_lrows}) && LENGTH(b) == LENGTH(\{sd_drows}) && " +
  "(\{sd_table_good} → sd_canonical(a,0,\{sd_ll},15) && sd_canonical(b,0,\{sd_dd},15)) && " +
  "(\{region(sd_run_saved()+sd_table_cells("a","b"))})(gs,ms,h)"
}

///|
fn sd_region_if(test_ : String, zero : String, other : String) -> String {
  "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
  "(if \{test_} == word(0) { (\{zero})(gs,ms,h) } else { (\{other})(gs,ms,h) })"
}

///|
fn sd_run_after() -> String {
  sd_region_if(sd_run_more, sd_run_built(), region(sd_run_filled))
}

///|
fn sd_last_contract() -> Contract {
  let mem = region(["pts(val(\{sd_pre_addr}),\{sd_prior})"])
  exact_contract(
    10,
    ["p", "i"],
    ["prior : " + bs],
    ["p", "word_add(i,word(255))"],
    [sd_run_last],
    mem,
    mem,
    req=sd_run_room,
    name="last_width",
  )
}

///|
fn sd_last_body(f : Contract) -> @kernel.Thm raise {
  let read = @kernel.inst_rule(
    @list.List([
      (tm(sd_pre_addr), tm(word("P"))),
      (tm(word("i")), tm(word("J"))),
    ]),
    @bool.spec_all(thm("st_load_byte_at")),
  )
  let add = @words.word_rule(
    tm(
      "word_add(\{sd_pre_addr},\{word("i")}) == word_add(p,word_add(i,word(255)))",
    ),
  )
  @logic.record(
    "sd_load_last",
    @bool.gen_all(@simp.rewrite_rule(ths([add]))(read)),
  )
  @logic.sym_prove(
    "sd_last_width_native",
    f.goal(),
    [],
    [],
    rules=["sd_load_last"] + @logic.step_rules,
    kind="theorem",
  )
}

///|
fn sd_expand_contract() -> Contract {
  let args = sd_rle_state_args("sym", "extra", "(fp : \{rty})")
  exact_contract(
    22,
    ["p", "sym", "extra", "i", "nl", "nd"],
    [
      "prior : " + bs,
      "old : " + bs,
      "pad : Word[8]",
      "ll : " + sd_ns,
      "dd : " + sd_ns,
      "ls : " + bs,
      "ds : " + bs,
      "left : " + bs,
      "right : " + bs,
    ],
    ["p", "sym", "extra"],
    [
      "sd_run_response(\{args[:6].to_owned().join(",")},\{sd_ll},\{sd_dd},\{sd_lwidth})",
    ],
    region(sd_run_input),
    "sd_run_result_mem(\{args.join(",")})",
    req=sd_run_guard,
  )
}

///|
fn sd_expand_rules() -> Unit raise {
  def(
    "sd_repeat_count",
    "sd_repeat_count(\{word("sym")},\{word("extra")}) == " +
    "(if \{sd_run_literal} == word(0) { \{sd_run_repeat} } else { word(1) })",
  )
  def(
    "sd_repeat_byte",
    "sd_repeat_byte(\{word("sym")},\{word("last")}) == " +
    "(if \{sd_run_literal} == word(0) { if \{sd_run_again} == word(0) { word(0) } else { last } } else { sym })",
  )
  def(
    "sd_repeat_memory",
    "\{sd_run_limits} == (\{sd_run_over} == word(0) → (\{sd_run_writable}) && (\{sd_run_more} == word(0) → (\{sd_run_complete})))",
  )
  let _ = lemma(
    "sd_join_widths",
    "∀ x : Num, ∀ y : Num, ∀ l : Num, ∀ d : Num, ∀ prior : \{bs}, ∀ filled : \{bs}, ∀ pad : Word[8], ∀ ls : \{bs}, ∀ ds : \{bs}, " +
    "APPEND(prior,filled) == APPEND([pad],APPEND(ls,ds)) && x+LENGTH(prior) == y && x+1 == l && l+LENGTH(ls) == d → " +
    "star(pts(x,prior),pts(y,filled)) == star(pts(x,[pad]),star(pts(l,ls),pts(d,ds)))",
    seq([
      strip,
      @logic.have(
        "LENGTH([\{sd_padding}]) == 1",
        seq([
          rw([@lists.thm("LENGTH")]),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
        ]),
      ),
      @logic.have(
        "pts((x : Num),APPEND(\{sd_prior},(filled : \{bs}))) == pts(x,APPEND([\{sd_padding}],APPEND(\{sd_lwidth},\{sd_dwidth})))",
        arw([]),
      ),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      @simp.pure_rewrite_tac(ths([thm("pts_split")])),
      arw([]),
    ]),
  )
}

///|
fn sd_exp_view(
  regs : Array[String],
  stack : Array[String],
  mem : String,
) -> @kernel.Term raise {
  @equal.rhs(
    @kernel.concl(sd_beta()(tm("st(\{values(stack)},\{values(regs)},\{mem})"))),
  )
}

///|
fn sd_exp_rws() -> Array[@kernel.Thm] {
  [
    "st", "sd_star_frame_pure", "star_pure", "star_pure_r", "sd_star_frame_ex", "star_ex",
  ].map(thm)
}

///|
fn sd_expand_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let compact = arbitrary_labels(tm(f.goal()))
  let open_ = @simp.pure_rewrite_conv(
    ths([thm("sd_run_response"), thm("sd_run_result_mem")]),
  )
  let body = @equal.rhs(@kernel.concl(open_(compact)))
  let a = parts(@basics.strip_forall(body).1)
  let code = ops(f)
  let rws = sd_exp_rws()
  let regs = ["p", "sym", "extra", "word(0)", "word(0)", "word(0)", "word(0)"].map(
    word,
  )
  let before = sd_keep_frame(sd_run_guard, sd_run_input)
  let mut from = a[5]
  let steps = []
  for ix, offset in [100, 88, 92] {
    let xs = sd_run_input[:ix].to_owned() + sd_run_input[ix + 1:].to_owned()
    let v = word(["i", "nl", "nd"][ix])
    let call = ctx.call(
      body,
      "read",
      [word("p"), word("word(\{offset})"), v, sd_keep_frame(sd_run_guard, xs)],
      regs,
    )
    let start = if ix == 0 { 0 } else { ix * 4 - 1 }
    let read = scalar_piece(
      "expand_read_\{offset}",
      body,
      from,
      code[start:4 * ix + 2].to_owned(),
      call.entry(),
      rws~,
    )
    steps.push(read.then_(call))
    from = call.exit_()
    regs[3 + ix] = v
  }
  let empty = sd_exp_view(regs, [], before)
  let literal = scalar_piece(
    "expand_literal_count",
    body,
    empty,
    sd_arms(code[15], 1),
    sd_exp_view(regs, ["word(1)"], before),
    rws~,
  )
  let repeat = scalar_piece(
    "expand_repeat_count",
    body,
    empty,
    sd_arms(code[15], 2),
    sd_exp_view(regs, [sd_run_repeat], before),
    rws~,
  )
  let choose = branch(
    code[15],
    sd_run_literal,
    literal,
    repeat,
    sd_exp_view(
      regs,
      ["if \{sd_run_literal} == word(0) { \{sd_run_repeat} } else { word(1) }"],
      before,
    ),
  )
  let count = scalar_piece(
    "expand_count",
    body,
    from,
    code[11:15].to_owned(),
    choose.entry(),
    rws~,
  ).then_(choose)
  regs[6] = sd_run_count
  let compared = sd_exp_view(regs, [sd_run_over], before)
  let compare = scalar_piece(
    "expand_compare",
    body,
    count.exit_(),
    code[16:23].to_owned(),
    compared,
    rws=rws + [thm("sd_repeat_count")],
  )
  steps.push(count.then_(compare))
  let guard_ = sd_expand_over(body, code[23], regs)
  let width = sd_expand_width(ctx, body, code[31], regs)
  let target = scalar_piece(
    "expand_target",
    body,
    guard_.exit_(),
    code[24:31].to_owned(),
    width.entry(),
    rws~,
  )
  steps.push(guard_.then_(target).then_(width))
  let write = sd_exp_store(ctx, body, code, regs, width.exit_())
  let finish = sd_exp_finish(ctx, body, code[47], regs)
  let ret = scalar_piece("expand_return", body, finish.exit_(), [], a[7], rws~)
  let run = steps.rev_fold(init=write.then_(finish).then_(ret), (rest, step) => {
    step.then_(rest)
  })
  let labels = parts(@basics.strip_forall(tm(f.goal())).1)[8]
  let raw = @equal.rhs(
    @kernel.concl(
      @simp.pure_rewrite_conv(ths([thm("sd_expand_code")]))(
        @basics.strip_forall(compact).1,
      ),
    ),
  )
  let fold = @equal.sym(normal(open_(raw)))
  let checked = @kernel.eq_mp(fold, normal(run.safe))
  ctx.finish(f, {
    ..run,
    safe: @kernel.inst_rule(@list.List([(labels, a[8])]), checked),
  })
}

///|
/// Discharge a local consequence or an early return under the fact known
/// on entry to an If arm. The If rule removes that hypothesis.
fn Piece::arm_end(
  self : Piece,
  condition : String,
  target : @kernel.Term,
  tac : @tactics.Tactic,
  returns~ : Bool = false,
) -> Piece raise {
  let a = parts(@kernel.concl(self.safe))
  let rest = if returns { [tm("(NIL : List[B_e])")] } else { [] }
  let theorem = if returns { "sl_return_st_g" } else { "sl_nil_st_g" }
  let rule = @bool.ispecl(
    @list.List(a[:5].to_owned() + parts(self.exit_()) + rest + [target, a[8]]),
    thm(theorem),
  )
  let need = @basics.dest_imp(@kernel.concl(rule)).0
  let proof = @tactics.prove(
    @bool.mk_imp(tm(condition), need),
    seq([@tactics.disch_tac, @logic.beta_goal(), tac]),
  )
  let safe = @bool.mp(rule, @bool.undisch(proof))
  self.then_({ safe, term: @logic.term_of_bound(module_ok(), safe), })
}

///|
fn sd_expand_over(
  body : @kernel.Term,
  op : @kernel.Term,
  regs : Array[String],
) -> Piece raise {
  let rws = sd_exp_rws()
  let before = sd_keep_frame(sd_run_guard, sd_run_input)
  let init = sd_exp_view(regs, [], before)
  let out = sd_exp_view(regs, [], sd_keep_frame(sd_run_ready, sd_run_input))
  let pushed = sd_exp_view(regs, ["word(11)"], before)
  let yes = scalar_piece(
    "expand_bad_run",
    body,
    init,
    sd_arms(op, 1)[:1].to_owned(),
    pushed,
    rws~,
  ).arm_end(
    "!(\{sd_run_over} == word(0))",
    out,
    seq([
      gen,
      @tactics.disch_tac,
      sd_witness(["(NIL : List[Value])", values(["word(11)"])]),
      arw([@lists.thm("APPEND")]),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      strip,
      arw([]),
    ]),
    returns=true,
  )
  let no = scalar_piece("expand_fits", body, init, [], init, rws~)
  branch(op, sd_run_over, yes, no, out)
}

///|
fn sd_expand_width(
  ctx : Calls,
  body : @kernel.Term,
  op : @kernel.Term,
  regs : Array[String],
) -> Piece raise {
  let rws = sd_exp_rws()
  let mem = sd_keep_frame(sd_run_ready, sd_run_input)
  let args : Array[String] = []
  let start = sd_exp_view(regs, args, mem)
  let no = sd_arms(op, 2)
  let cut = no[3]
  let other = sd_run_input[:3].to_owned() + sd_run_input[4:].to_owned()
  let read = ctx.call(
    body,
    "last_width",
    [word("p"), word("i"), sd_prior, sd_keep_frame(sd_run_ready, other)],
    regs,
    prefix=args,
  )
  let get = scalar_piece(
      "expand_last_args",
      body,
      start,
      sd_arms(cut, 1)[:4].to_owned(),
      read.entry(),
      rws~,
    )
    .then_(read)
    .then_(
      scalar_piece(
        "expand_last_width",
        body,
        read.exit_(),
        [],
        sd_exp_view(regs, args + [sd_run_last], mem),
        rws~,
      ),
    )
  let zero = scalar_piece(
    "expand_zero",
    body,
    start,
    sd_arms(cut, 2),
    sd_exp_view(regs, args + ["word(0)"], mem),
    rws~,
  )
  let pick = branch(
    cut,
    sd_run_again,
    get,
    zero,
    sd_exp_view(regs, args + [sd_run_value], mem),
  )
  let repeat = scalar_piece(
    "expand_repeat",
    body,
    start,
    no[:3].to_owned(),
    pick.entry(),
    rws~,
  ).then_(pick)
  let literal = scalar_piece(
    "expand_single",
    body,
    start,
    sd_arms(op, 1),
    sd_exp_view(regs, args + [word("sym")], mem),
    rws~,
  )
  let width = "if \{sd_run_literal} == word(0) { \{sd_run_value} } else { \{word("sym")} }"
  let prefix = [word("p"), sd_run_base]
  branch(
    op,
    sd_run_literal,
    literal,
    repeat,
    sd_exp_view(regs, prefix + [width], mem),
    prefix~,
  )
}

///|
fn sd_exp_store(
  ctx : Calls,
  body : @kernel.Term,
  code : Array[@kernel.Term],
  regs : Array[String],
  start : @kernel.Term,
) -> Piece raise {
  let rws = sd_exp_rws()
  let left = sd_run_input[:4].to_owned() + sd_run_input[5:].to_owned()
  let fill = ctx.call(
    body,
    "fill_entry",
    [
      word("p"),
      sd_run_base,
      sd_run_byte,
      sd_run_count,
      sd_old_run,
      sd_keep_frame(sd_run_ready, left),
    ],
    regs,
  )
  let need = seq([
    @tactics.undisch_tac(tm(sd_run_limits)),
    arw([thm("sd_repeat_memory")]),
    strip,
    arw([]),
  ])
  let first = scalar_piece(
    "expand_fill",
    body,
    start,
    [code[32]],
    fill.entry(),
    rws=rws + [thm("sd_repeat_byte")],
    vcs=[need],
  ).then_(fill)
  let update = ctx.call(
    body,
    "put_entry",
    [
      word("p"),
      word("word(100)"),
      sd_run_end,
      word("i"),
      sd_keep_frame(sd_run_ready, sd_run_filled[1:].to_owned()),
    ],
    regs,
  )
  let second = scalar_piece(
    "expand_advance",
    body,
    fill.exit_(),
    code[34:39].to_owned(),
    update.entry(),
    rws~,
  ).then_(update)
  let committed = sd_keep_frame(sd_run_ready, sd_run_filled)
  let result = sd_exp_view(regs, [sd_run_more], committed)
  first
  .then_(second)
  .then_(
    scalar_piece(
      "expand_test",
      body,
      update.exit_(),
      code[40:47].to_owned(),
      result,
      rws~,
    ),
  )
}

///|
fn sd_exp_nonover(mem : String) -> String {
  "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => \{sd_run_over} == word(0) && (\{mem})(gs,ms,h)"
}

///|
fn sd_exp_join() -> @tactics.Tactic raise {
  let args = [
    "val(\{sd_pre_addr})",
    "val(word_add(\{word("p")},\{sd_run_base}))",
    "val(\{sd_ll_base})",
    "val(\{sd_dd_base})",
    sd_prior,
    sd_run_output,
    sd_padding,
    sd_lwidth,
    sd_dwidth,
  ]
  seq([
    rw([thm("st")]),
    strip,
    @tactics.undisch_tac(tm(sd_run_limits)),
    arw([thm("sd_repeat_memory")]),
    strip,
    sd_fact("sd_join_widths", args, arw([])),
    @tactics.pop_assum(t => {
      let r = tm("(r : \{@logic.hprop})")
      let eq = @equal.ap_term(
        tm("(q : \{@logic.hprop}) => star(q,(r : \{@logic.hprop}))"),
        t,
      )
      let lift = @bool.gen(
        r,
        @simp.rewrite_rule(ths([thm("star_assoc")]))(normal(eq)),
      )
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([lift])))
    }),
    arw([]),
  ])
}

///|
fn sd_exp_finish(
  ctx : Calls,
  body : @kernel.Term,
  op : @kernel.Term,
  regs : Array[String],
) -> Piece raise {
  let init = sd_exp_view(regs, [], sd_keep_frame(sd_run_ready, sd_run_filled))
  let short = sd_exp_view(
    regs,
    ["word(7)"],
    sd_exp_nonover(region(sd_run_filled)),
  )
  let rws = sd_exp_rws()
  let early = scalar_piece(
    "expand_partial",
    body,
    init,
    sd_arms(op, 1),
    short,
    rws~,
  )
  let setup = sd_arms(op, 2)
  let frame = sd_exp_nonover(region(sd_run_saved()))
  let call = ctx.call(
    body,
    "tables",
    [
      word("p"),
      word("nl"),
      word("nd"),
      sd_ll,
      sd_dd,
      sd_lwidth,
      sd_dwidth,
      sd_lrows,
      sd_drows,
      frame,
    ],
    regs,
    prefix=["word(8)", "word(11)"],
  )
  let view = sd_exp_view(
    regs,
    [],
    sd_keep_frame(
      "(\{sd_table_guard}) && \{sd_run_over} == word(0)",
      sd_run_saved() + sd_table_cells(sd_lrows, sd_drows),
    ),
  )
  let joined = scalar_piece("expand_full", body, init, [], init, rws~).arm_end(
    "\{sd_run_more} == word(0)",
    view,
    sd_exp_join(),
  )
  let args = scalar_piece(
    "expand_tables",
    body,
    view,
    setup[:5].to_owned(),
    call.entry(),
    rws~,
  )
  let built = sd_exp_view(
    regs,
    [sd_run_table_status],
    sd_exp_nonover(sd_run_built()),
  )
  let decide = scalar_piece(
    "expand_decide",
    body,
    call.exit_(),
    setup[6:].to_owned(),
    built,
    rws~,
    vcs=[
      seq([
        sd_witness(["(a : \{bs})", "(b : \{bs})"]),
        arw(rws),
        @tactics.first_assum(t => @tactics.accept_tac(t)),
      ]),
    ],
  )
  let finish = joined.then_(args).then_(call).then_(decide)
  branch(
    op,
    sd_run_more,
    early,
    finish,
    sd_exp_view(regs, [sd_run_status], sd_exp_nonover(sd_run_after())),
  )
}
