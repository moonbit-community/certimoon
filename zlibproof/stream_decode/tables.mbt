// Index 21 builds the two data alphabets. A zero width for the
// end-of-block symbol prevents even the first call to the builder.

///|
let sd_ll = "(ll : \{sd_ns})"

///|
let sd_dd = "(dd : \{sd_ns})"

///|
let sd_lwidth = "(ls : \{bs})"

///|
let sd_dwidth = "(ds : \{bs})"

///|
let sd_lrows = "(left : \{bs})"

///|
let sd_drows = "(right : \{bs})"

///|
let sd_ll_base = "word_add(\{word("p")},word(256))"

///|
let sd_dd_off = "word_add(\{word("nl")},word(256))"

///|
let sd_dd_base = "word_add(\{word("p")},\{sd_dd_off})"

///|
let sd_eob = "(word_zx(EL(256,\{sd_lwidth})) : Word[32])"

///|
let sd_table_regs : Array[String] = ["p", "nl", "nd"].map(word)

///|
let sd_literal_good = "sd_accept(\{sd_ll},15,\{word("word(0)")})"

///|
let sd_distance_good = "sd_accept(\{sd_dd},15,\{word("word(1)")})"

///|
let sd_table_tail = "(if wasm_bool(\{sd_literal_good}) == word(0) { false } else { \{sd_distance_good} })"

///|
let sd_table_good = "(if \{sd_eob} == word(0) { false } else { \{sd_table_tail} })"

///|
let sd_table_guard : String = "val(\{word("nl")}) == LENGTH(\{sd_ll}) && 256 < LENGTH(ll) && LENGTH(ll) <= 288 && " +
  "val(\{word("nd")}) == LENGTH(\{sd_dd}) && 0 < LENGTH(dd) && LENGTH(dd) <= 32 && " +
  "LENGTH(\{sd_lwidth}) == LENGTH(ll) && LENGTH(\{sd_dwidth}) == LENGTH(dd) && " +
  "sd_widths(ls,0,ll) && sd_widths(ds,0,dd) && ALL((w : Num) => w <= 15,ll) && ALL((w : Num) => w <= 15,dd) && " +
  "val(\{sd_ll_base})+LENGTH(ls) <= 4294967296 && val(\{sd_dd_base})+LENGTH(ds) <= 4294967296 && " +
  "val(word_add(p,word(4096)))+LENGTH(\{sd_lrows}) <= 4294967296 && val(word_add(p,word(5120)))+LENGTH(\{sd_drows}) <= 4294967296 && " +
  "768 <= LENGTH(left) && 256 <= LENGTH(right)"

///|
fn sd_table_cells(left : String, right : String) -> Array[String] {
  [
    "pts(val(\{sd_ll_base}),\{sd_lwidth})",
    "pts(val(\{sd_dd_base}),\{sd_dwidth})",
    "pts(val(word_add(\{word("p")},word(4096))),\{left})",
    "pts(val(word_add(\{word("p")},word(5120))),\{right})",
  ]
}

///|
fn sd_tables_after(ok : String) -> String {
  "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => ∃ a : \{bs}, ∃ b : \{bs}, " +
  "LENGTH(a) == LENGTH(\{sd_lrows}) && LENGTH(b) == LENGTH(\{sd_drows}) && " +
  "(\{ok} → sd_canonical(a,0,\{sd_ll},15) && sd_canonical(b,0,\{sd_dd},15)) && " +
  "(\{region(sd_table_cells("a","b"))})(gs,ms,h)"
}

///|
fn sd_eob_contract() -> Contract {
  let buf = region(["pts(val(\{sd_ll_base}),\{sd_lwidth})"])
  exact_contract(
    10,
    ["p"],
    ["ls : " + bs],
    ["p", "word(512)"],
    [sd_eob],
    buf,
    buf,
    req="val(\{sd_ll_base})+LENGTH(\{sd_lwidth}) <= 4294967296 && 256 < LENGTH(ls)",
    name="read_eob",
  )
}

///|
fn sd_eob_body(f : Contract) -> @kernel.Thm raise {
  let read = @kernel.inst_rule(
    @list.List([
      (tm(sd_ll_base), tm(word("P"))),
      (tm(word("word(256)")), tm(word("J"))),
    ]),
    @bool.spec_all(thm("st_load_byte_at")),
  )
  let add = @words.word_rule(
    tm("word_add(\{sd_ll_base},word(256)) == word_add(p,word(512))"),
  )
  @logic.record(
    "sd_load_eob",
    @bool.gen_all(
      @equal.conv_rule(
        @words.word_reduce_conv,
        @simp.rewrite_rule(ths([add]))(read),
      ),
    ),
  )
  @logic.sym_prove(
    "sd_read_eob_native",
    f.goal(),
    [],
    [],
    rules=["sd_load_eob"] + @logic.step_rules,
    kind="theorem",
  )
}

///|
fn sd_tables_contract() -> Contract {
  exact_contract(
    23,
    ["p", "nl", "nd"],
    [
      "ll : " + sd_ns,
      "dd : " + sd_ns,
      "ls : " + bs,
      "ds : " + bs,
      "left : " + bs,
      "right : " + bs,
    ],
    sd_table_regs,
    ["wasm_bool(\{sd_table_good})"],
    region(sd_table_cells(sd_lrows, sd_drows)),
    sd_tables_after(sd_table_good),
    req=sd_table_guard,
  )
}

///|
fn sd_tables_rule() -> Unit raise {
  let vals = "∀ ls : \{bs}, ∀ ll : \{sd_ns}, ∀ dd : \{sd_ns}, "
  let _ = lemma(
    "sd_tables_correct",
    vals +
    "sd_widths(ls,0,ll) && 256 < LENGTH(ll) → " +
    "(\{sd_table_good} == (valid_litlen_tree(ll) && valid_distance_tree(dd)))",
    seq([
      rw([thm("sd_widths"), thm("zbyte"), @arith.thm("ADD_CLAUSES")]),
      strip,
      @logic.have(
        "val(\{sd_eob}) == EL(256,\{sd_ll})",
        seq([
          rw([thm("val_byte_zx")]),
          @tactics.first_assum(@tactics.match_mp_tac),
          arw([]),
        ]),
      ),
      arw([
        thm("wasm_bool_zero"),
        thm("sd_accept"),
        thm("valid_litlen_tree"),
        thm("valid_distance_tree"),
        arith("!(15 == 7)"),
      ]),
      arw([
        @equal.gsym(@words.thm("VAL_EQ")),
        @words.thm("VAL_WORD_0"),
        @words.thm("VAL_WORD_1"),
        arith("!(0 == 1)"),
      ]),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([])])),
      @meson.meson_tac(ths([])),
    ]),
    kind="theorem",
  )
}

///|
fn sd_tables_view(stack : Array[String], mem : String) -> @kernel.Term raise {
  @equal.rhs(
    @kernel.concl(
      sd_beta()(tm("st(\{values(stack)},\{values(sd_table_regs)},\{mem})")),
    ),
  )
}

///|
fn sd_tables_output(ok : String) -> @kernel.Term raise {
  sd_tables_view(["wasm_bool(\{ok})"], sd_tables_after(ok))
}

///|
fn sd_keep_left(cells : Array[String]) -> String {
  "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => ∃ a : \{bs}, LENGTH(a) == LENGTH(\{sd_lrows}) && " +
  "(\{sd_literal_good} → sd_canonical(a,0,\{sd_ll},15)) && (\{sd_table_guard}) && (\{region(cells)})(gs,ms,h)"
}

///|
fn sd_tables_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let orig = tm(f.goal())
  let body = arbitrary_labels(orig)
  let inner = body
  let a = parts(@basics.strip_forall(body).1)
  let code = ops(f)
  let yes = sd_arms(code[3], 1)
  let build_d = sd_arms(yes[7], 1)
  let cells = sd_table_cells(sd_lrows, sd_drows)
  let built = sd_table_cells("a", sd_drows)
  let m = sd_keep_frame(sd_table_guard, cells)
  let placed = sd_keep_left(built)
  let init = sd_tables_view([], m)
  let split = sd_tables_view([], placed)
  let p = word("p")
  let carry = sd_keep_frame(sd_table_guard, [cells[1], cells[2], cells[3]])
  let load = ctx.call(body, "read_eob", [p, sd_lwidth, carry], sd_table_regs)
  let left = ctx.call(
    inner,
    "build",
    [
      p,
      word("word(256)"),
      word("nl"),
      word("word(4096)"),
      word("word(15)"),
      word("word(0)"),
      sd_lrows,
      sd_lwidth,
      sd_ll,
      sd_keep_frame(sd_table_guard, [cells[1], cells[3]]),
    ],
    sd_table_regs,
  )
  let right = ctx.call(
    inner,
    "build",
    [
      p,
      sd_dd_off,
      word("nd"),
      word("word(5120)"),
      word("word(15)"),
      word("word(1)"),
      sd_drows,
      sd_dwidth,
      sd_dd,
      sd_keep_left([built[0], built[2]]),
    ],
    sd_table_regs,
  )
  let zero = lemma(
    "sd_false_word",
    "wasm_bool(false) == word(0)",
    rw([@wasm.thm("wasm_bool")]),
  )
  let across = lemma(
    "sd_star_frame_ex",
    "∀ q : (A) -> \{@logic.hprop}, ∀ r : \{@logic.hprop}, " +
    "star(r,(h1 : \{heap}) => ∃ x : A, q(x,h1)) == ((h : \{heap}) => ∃ x : A, star(r,q(x),h))",
    seq([rw([@class.thm("FUN_EQ_THM"), thm("star")]), @meson.meson_tac(ths([]))]),
  )
  let pure = lemma(
    "sd_star_frame_pure",
    "∀ c : Bool, ∀ q : \{@logic.hprop}, ∀ r : \{@logic.hprop}, " +
    "star(r,(h1 : \{heap}) => c && q(h1)) == ((h : \{heap}) => c && star(r,q,h))",
    rw([@class.thm("FUN_EQ_THM"), thm("star_pure_r")]),
  )
  let rws = [
    pure,
    across,
    thm("wasm_bool_zero"),
    thm("st"),
    thm("star_pure_r"),
    thm("star_pure"),
    thm("star_ex"),
    zero,
    @words.thm("VAL_WORD_0"),
    @words.thm("VAL_WORD_1"),
    @words.word_reduce_conv(tm("val(\{word("word(15)")} )")),
  ]
  let clean = seq([
    @tactics.repeat_tac(@tactics.pop_assum(t => @tactics.mp_tac(t))),
    rw(rws),
    strip,
    arw(rws),
  ])
  let check = scalar_piece(
      "tables_eob_args",
      body,
      a[5],
      code[:2].to_owned(),
      load.entry(),
      rws~,
    )
    .then_(load)
    .then_(
      scalar_piece(
        "tables_eob_result",
        body,
        load.exit_(),
        [],
        sd_tables_view([sd_eob], m),
        rws~,
      ),
    )
  let literal = scalar_piece(
      "tables_ll_args",
      inner,
      init,
      yes[:6].to_owned(),
      left.entry(),
      rws~,
      vcs=[@int.asm_arith_tac],
    )
    .then_(left)
    .then_(
      scalar_piece(
        "tables_ll_result",
        inner,
        left.exit_(),
        [],
        sd_tables_view(["wasm_bool(\{sd_literal_good})"], placed),
        rws~,
        vcs=[
          seq([
            sd_witness(["(built : \{bs})"]),
            clean,
            @meson.asm_meson_tac(ths([])),
          ]),
        ],
      ),
    )
  let distance = scalar_piece(
      "tables_dd_args",
      inner,
      split,
      build_d[:8].to_owned(),
      right.entry(),
      rws~,
      vcs=[
        seq([
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.try_tac(sd_witness(["(a : \{bs})"])),
          arw(rws),
          @int.asm_arith_tac,
        ]),
      ],
    )
    .then_(right)
    .then_(
      scalar_piece(
        "tables_dd_result",
        inner,
        right.exit_(),
        build_d[9:].to_owned(),
        sd_tables_view(
          ["wasm_bool(\{sd_distance_good})"],
          sd_tables_after(sd_table_tail),
        ),
        rws~,
        vcs=[
          seq([
            sd_witness(["(a : \{bs})", "(built : \{bs})"]),
            clean,
            @tactics.try_tac(@class.cond_cases_tac),
            arw(rws),
            @meson.asm_meson_tac(ths([])),
          ]),
        ],
      ),
    )
  let no_d = scalar_piece(
    "tables_bad_ll",
    inner,
    split,
    sd_arms(yes[7], 2),
    sd_tables_output("false"),
    rws~,
    vcs=[seq([sd_witness(["(a : \{bs})", sd_drows]), arw(rws)])],
  )
  let no_l = scalar_piece(
    "tables_no_eob",
    inner,
    init,
    sd_arms(code[3], 2),
    sd_tables_output("false"),
    rws~,
    vcs=[seq([sd_witness([sd_lrows, sd_drows]), arw(rws)])],
  )
  let second = branch(
    yes[7],
    "wasm_bool(\{sd_literal_good})",
    distance,
    no_d,
    sd_tables_output(sd_table_tail),
  )
  let first = branch(
    code[3],
    sd_eob,
    literal.then_(second),
    no_l,
    sd_tables_output(sd_table_good),
  )
  let close = scalar_piece("tables_return", body, first.exit_(), [], a[7], rws~)
  let run = check.then_(first).then_(close)
  let fixed = parts(@basics.strip_forall(orig).1)[8]
  ctx.finish(f, {
    ..run,
    safe: @kernel.inst_rule(@list.List([(fixed, a[8])]), run.safe),
  })
}
