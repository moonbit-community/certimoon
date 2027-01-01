// A token commits only after its entire command has been checked.
// The bit position start is retained so every successful back edge
// strictly decreases the remaining input, even when EOB emits no bytes.

///|
fn decoded(test_ : String) -> String {
  token_registers(
    ["start", "j"],
    "\{prior} && start < p && j <= 285 && ztoken(\{task_args},(j,p)) == \{res} && \{test_}",
    [(9, "j")],
  )
}

///|
fn token_rules() -> Array[@kernel.Thm] raise {
  [thm("ztoken"), thm("token_command")] + commit_rules()
}

///|
fn symbol_cut() -> Fragment raise {
  let normalize = seq([
    get_fact("zlit_rank", ["(d : Num)", "(c : Num)"]),
    use_words(),
    comparisons(),
  ])
  let invalid = seq([
    normalize,
    resolve_by("ztoken", token_rules() + [arith("∀ n : Num, !(SUC(n) <= n)")]),
    member_done(),
  ])
  let found = seq([
    normalize,
    witnesses({
      "ll": "fixed_litlen_lengths",
      "dl": "fixed_dist_lengths",
      "mode": "1",
      "j": "zlit_symbol((d : Num),(c : Num))",
    }),
    arw([thm("zbooks")]),
    calc(),
    rw([]),
    @int.asm_arith_tac,
  ])
  cut(
    "zlit_symbol_check",
    Alphabet::Literal.hit(),
    token_parts(0).2,
    Alphabet::Literal.input(false),
    Alphabet::Literal.arms(),
    [invalid, found],
    rules=["zselect32"],
  )
}

///|
fn token_facts() -> @tactics.Tactic raise {
  seq([
    comparisons(),
    have(
      "!((p : Num) == 0) && !(285 < (j : Num)) && p <= \{bit_end}",
      @int.asm_arith_tac,
    ),
    @logic.split_conjs(),
  ])
}

///|
fn eob_cut() -> Fragment raise {
  let done = seq([
    token_facts(),
    have("(j : Num) == 256", @int.asm_arith_tac),
    @logic.subst_only("j"),
    get_fact("zrewind", ["(p : Num)", "(b : Num)", "(i : Num)"]),
    get_fact("zconsume", [source, "(p : Num)", "(b : Num)", "MOD((b : Num),8)"]),
    witnesses({ "i": "(i : Num)-DIV((b : Num),8)", "b": "MOD((b : Num),8)" }),
    resolve_by("ztoken", token_rules() + [thm("zafter"), arith("!(256 < 256)")]),
    arw([]),
    @int.asm_arith_tac,
  ])
  let more = seq([comparisons(), witnesses({}), arw([]), @int.asm_arith_tac])
  cut(
    "zeob",
    decoded("true"),
    token_parts(1).0[:4].to_owned(),
    decoded("!(j == 256)"),
    [end_block()] + outer_labels(),
    [done, more],
  )
}

///|
fn literal_cut() -> Fragment raise {
  let full = seq([
    token_facts(),
    have("!(SUC(LENGTH(\{history})) <= \{capacity})", @int.asm_arith_tac),
    resolve_by("ztoken", token_rules() + [arith("∀ n : Num, !(SUC(n) <= n)")]),
    member_done(),
  ])
  let space = seq([
    token_facts(),
    have(
      "LENGTH(\{history}) < \{capacity} && SUC(LENGTH(hist)) <= \{capacity}",
      @int.asm_arith_tac,
    ),
    @logic.split_conjs(),
  ])
  let store = seq([space, asimp([thm("zbuffer_length")])])
  let literal = seq([
    space,
    have("SUC((fuel : Num)-1) == fuel", @int.asm_arith_tac),
    witnesses({
      "fuel": "(fuel : Num)-1",
      "hist": "CONS(word((j : Num)),\{history})",
    }),
    take_star(),
    asimp([
      thm("zbuffer_store"),
      @words.thm("WORD_ZX_WORD_SIMPLE"),
      @words.thm("DIMINDEX_8"),
      @words.thm("DIMINDEX_32"),
      arith("8 <= 32"),
    ]),
    strip(),
    arw([
      @equal.gsym(@words.thm("WORD_ADD")),
      @lists.thm("LENGTH"),
      arith("!(1 == 0)"),
    ]),
    resolve_by("ztoken", token_rules()),
    arw([@arith.thm("ADD1")]),
    @int.asm_arith_tac,
  ])
  let match_ = seq([comparisons(), witnesses({}), arw([]), @int.asm_arith_tac])
  cut(
    "zliteral",
    decoded("!(j == 256)"),
    token_parts(1).0[4:8].to_owned(),
    decoded("257 <= j"),
    [end_block()] + outer_labels(),
    [full, store, literal, match_],
    rules=["zstore"],
  )
}

///|
fn length_cut() -> Fragment raise {
  let j = "(j : Num)-257"
  let apply = seq([
    get_fact("zword_sub", ["(j : Num)", "257"]),
    use_words(),
    get_fact(
      if source_leaf() { "source_length_field" } else { "zlength_field" },
      [j],
    ),
    use_words(),
    have(
      "!((p : Num) == 0) && !(285 < (j : Num)) && !(j < 256) && !(j == 256)", @int.asm_arith_tac,
    ),
    @logic.split_conjs(),
    witnesses({ "j": j }),
    resolve_by("ztoken", [
      thm("ztoken"),
      thm("token_command"),
      thm("zlength"),
      @pair.thm("FST"),
      @pair.thm("SND"),
    ]),
    @int.asm_arith_tac,
  ])
  cut(
    "zlength_base",
    decoded("257 <= j"),
    token_parts(1).0[8:].to_owned(),
    Field::LengthExtra.entry(),
    [end_block()] + outer_labels(),
    [apply],
    rules=["zselect32"],
  )
}

///|
fn distance_start() -> String {
  token_registers(
    ["start", "n"],
    "\{prior} && start < p && 0 < n && n <= 258 && zdistance(\{task_args},n,zsearch(input,p,dl,0,0)) == \{res}",
    [(15, "n")],
  )
}

///|
fn distance_decoded() -> String {
  token_registers(
    ["start", "n", "c"],
    "\{prior} && start < p && 0 < n && n <= 258 && c < 32 && zdistance(\{task_args},n,(c,p)) == \{res}",
    [(15, "n"), (9, "c")],
  )
}

///|
fn distance_cut() -> Fragment raise {
  let base = seq([
    comparisons(),
    get_fact(
      if source_leaf() { "source_distance_field" } else { "zdistance_field" },
      ["(c : Num)"],
    ),
    use_words(),
    witnesses({ "j": "(c : Num)" }),
    arw([]),
    @int.asm_arith_tac,
  ])
  let fail = seq([
    comparisons(),
    have("30 <= (c : Num)", @int.asm_arith_tac),
    resolve_by(
      "zdistance",
      [thm("zdistance"), thm("distance_command")] + commit_rules(),
    ),
    member_done(),
  ])
  cut(
    "zdistance_base",
    distance_decoded(),
    token_parts(3).0,
    Field::DistanceExtra.entry(),
    [end_block()] + outer_labels(),
    [fail, base],
    rules=["zselect32"],
  )
}

///|
fn match_ready(inside~ : Bool = false) -> String {
  let check = if inside { "offset <= LENGTH(hist) && " } else { "" }
  token_registers(
    ["start", "n", "offset"],
    "\{prior} && start < p && 0 < n && n <= 258 && 1 <= offset && offset <= 32768 && \{check}zmatch(\{task_args},n,p,offset) == \{res}",
    [(15, "n"), (20, "offset")],
  )
}

///|
fn extra_cut(is_len : Bool) -> Fragment raise {
  let j = "(j : Num)"
  let table = if is_len { "len" } else { "dist" }
  let name = if is_len { "zlength" } else { "zdistance" }
  let k = "EL(\{j},\{table}_extra)"
  let value = "EL(\{j},\{table}_base)+le_bits(\{source},(p : Num),\{k})"
  let changes = { "p": "(p : Num)+\{k}", "b": "(b : Num)-\{k}" }
  let (pre, ops, post, rules) = if is_len {
    changes["n"] = value
    changes["c"] = "0"
    changes["d"] = "0"
    (
      Field::LengthExtra.ready(),
      token_path(2)[:18].to_owned(),
      distance_start(),
      ["zlength", "length_command", "zdistance", "zsearch_start"],
    )
  } else {
    changes["offset"] = value
    (
      Field::DistanceExtra.ready(),
      token_parts(4).0[:18].to_owned(),
      match_ready(),
      ["zdistance", "distance_command", "zmatch"],
    )
  }
  let field_rule = if source_leaf() {
    if is_len {
      "source_length_field"
    } else {
      "source_distance_field"
    }
  } else {
    name + "_field"
  }
  let read = seq([
    get_fact(field_rule, [j]),
    get_fact("zconsume", [source, "(p : Num)", "(b : Num)", k]),
    use_words(),
    @tactics.assume_tac(at("le_bits_bound", [k, source, "(p : Num)"])),
    have(
      "(p : Num)+\{k} <= \{bit_end} && !(p == 0) && !(30 <= \{j})",
      @int.asm_arith_tac,
    ),
    @logic.split_conjs(),
    witnesses(changes),
    resolve_by(
      name,
      rules.map(thm) +
      [
        thm("in_bits"),
        @pair.thm("FST"),
        @pair.thm("SND"),
        @equal.gsym(@words.thm("WORD_ADD")),
      ],
    ),
    calc(),
    arw([thm("zsearch_start")]),
    @int.asm_arith_tac,
  ])
  cut(name + "_extra", pre, ops, post, [end_block()] + outer_labels(), [read])
}

///|
fn match_cut() -> Fragment raise {
  let ops = token_parts(4).0
  let rules = [thm("zmatch"), thm("match_command")] + commit_rules()
  let d = "(offset : Num)"
  let out = "LENGTH(\{history})"
  let invalid = (test_ : String) => {
    seq([
      comparisons(),
      have(test_, @int.asm_arith_tac),
      resolve_by("zmatch", rules),
      member_done(),
    ])
  }
  let header = seq([
    sub_test(capacity, out, "(n : Num)"),
    comparisons(),
    have(
      "\{d} <= \{out} && \{d} <= \{out}+LENGTH((seed : \{bs})) && offset <= (win : Num) && (p : Num) <= \{bit_end}",
      @int.asm_arith_tac,
    ),
    @logic.split_conjs(),
    get_fact("seed_copy_inside",["(n : Num)",d,history,"(seed : \{bs})"]),
  ])
  let full = seq([
    header,
    have("!(\{out}+(n : Num) <= \{capacity})", @int.asm_arith_tac),
    resolve_by("zmatch", rules),
    member_done(),
  ])
  let copy = seq([
    header,
    have("\{out}+(n : Num) <= \{capacity}", @int.asm_arith_tac),
    witnesses({}),
    resolve_by("zmatch", rules),
    @int.asm_arith_tac,
  ])
  cut(
    "zmatch_check",
    match_ready(inside=true),
    ops[22:ops.length()-4].to_owned(),
    copy_state(true, "n <= 258"),
    [end_block()] + outer_labels(),
    [
      invalid("!(\{d} <= (win : Num))"),
      full,
      copy,
    ],
  )
}

///|
fn compressed_tokens() -> Fragment raise {
  Alphabet::Literal
  .both_decoders()
  .then_(eob_cut())
  .then_(literal_cut())
  .then_(length_cut())
  .then_(Field::LengthExtra.refill(token_parts(1).1))
  .then_(extra_cut(true))
  .then_(Alphabet::Distance.both_decoders())
  .then_(distance_cut())
  .then_(Field::DistanceExtra.refill(token_parts(3).1))
  .then_(extra_cut(false))
  .then_(dict_cut())
  .then_(match_cut())
  .then_(match_copy())
}
