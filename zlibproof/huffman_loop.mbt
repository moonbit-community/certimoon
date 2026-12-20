// A canonical prefix is (depth,code). Both alphabets use the same
// search invariant and the same one-bit refill, including EOF.

///|
priv enum Alphabet {
  Literal
  Distance
}

///|
fn Alphabet::width(self : Alphabet) -> Int32 {
  if self is Literal {
    9
  } else {
    5
  }
}

///|
fn Alphabet::name(self : Alphabet) -> String {
  if self is Literal {
    "zlit"
  } else {
    "zdist"
  }
}

///|
fn Alphabet::lens(self : Alphabet) -> String {
  if self is Literal {
    "fixed_litlen_lengths"
  } else {
    "fixed_dist_lengths"
  }
}

///|
fn Alphabet::task(self : Alphabet) -> String {
  if self is Literal {
    "ztoken"
  } else {
    "zdistance"
  }
}

///|
fn Alphabet::state(self : Alphabet, rank : String) -> String {
  let lens = self.lens()
  let args = if self is Literal { task_args } else { task_args + ",n" }
  let search = "\{self.task()}(\{args},zsearch(input,p,\{lens},d,c)) == \{res}"
  let fields = if self is Literal { [] } else { ["n"] }
  let regs = if self is Literal { [] } else { [(11, "n")] }
  let bound = if self is Literal { "" } else { "n <= 258 && " }
  registers(
    ["start", "d", "c"] + fields,
    "\{bound}\{prior} && start <= p && d < \{self.width()} && c < EXP(2,d) && first(\{lens},d+1) <= 2*c && \{search} && \{rank}",
    [(7, "c"), (13, "d"), (16, "1")] + regs,
  )
}

///|
fn Alphabet::entry(self : Alphabet) -> String {
  self.state("b < 8 && \{self.width()}-d < \{self.width()+1}")
}

///|
fn Alphabet::hit(self : Alphabet) -> String {
  let base = "\{prior} && start < p && b < 8"
  match self {
    Literal =>
      registers(
        ["start", "d", "c"],
        "\{base} && d < 10 && c < 512 && first(fixed_litlen_lengths,d) <= c && c < zlit_limit(d) && ztoken(\{task_args},(zlit_symbol(d,c),p)) == \{res}",
        [(7, "c"), (13, "d"), (16, "1")],
      )
    Distance =>
      registers(
        ["start", "n", "c"],
        "\{base} && n <= 258 && c < 32 && zdistance(\{task_args},n,(c,p)) == \{res}",
        [(7, "c"), (11, "n"), (16, "1")],
      )
  }
}

///|
fn literal_start() -> Fragment raise {
  let start = seq([
    witnesses({ "start": "(p : Num)", "d": "0", "c": "0" }),
    both([thm("ztoken_scan")]),
    calc(),
    arw([thm("zsearch_start")]),
    @int.asm_arith_tac,
  ])
  cut(
    "zlit_start",
    tokens(),
    token_parts(0).0,
    Alphabet::Literal.entry(),
    [end_block()] + outer_labels(),
    [start],
  )
}

///|
fn Alphabet::labels(self : Alphabet) -> Array[String] {
  [self.state("b < 8 && \{self.width()}-d < r"), end_block()] + outer_labels()
}

///|
fn Alphabet::ready(self : Alphabet) -> String {
  self.state("1 <= b && b <= 8 && \{self.width()}-d == r")
}

///|
fn Alphabet::bits(self : Alphabet) -> Array[@kernel.Term] raise {
  @basics.dest_list(token_parts(if self is Literal { 0 } else { 2 }).1).to_array()
}

///|
fn Alphabet::refill(self : Alphabet) -> Fragment raise {
  let args = [source, "(p : Num)", self.lens(), "(d : Num)", "(c : Num)"]
  let rules = if self is Literal {
    [thm("ztoken"), thm("token_command")]
  } else {
    [thm("zdistance"), thm("distance_command")]
  }
  let eof = seq([
    comparisons(),
    have("(b : Num) == 0", @int.asm_arith_tac),
    @logic.subst_only("b"),
    have("!((p : Num)+1 <= \{bit_end})", @int.asm_arith_tac),
    get_fact("zsearch_step", args),
    resolve_by(self.task(), rules + commit_rules()),
    member_done(),
  ])
  let load = seq([
    comparisons(),
    have("(p : Num) == 8*(i : Num)", @int.asm_arith_tac),
    witnesses({ "b": "8", "i": "(i : Num)+1" }),
    arw([
      thm("zread8"),
      @words.thm("word_zx"),
      thm("zbyte"),
      @equal.gsym(@words.thm("WORD_ADD")),
    ]),
    @int.asm_arith_tac,
  ])
  let skip = seq([comparisons(), witnesses({}), arw([]), @int.asm_arith_tac])
  cut(
    self.name() + "_bit",
    self.state("b < 8 && \{self.width()}-d == r"),
    self.bits()[:3].to_owned(),
    self.ready(),
    self.labels(),
    [eof, seq([comparisons(), @int.asm_arith_tac]), load, skip],
    inner=true,
  )
}

///|
fn Alphabet::advance(self : Alphabet) -> Fragment raise {
  let p = "(p : Num)"
  let d = "(d : Num)+1"
  let c = "(c : Num)"
  let y = "2*\{c}+stream_bit(\{source},\{p})"
  let lens = self.lens()
  let limit = self.name() + "_limit"
  let args = [source, p, lens, "(d : Num)", c]
  let bits = [source, p, "(b : Num)"]
  let common = seq([
    get_fact("zconsume_bit", bits),
    get_fact("zconsume", bits + ["1"]),
    get_fact("zshl", ["1", c]),
    get_fact("zsearch_ranges", args),
    get_fact("zsearch_step", args),
    get_fact(self.name() + "_table", [d]),
    use_words(),
    both([
      arith("EXP(2,1) == 2"),
      @equal.gsym(@words.thm("WORD_ADD")),
      arith("∀ c : Num, ∀ x : Num, x+2*c == 2*c+x"),
    ]),
    if self is Literal {
      seq([get_fact("zlit_threshold", [d]), use_words()])
    } else {
      @tactics.all_tac
    },
    comparisons(),
    have("\{p}+1 <= \{bit_end}", @int.asm_arith_tac),
  ])
  let again = if self is Literal {
    seq([
      have("!((\{y}) < zlit_limit(\{d}))", @int.asm_arith_tac),
      have(
        "\{d} < 9",
        seq([
          @class.asm_cases_tac(tm("\{d} == 9")),
          @tactics.try_tac(solve(@int.asm_arith_tac)),
          have(
            "zlit_limit(\{d}) == 512",
            seq([arw([thm("zlit_limit")]), calc(), rw([])]),
          ),
          @int.asm_arith_tac,
        ]),
      ),
    ])
  } else {
    have("zdist_limit(\{d}) == 0", seq([arw([thm("zdist_limit")])]))
  }
  let changes = { "d": d, "c": y, "b": "(b : Num)-1", "p": "\{p}+1" }
  let more = seq([
    common,
    again,
    have("!((\{y}) < \{limit}(\{d}))", @int.asm_arith_tac),
    @tactics.assume_tac(at("zfirst_next", [lens, d])),
    witnesses(changes),
    resolve_by(self.task(), []),
    arw([]),
    @int.asm_arith_tac,
  ])
  let found = seq([
    common,
    if self is Distance {
      seq([
        have(
          "(\{y}) < zdist_limit(\{d}) && (\{y}) < 32",
          seq([
            have(
              "EXP(2,\{d}) == 32 && zdist_limit(\{d}) == 32",
              seq([
                have("\{d} == 5", @int.asm_arith_tac),
                arw([thm("zdist_limit")]),
                calc(),
                rw([]),
              ]),
            ),
            @logic.split_conjs(),
            @int.asm_arith_tac,
          ]),
        ),
      ])
    } else {
      have("(\{y}) < zlit_limit(\{d})", @int.asm_arith_tac)
    },
    @logic.split_conjs(),
    witnesses(changes),
    resolve_by(self.task(), []),
    asimp([thm("zdist_symbol")]),
    @int.asm_arith_tac,
  ])
  cut(
    self.name() + "_advance",
    self.ready(),
    self.bits()[3:].to_owned(),
    self.hit(),
    self.labels(),
    [more, found],
    rules=["zselect32"],
    inner=true,
  )
}

///|
fn Alphabet::decode(self : Alphabet) -> Fragment raise {
  let rank = ranked_by("\{self.width()}-(d : Num)")
  self
  .refill()
  .then_(self.advance())
  .ranked(
    self.name() + "_search",
    "r",
    self.width().to_string(),
    self.entry(),
    rank,
    rank,
  )
}
