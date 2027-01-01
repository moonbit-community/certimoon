///|
let fixed_args = "seed,win,input,LENGTH(buf),fuel,start,hist,last,fixed_litlen_lengths,fixed_dist_lengths"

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
  let args = if self is Literal { fixed_args } else { fixed_args + ",n" }
  let search = "\{self.task()}(\{args},zsearch(input,p,\{lens},d,c)) == \{res}"
  let fields = if self is Literal { [] } else { ["n"] }
  let regs = if self is Literal { [] } else { [(15, "n")] }
  let bound = if self is Literal { "" } else { "0 < n && n <= 258 && " }
  registers(
    ["start", "d", "c"] + fields,
    "\{bound}\{prior} && start <= p && d < \{self.width()} && c < EXP(2,d) && first(\{lens},d+1) <= 2*c && \{search} && \{rank}",
    [(9, "c"), (11, "d"), (23, "1")] + regs,
  )
}

///|
fn Alphabet::entry(self : Alphabet) -> String {
  self.state("\{self.width()}-d < \{self.width()+1}")
}

///|
fn Alphabet::hit(self : Alphabet) -> String {
  let base = "\{prior} && start < p"
  match self {
    Literal =>
      registers(
        ["start", "d", "c"],
        "\{base} && d < 10 && c < 512 && first(fixed_litlen_lengths,d) <= c && c < zlit_limit(d) && ztoken(\{fixed_args},(zlit_symbol(d,c),p)) == \{res}",
        [(9, "c"), (11, "d"), (23, "1")],
      )
    Distance =>
      registers(
        ["start", "n", "c"],
        "\{base} && 0 < n && n <= 258 && c < 32 && zdistance(\{fixed_args},n,(c,p)) == \{res}",
        [(9, "c"), (15, "n"), (23, "1")],
      )
  }
}

///|
fn Alphabet::result(self : Alphabet) -> String {
  if self is Literal {
    decoded("true")
  } else {
    distance_decoded()
  }
}

///|
fn Alphabet::input(
  self : Alphabet,
  fixed : Bool,
  seed~ : Bool = false,
  rank~ : String = "true",
) -> String {
  let init = if seed { [(9, "0"), (11, "0")] } else { [] }
  let mode = if fixed { "1" } else { "2" }
  let args = if fixed { fixed_args } else { task_args }
  let book = (if rank == "true" { "" } else { rank + " && " }) +
    (if fixed { "" } else { "zbooks(ws,2,ll,dl) && " })
  let vars = if fixed { [] } else { ["ll", "dl"] }
  let ll = if fixed { "fixed_litlen_lengths" } else { "ll" }
  let dl = if fixed { "fixed_dist_lengths" } else { "dl" }
  let tok = "ztoken(seed,win,input,LENGTH(buf),fuel,p,hist,last,\{ll},\{dl},zsearch(input,p,\{ll},0,0))"
  if self is Literal {
    registers(
      vars,
      "\{book}\{remaining} <= outer && \{remaining} <= fuel && \{tok} == \{res}",
      [(23, mode)] + init,
    )
  } else {
    registers(
      vars + ["start", "n"],
      "\{book}\{prior} && start < p && 0 < n && n <= 258 && zdistance(\{args},n,zsearch(input,p,\{dl},0,0)) == \{res}",
      [(23, mode), (15, "n")] + init,
    )
  }
}

///|
fn Alphabet::arms(self : Alphabet) -> Array[String] {
  [self.input(false), self.result(), end_block()] + outer_labels()
}

///|
fn Alphabet::select(self : Alphabet) -> Fragment raise {
  let mode = (k : Int32) => {
    seq([
      have("(mode : Num) == \{k}", @int.asm_arith_tac),
      @logic.subst_only("mode"),
      if k == 1 {
        seq([
          both([thm("zbooks"), arith("!(1 == 0)")]),
          @logic.split_conjs(),
          @logic.subst_only("ll"),
          @logic.subst_only("dl"),
        ])
      } else {
        @tactics.all_tac
      },
      calc(),
      rw([thm("wasm_bool_zero")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
      witnesses({}),
      arw([]),
      @int.asm_arith_tac,
    ])
  }
  if source_leaf() {
    let inner = @basics.dest_list(
      @kernel.rand(search_block(self is Literal)[0]),
    ).to_array()
    let step = (k : Int32) => {
      seq([
        both([thm("ztoken_scan"), thm("wasm_bool_zero")]),
        comparisons(),
        mode(k),
      ])
    }
    return cut(
      self.name() + "_select",
      if self is Literal {
        tokens()
      } else {
        distance_start()
      },
      inner[:4].to_owned(),
      self.input(true),
      self.arms(),
      [step(2), step(1)],
    )
  }
  let choose = seq([
    both([thm("ztoken_scan")]),
    @class.asm_cases_tac(tm("(mode : Num) == 1")),
    @tactics.first(@list.List([solve(mode(1)), mode(2)])),
  ])
  cut(
    self.name() + "_select",
    if self is Literal {
      tokens()
    } else {
      distance_start()
    },
    search_block(self is Literal)[:3].to_owned(),
    guarded_pre(self.input(true), self.input(false)),
    [self.result(), end_block()] + outer_labels(),
    [choose],
  )
}

///|
fn Alphabet::fixed_body(self : Alphabet) -> Fragment raise {
  let (init, refill, _) = if source_leaf() {
    let inner = @basics.dest_list(
      @kernel.rand(search_block(self is Literal)[0]),
    ).to_array()
    loop_parts(inner[4:].to_owned())
  } else {
    split_loop(if_ops(search_block(self is Literal)[3]))
  }
  let (ops, _, tail) = token_parts(if self is Literal { 0 } else { 2 })
  let seed = self.input(true, seed=true)
  let finish = if self is Literal {
    symbol_cut()
  } else {
    cut("zdist_fixed_done", self.hit(), tail, self.input(false), self.arms(), [
      seq([
        witnesses({
          "ll": "fixed_litlen_lengths",
          "dl": "fixed_dist_lengths",
          "mode": "1",
        }),
        arw([thm("zbooks")]),
        calc(),
        rw([]),
      ]),
    ])
  }
  cut(self.name() + "_fixed_start", self.input(true), init, seed, self.arms(), [
    seq([witnesses({}), arw([])]),
  ])
  .then_(self.top_up(true, refill))
  .then_(self.fixed_prefix(ops))
  .then_(self.decode())
  .then_(finish)
}

///|
fn Alphabet::fixed(self : Alphabet) -> Fragment raise {
  self.fixed_body().guarded()
}

///|
fn Alphabet::labels(self : Alphabet) -> Array[String] {
  [self.state("\{self.width()}-d < r")] + self.arms()
}

///|
fn Alphabet::ready(self : Alphabet) -> String {
  self.state("1 <= b && \{self.width()}-d == r")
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
    self.state("\{self.width()}-d == r"),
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
    both(
      (if source_leaf() {
        [@equal.gsym(@words.thm("WORD_MUL")), arith("∀ c : Num, c*2 == 2*c")]
      } else {
        []
      }) +
      [
        arith("EXP(2,1) == 2"),
        @equal.gsym(@words.thm("WORD_ADD")),
        arith("∀ c : Num, ∀ x : Num, x+2*c == 2*c+x"),
      ],
    ),
    if self is Literal {
      let thr = if source_leaf() {
        "source_lit_threshold"
      } else {
        "zlit_threshold"
      }
      seq([get_fact(thr, [d]), use_words()])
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
