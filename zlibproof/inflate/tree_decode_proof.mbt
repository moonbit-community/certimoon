// One bit per iteration. A failed last comparison returns to the guard at
// depth D, so the ranking function includes that final rejecting iteration.

///|
fn Book::search_op(self : Book) -> String {
  if self is CodeBook {
    "zsearch7"
  } else {
    "zsearch"
  }
}

///|
fn Book::search_parts(
  self : Book,
) -> (Array[@kernel.Term], @kernel.Term, Array[@kernel.Term]) raise {
  if self is CodeBook {
    return split_loop(dyn_parts(10).1)
  }
  loop_parts(self.root_parts().2[4:].to_owned())
}

///|
fn Book::task(self : Book) -> String {
  match self {
    CodeBook => "zrun"
    LitBook => "ztoken"
    DistBook => "zdistance"
  }
}

///|
fn Book::lookup_regs(
  self : Book,
  token : String,
  test_ : String,
  regs : Array[(Int32, String)],
) -> String {
  let fields = ["d", "c"]
  match self {
    CodeBook =>
      run_registers(
        fields,
        "\{needed} == s_rank && zrun(\{run_args},\{token}) == \{res} && \{test_}",
        [(25, "zprev(lens)")] + regs,
      )
    LitBook =>
      registers(
        fields + ["ll", "dl", "start"],
        "zbooks(ws,2,ll,dl) && \{prior} && start <= p && ztoken(\{task_args},\{token}) == \{res} && \{test_}",
        [(23, "2")] + regs,
      )
    DistBook =>
      registers(
        fields + ["ll", "dl", "start", "n"],
        "zbooks(ws,2,ll,dl) && \{prior} && start < p && 0 < n && n <= 258 && zdistance(\{task_args},n,\{token}) == \{res} && \{test_}",
        [(23, "2"), (15, "n")] + regs,
      )
  }
}

///|
fn Book::looking(self : Book, test_ : String) -> String {
  let (_, _, _, _, depth, xs) = self.info()
  self.lookup_regs(
    "\{self.search_op()}(input,p,\{xs},d,c)",
    "d <= \{depth} && c < EXP(2,d) && first(\{xs},d+1) <= 2*c && \{test_}",
    [(9, "c"), (11, "d")],
  )
}

///|
fn Book::hit(self : Book) -> String {
  let (_, _, _, _, depth, xs) = self.info()
  let first = "first(\{xs},d)"
  self.lookup_regs(
    "(symbol_at(\{xs},d,c-\{first},0),p)",
    "start < p && \{self.bit_limit()} && 0 < d && d <= \{depth} && \{first} <= c && c < \{first}+count(\{xs},d)",
    [(9, "c"), (11, "d"), (13, first)],
  )
}

///|
fn Book::lookup_labels(self : Book) -> Array[String] {
  match self {
    CodeBook => expand_labels()
    LitBook => [decoded("true"), end_block()] + outer_labels()
    DistBook => [distance_decoded(), end_block()] + outer_labels()
  }
}

///|
fn Book::bit_limit(self : Book) -> String {
  if self is CodeBook {
    "b < 8"
  } else {
    "true"
  }
}

///|
fn Book::bit_labels(self : Book) -> Array[String] {
  [self.looking("\{self.bit_limit()} && \{self.info().4}-d < r")] +
  self.lookup_labels()
}

///|
fn Book::bit_ready(self : Book) -> String {
  let m = self.info().4
  self.looking(
    "1 <= b && \{if self is CodeBook { "b <= 8" } else { "true" }} && d < \{m} && \{m}-d == r",
  )
}

///|
fn Book::lookup_init(self : Book) -> Fragment raise {
  let (name, _, _, _, _, _) = self.info()
  let pre = match self {
    CodeBook => expanding("\{needed} == s_rank")
    LitBook => Alphabet::Literal.input(false)
    DistBook => Alphabet::Distance.input(false)
  }
  let changes = { "d": "0", "c": "0" }
  if self is LitBook {
    changes["start"] = "(p : Num)"
  }
  let init = seq([
    witnesses(changes),
    calc(),
    arw([thm("zsearch_start")]),
    if self is CodeBook {
      seq([resolve_by("zexpanded", []), asimp([thm("zrun_next")])])
    } else {
      @tactics.all_tac
    },
    @int.asm_arith_tac,
  ])
  cut(
    name + "_lookup_init",
    pre,
    self.search_parts().0,
    self.looking(self.bit_limit()),
    self.lookup_labels(),
    [init],
  )
}

///|
fn Book::bit_refill(self : Book) -> Fragment raise {
  let (name, _, _, _, depth, _) = self.info()
  let args = [source, "(p : Num)", self.widths(), "(d : Num)", "(c : Num)"]
  let fail = seq([
    resolve_by(
      self.task(),
      match self {
        CodeBook => [thm("zrun_invalid")]
        LitBook => token_rules()
        DistBook => [thm("zdistance"), thm("distance_command")] + commit_rules()
      },
    ),
    member_done(),
  ])
  let stop = seq([
    comparisons(),
    get_fact(self.search_op() + "_stop", args),
    fail,
  ])
  let eof = seq([
    comparisons(),
    have("(b : Num) == 0", @int.asm_arith_tac),
    @logic.subst_only("b"),
    have("!((p : Num)+1 <= \{bit_end})", @int.asm_arith_tac),
    get_fact(self.search_op() + "_step", args),
    fail,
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
    name + "_lookup_bit",
    self.looking("\{self.bit_limit()} && \{depth}-d == r"),
    @basics.dest_list(self.search_parts().1).to_array()[:9].to_owned(),
    self.bit_ready(),
    self.bit_labels(),
    [stop, eof, seq([comparisons(), @int.asm_arith_tac]), load, skip],
    inner=true,
  )
}

///|
fn Book::unpack(self : Book) -> @tactics.Tactic raise {
  if self is CodeBook {
    return @tactics.all_tac
  }
  let open_ = @simp.rewrite_rule(
    ths([thm("zbooks"), arith("!(2 == 1)"), arith("!(2 == 0)")]),
  )
  @tactics.first_assum(t => {
    guard @logic.head_name(@kernel.concl(t)) == "zbooks" else {
      return @tactics.no_tac
    }
    @tactics.strip_assume_tac(open_(t))
  })
}

///|
fn Book::row(self : Book, d : String) -> @tactics.Tactic raise {
  let (_, _, a, _, depth, _) = self.info()
  seq([
    self.unpack(),
    get_fact(
      "zlookup_row",
      [ws, "\{a}", self.widths(), "\{depth}", d],
      tac=seq([arw([]), @int.asm_arith_tac]),
    ),
    @tactics.rule_assum_tac(t => @equal.conv_rule(@calc_num.num_reduce_conv, t)),
    ws_el(),
  ])
}

///|
fn Book::lookup_bit(self : Book) -> Fragment raise {
  let (name, _, _, _, _, _) = self.info()
  let p = "(p : Num)"
  let d = "(d : Num)+1"
  let b = "(b : Num)"
  let c = "(c : Num)"
  let code = "2*\{c}+stream_bit(\{source},\{p})"
  let lens = self.widths()
  let args = [source, p, lens, "(d : Num)", c]
  let limit = "first(\{lens},\{d})+count(\{lens},\{d})"
  let side = seq([ws_reduce(), arw([]), @int.asm_arith_tac])
  let facts = seq([
    get_fact("zconsume_bit", [source, p, b]),
    get_fact("zconsume", [source, p, b, "1"]),
    get_fact("zshl", ["1", c]),
    get_fact("zlookup_range", args),
    get_fact(self.search_op() + "_step", args),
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
    ws_reduce(),
    self.row(d),
    get_fact("zcode_bound", [lens, d]),
    comparisons(),
    have("\{p}+1 <= \{bit_end}", @int.asm_arith_tac),
  ])
  let changes = { "d": d, "c": code, "b": b + "-1", "p": p + "+1" }
  let next = seq([
    facts,
    have("!(\{code} < \{limit})", @int.asm_arith_tac),
    @tactics.assume_tac(at("zfirst_next", [lens, d])),
    witnesses(changes),
    resolve_by(self.task(), []),
    arw([]),
    @int.asm_arith_tac,
  ])
  let hit = seq([
    facts,
    have("\{code} < \{limit}", @int.asm_arith_tac),
    witnesses(changes),
    resolve_by(self.task(), []),
    arw([]),
    @int.asm_arith_tac,
  ])
  cut(
    name + "_lookup_advance",
    self.bit_ready(),
    @basics.dest_list(self.search_parts().1).to_array()[9:].to_owned(),
    self.hit(),
    self.bit_labels(),
    [side, side, next, hit],
    inner=true,
    rules=["zws_load"],
  )
}

///|
fn Book::search(self : Book) -> Fragment raise {
  let (name, _, _, _, depth, _) = self.info()
  let rank = ranked_by("\{depth}-(d : Num)")
  let loop_ = self
    .bit_refill()
    .then_(self.lookup_bit())
    .ranked(
      name + "_lookup",
      "r",
      "\{depth}",
      self.looking(self.bit_limit()),
      rank,
      rank,
    )
  self.lookup_init().then_(loop_)
}

///|
fn Book::symbol(self : Book) -> String {
  let xs = self.widths()
  "symbol_at(\{xs},(d : Num),(c : Num)-first(\{xs},d),0)"
}

///|
fn Book::slot(self : Book) -> @tactics.Tactic raise {
  let (_, _, a, _, depth, _) = self.info()
  let lens = self.widths()
  let d = "(d : Num)"
  let c = "(c : Num)"
  let first = "first(\{lens},\{d})"
  seq([
    ws_reduce(),
    self.row(d),
    get_fact("zcode_bound", [lens, d]),
    @tactics.assume_tac(at("zslot_limit", [lens, d])),
    get_fact("zword_sub", [c, first]),
    use_words(),
    both([@equal.gsym(@words.thm("WORD_ADD"))]),
    val_words_tac(),
    get_fact(
      "zlookup_slot",
      [ws, "\{a}", lens, "\{depth}", d, c + "-" + first],
      tac=seq([arw([]), @int.asm_arith_tac]),
    ),
    @tactics.rule_assum_tac(t => @equal.conv_rule(@calc_num.num_reduce_conv, t)),
    ws_el(),
  ])
}

///|
fn Book::read_symbol(self : Book) -> Fragment raise {
  let side = seq([ws_reduce(), arw([]), @int.asm_arith_tac])
  let read = seq([self.slot(), arw([]), @int.asm_arith_tac])
  let post = if self is LitBook { decoded("true") } else { distance_decoded() }
  let hit = seq([
    witnesses({ "mode": "2", "j": self.symbol(), "c": self.symbol() }),
    self.slot(),
    arw([]),
    calc(),
    rw([]),
    @int.asm_arith_tac,
  ])
  cut(
    self.info().0 + "_symbol",
    self.hit(),
    self.search_parts().2,
    post,
    self.lookup_labels(),
    [side, read, hit],
    rules=["zws_load"],
  )
}

///|
fn Alphabet::both_decoders(self : Alphabet) -> Fragment raise {
  let book = if self is Literal { Book::LitBook } else { Book::DistBook }
  let fixed = if source_leaf() {
    self.select().then_(self.fixed_body()).block()
  } else {
    self.select().then_(self.fixed())
  }
  fixed
  .then_(self.lookup_root(book))
  .then_(book.search())
  .then_(book.read_symbol())
  .block()
}
