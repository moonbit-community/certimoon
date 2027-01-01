// No code can end at these depths. With enough bits in the reservoir
// the unrolled prefix consumes six literal bits or four distance bits.
// The same one-bit loop handles both the suffix and a short reservoir.

///|
fn Alphabet::skip_width(self : Alphabet) -> Int32 {
  if self is Literal {
    6
  } else {
    4
  }
}

///|
fn fixed_prefix_rules() -> Unit raise {
  let vars = "∀ input : \{bs}, ∀ p : Num, ∀ b : Num, ∀ xs : \{ns}, ∀ d : Num, ∀ c : Num, "
  let next = "stream_bit(input,p)+2*c"
  let _ = lemma(
    "zskip_bit",
    vars +
    "d < 9 && c < EXP(2,d) && first(xs,d+1)+count(xs,d+1) == 0 && 1 <= b && b <= 31 && p+b <= 8*LENGTH(input) → \{next} < EXP(2,d+1) && first(xs,d+1+1) == 0 && zsearch(input,p,xs,d,c) == zsearch(input,p+1,xs,d+1,\{next}) && word_add(word_and((word(le_bits(input,p,b)) : Word[32]),word(1)),word_jshl(word(c),word(1))) == word(\{next}) && word_jushr((word(le_bits(input,p,b)) : Word[32]),word(1)) == word(le_bits(input,p+1,b-1))",
    seq([
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      skip_bit_facts(),
      arw([
        thm("zfirst_next"),
        @equal.gsym(@words.thm("WORD_ADD")),
        arith("EXP(2,1) == 2"),
        arith("∀ x : Num, ∀ c : Num, 2*c+x == x+2*c"),
        arith("∀ x : Num, !(x<0)"),
      ]),
      @int.asm_arith_tac,
    ]),
  )
  for alpha in [Alphabet::Literal, Alphabet::Distance] {
    let lens = alpha.lens()
    let width = alpha.skip_width()
    let name = alpha.name()
    let _ = lemma(
      name + "_zero_rows",
      "∀ d : Num, d < \{width} → first(\{lens},d+1)+count(\{lens},d+1) == 0",
      seq([
        strip(),
        get_fact(name + "_table", ["(d : Num)+1"]),
        arw([thm(name + "_limit")]),
        @tactics.repeat_tac(@class.cond_cases_tac),
        @int.asm_arith_tac,
      ]),
    )
  }
}

///|
fn skip_bit_facts() -> @tactics.Tactic raise {
  let p = "(p : Num)"
  let b = "(b : Num)"
  let c = "(c : Num)"
  let args = [source, p, "(xs : \{ns})", "(d : Num)", c]
  seq([
    get_fact("zsearch_ranges", args),
    get_fact("zsearch_step", args),
    get_fact("zconsume_bit", [source, p, b]),
    get_fact("zconsume", [source, p, b, "1"]),
    get_fact("zshl", ["1", c]),
    have("\{p}+1 <= \{bit_end}", @int.asm_arith_tac),
    both([arith("∀ c : Num, ∀ x : Num, 2*c+x == x+2*c")]),
  ])
}

///|
fn Alphabet::fixed_prefix(
  self : Alphabet,
  ops : Array[@kernel.Term],
) -> Fragment raise {
  let width = self.skip_width()
  let p = "(p : Num)"
  let b = "(b : Num)"
  let lens = self.lens()
  let mut cur = p
  let mut left = b
  let mut code = "0"
  let steps = [comparisons()]
  let skip_rule = if source_leaf() { "source_skip_bit" } else { "zskip_bit" }
  for i in 0..<width {
    steps.push(get_fact(self.name() + "_zero_rows", ["\{i}"]))
    steps.push(
      get_fact(
        skip_rule,
        [source, cur, left, lens, "\{i}", code],
        tac=seq([arw([]), calc(), @int.asm_arith_tac]),
      ),
    )
    steps.push(
      @tactics.rule_assum_tac(t => {
        @equal.conv_rule(@calc_num.num_reduce_conv, t)
      }),
    )
    code = "stream_bit(\{source},\{cur})+2*(\{code})"
    cur += "+1"
    left += "-1"
  }
  let start = (n : String, c : String, pos : String, bits : String) => {
    let changes = { "d": n, "c": c, "p": pos, "b": bits }
    if self is Literal {
      changes["start"] = p
    }
    seq([
      witnesses(changes),
      calc(),
      arw([thm("zsearch_start")]),
      @int.asm_arith_tac,
    ])
  }
  let fast = seq(
    steps +
    (if source_leaf() { [both([@words.thm("WORD_ADD_0")])] } else { [] }) +
    [
      // The optimizer folds the initial shift of zero out of the unrolled prefix.
      have(
        "word_and((word(le_bits(\{source},\{p},\{b})) : Word[32]),word(1)) == word(stream_bit(input,p)+0)",
        seq([rw([@arith.thm("ADD_CLAUSES")]), @tactics.match_mp_tac(thm("zconsume_bit")), @int.asm_arith_tac]),
      ),
      get_fact("zword_sub", [b, "\{width}"]),
      have("\{left} == \{b}-\{width}", @int.asm_arith_tac),
      @tactics.pop_assum(t => both([t])),
      @logic.use_eqs(t => @logic.eq_of(t, "zsearch")),
      start("\{width}", code, cur, "\{b}-\{width}"),
    ],
  )
  cut(
    self.name() + "_fixed_prefix",
    self.input(true, seed=true),
    ops,
    self.entry(),
    self.arms(),
    [fast, start("0", "0", p, b)],
  )
}
