// Refilling is speculative. Neither the rank nor a successful exit
// requires that a byte be available. p stays fixed, including at EOF.

///|
fn Alphabet::top_up(
  self : Alphabet,
  fixed : Bool,
  code : @kernel.Term,
) -> Fragment raise {
  let name = self.name() + (if fixed { "_fixed" } else { "_root" })
  let labels = if fixed {
    self.arms()
  } else {
    [self.result(), end_block()] + outer_labels()
  }
  let state = (test_ : String) => self.input(fixed, seed=fixed, rank=test_)
  let facts = seq([
    both([thm("zand_bool")]),
    comparisons(),
    @logic.split_conjs(),
  ])
  let step = seq([
    facts,
    have("(b : Num) < 24", @int.asm_arith_tac),
    witnesses({ "b": "(b : Num)+8", "i": "(i : Num)+1" }),
    asimp([thm("zrefill"), @equal.gsym(@words.thm("WORD_ADD"))]),
    @int.asm_arith_tac,
  ])
  let stop = seq([witnesses({}), arw([])])
  let rank = ranked_by("24-(b : Num)")
  cut(
    name + "_top_up_step",
    state("24-b == r"),
    @basics.dest_list(code).to_array(),
    state("true"),
    [state("24-b < r")] + labels,
    [seq([facts, @int.asm_arith_tac]), step, stop],
    inner=true,
  ).ranked(name + "_top_up", "r", "24", state("true"), rank, rank)
}

///|
fn Book::root_parts(
  self : Book,
) -> (Array[@kernel.Term], @kernel.Term, Array[@kernel.Term]) raise {
  loop_parts(
    search_block(self is LitBook)[if source_leaf() { 1 } else { 4 }:].to_owned(),
  )
}

///|
fn Alphabet::lookup_root(self : Alphabet, book : Book) -> Fragment raise {
  let (_, a, w, _) = book.root_info()
  let (_, code, tail) = book.root_parts()
  let b = "(b : Num)"
  let p = "(p : Num)"
  let xs = book.widths()
  let facts = seq([
    get_fact(
      "zbits_\{w}",
      [source, p, b],
      tac=seq([comparisons(), @int.asm_arith_tac]),
    ),
    use_words(),
    @tactics.mp_tac(at("le_bits_bound", ["\{w}", source, p])),
    calc(),
    @tactics.disch_tac,
    ws_reduce(),
  ])
  let side = seq([facts, arw([]), @int.asm_arith_tac])
  let changes = {
    "p": "\{p}+(d : Num)",
    "b": "\{b}-(d : Num)",
    "j": "(s : Num)",
    "c": "(s : Num)",
    "mode": "2",
  }
  if self is Literal {
    changes["start"] = p
  }
  let hit = seq([
    facts,
    book.unpack(),
    get_fact(
      "zroot_simulation",
      [ws, "\{a}", xs, "\{w}", source, p, b],
      tac=seq([
        calc(),
        arw([@arith.thm("ADD_CLAUSES")]),
        comparisons(),
        @int.asm_arith_tac,
      ]),
    ),
    get_fact(
      "zconsume",
      [source, p, b, "(d : Num)"],
      tac=seq([comparisons(), @int.asm_arith_tac]),
    ),
    both([thm("zsearch_start"), @arith.thm("ADD_CLAUSES")]),
    use_words(),
    @logic.use_eqs(t => @logic.eq_of(t, "zsearch")),
    comparisons(),
    witnesses(changes),
    arw([]),
    calc(),
    rw([]),
    @int.asm_arith_tac,
  ])
  let skip = seq([witnesses({}), arw([])])
  self
  .top_up(false, code)
  .then_(
    cut(
      self.name() + "_root_lookup",
      self.input(false),
      tail[:4].to_owned(),
      self.input(false),
      book.lookup_labels(),
      [side, hit, skip, skip],
      rules=["zws_load"],
    ),
  )
}
