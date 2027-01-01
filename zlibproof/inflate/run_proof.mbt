// Decode one width or repeat instruction. The input advances past the
// canonical code before any extra bits are fetched. Keep the previous
// width even when it is zero, as required for symbol 16.

///|
let partial_lengths = "(lens : \{ns})"

///|
let run_symbol = "(j : Num)"

///|
let run_width = "zrun_bits(\{run_symbol})"

///|
let run_value = "zrun_value(\{partial_lengths},\{run_symbol})"

///|
fn run_state(test_ : String) -> String {
  run_registers(
    ["j"],
    "\{needed} == s_rank && start < p && j < 19 && !(j == 16 && lens == NIL) && zrun_bits(j) <= 7 && b < zrun_bits(j)+8 && zrun(\{run_args},(j,p)) == \{res} && \{test_}",
    [(16, "zrun_bits(j)"), (22, "zrun_base(j)"), (25, "zrun_value(lens,j)")],
  )
}

///|
fn run_parts() -> (Array[@kernel.Term], @kernel.Term, Array[@kernel.Term]) raise {
  loop_parts(Book::CodeBook.search_parts().2)
}

///|
fn run_invalid() -> @tactics.Tactic raise {
  seq([
    resolve_by(
      "zrun",
      ["zrun", "read_run"].map(thm) +
      [@lists.thm("LENGTH_EQ_NIL"), @pair.thm("FST"), @pair.thm("SND")],
    ),
    arw([@pair.thm("FST"), @pair.thm("SND")]),
    calc(),
    arw([]),
    member_done(),
  ])
}

///|
fn run_decode() -> Fragment raise {
  let book = Book::CodeBook
  let j = book.symbol()
  let side = seq([ws_reduce(), arw([]), @int.asm_arith_tac])
  let read = seq([book.slot(), arw([]), @int.asm_arith_tac])
  let facts = seq([both([thm("zand_bool")]), book.slot(), comparisons()])
  let fail = seq([
    facts,
    have("\{j} == 16 && LENGTH(\{partial_lengths}) == 0", @int.asm_arith_tac),
    @logic.split_conjs(),
    have("!((p : Num) == 0)", @int.asm_arith_tac),
    have(
      "\{partial_lengths} == NIL",
      seq([rw([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))]), @int.asm_arith_tac]),
    ),
    resolve_by(
      "zrun",
      ["zrun", "read_run", "length_run"].map(thm) +
      [@lists.thm("LENGTH"), @pair.thm("FST"), @pair.thm("SND")],
    ),
    calc(),
    arw([@pair.thm("FST"), @pair.thm("SND")]),
    member_done(),
  ])
  let ok = seq([
    witnesses({ "j": j }),
    facts,
    get_fact(
      if source_leaf() { "source_run_select" } else { "zrun_select" },
      [j],
    ),
    @tactics.pop_assum(t => {
      @tactics.strip_assume_tac(specialize(t, [partial_lengths]))
    }),
    use_words(),
    arw([]),
    rw([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))]),
    @int.asm_arith_tac,
  ])
  cut(
    "zrun_decode",
    book.hit(),
    run_parts().0,
    run_state("b < 8"),
    expand_labels(),
    [side, read, fail, ok],
    rules=["zws_load", "zselect32"],
  )
}

///|
fn run_ready() -> String {
  run_state("zrun_bits(j) <= b")
}

///|
fn run_refill() -> Fragment raise {
  let eof = seq([
    get_fact("zrun_fields", [partial_lengths, run_symbol, source, "(p : Num)"]),
    have("!((p : Num)+\{run_width} <= \{bit_end})", @int.asm_arith_tac),
    run_invalid(),
  ])
  dyn_refill(
    "zrun",
    "zrun_bits(j)",
    run_width,
    run_state,
    run_state("b < 8"),
    run_ready(),
    run_parts().1,
    expand_labels(),
    eof,
  )
}

///|
fn repeat_state(bound : String) -> String {
  registers(
    ["start", "nll", "nd", "tree", "lens", "t", "n", "x"],
    "\{dy_prior} && \{sizes_ok} && start < p && b < 8 && LENGTH(tree) == 19 && ztable(ws,340,tree,7) && ALL((x : Num) => x <= 15,lens) && zlens(ws,0,lens) && x <= 15 && LENGTH(lens)+n <= nll+nd && nll+nd-(LENGTH(lens)+n) <= t && nll+nd-(LENGTH(lens)+n) < s_rank && zexpanded(\{dyn_args},nll,expand(t,nll+nd,tree,input,p,APPEND(lens,REPLICATE(n,x)))) == \{res} && \{bound}",
    [
      (19, "nll"),
      (24, "nd"),
      (10, "LENGTH(lens)"),
      (23, "2"),
      (25, "x"),
      (18, "n"),
    ],
  )
}

///|
fn repeat_parts() -> (Array[@kernel.Term], @kernel.Term, Array[@kernel.Term]) raise {
  loop_parts(run_parts().2)
}

///|
fn run_extra() -> Fragment raise {
  let p = "(p : Num)"
  let b = "(b : Num)"
  let rep = "zrun_base(\{run_symbol})+le_bits(\{source},\{p},\{run_width})"
  let sum = "LENGTH(\{partial_lengths})+(\{rep})"
  let target = "(nll : Num)+(nd : Num)"
  let facts = seq([
    get_fact(
      if source_leaf() { "source_run_select" } else { "zrun_select" },
      [run_symbol],
    ),
    @tactics.pop_assum(t => {
      @tactics.strip_assume_tac(specialize(t, [partial_lengths]))
    }),
    get_fact("zrun_fields", [partial_lengths, run_symbol, source, p]),
    get_fact("zrun_width", [partial_lengths, run_symbol], tac=arw([])),
    get_fact("zconsume", [source, p, b, run_width]),
    @tactics.assume_tac(at("le_bits_bound", [run_width, source, p])),
    use_words(),
    both([@equal.gsym(@words.thm("WORD_ADD"))]),
    comparisons(),
    have(
      "\{p}+\{run_width} <= \{bit_end} && !(\{rep} == 0)",
      @int.asm_arith_tac,
    ),
    @logic.split_conjs(),
  ])
  let fail = seq([
    facts,
    have("\{target} < \{sum}", @int.asm_arith_tac),
    run_invalid(),
  ])
  let init = seq([
    facts,
    have("!(\{target} < \{sum})", @int.asm_arith_tac),
    witnesses({
      "p": p + "+" + run_width,
      "b": b + "-" + run_width,
      "n": rep,
      "x": run_value,
    }),
    resolve_by(
      "zrun",
      ["zrun", "read_run"].map(thm) +
      [@lists.thm("LENGTH_EQ_NIL"), @pair.thm("FST"), @pair.thm("SND")],
    ),
    @int.asm_arith_tac,
  ])
  cut(
    "zrun_extra",
    run_ready(),
    repeat_parts().0,
    repeat_state("0 < n"),
    expand_labels(),
    [fail, init],
  )
}
