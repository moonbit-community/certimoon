// A run is committed to the specification in one step. Its materialization
// in scratch memory leaves the concatenation of written and pending widths
// unchanged, even across the literal/distance alphabet boundary.

///|
let expansion_size = "(nll : Num)+(nd : Num)"

///|
fn repeat_end() -> String {
  repeat_state("n == 0 && zprev(lens) == x")
}

///|
fn repeat_loop() -> Fragment raise {
  let l = @lists.thm
  let x = "(x : Num)"
  let len = "LENGTH(\{partial_lengths})"
  let side = seq([ws_reduce(), arw([]), @int.asm_arith_tac])
  let step = seq([
    ws_reduce(),
    have(
      "∃ j : Num, (r : Num) == SUC(j)",
      seq([exs(["(r : Num)-1"]), @int.asm_arith_tac]),
    ),
    @tactics.pop_assum(t => @tactics.strip_assume_tac(t)),
    @logic.subst_only("r"),
    both([thm("zdec"), arith("∀ k : Num, 0+k == k")]),
    comparisons(),
    @tactics.try_tac(
      seq([
        have("(j : Num) == 0", @int.asm_arith_tac),
        @tactics.pop_assum(t => seq([both([t]), @tactics.assume_tac(t)])),
      ]),
    ),
    get_fact(
      "zlen_snoc",
      [ws, partial_lengths, x],
      tac=seq([arw([]), @int.asm_arith_tac]),
    ),
    witnesses({
      "ws": "list_update(\{ws},\{len},word(\{x}))",
      "lens": "APPEND(\{partial_lengths},[\{x}])",
      "n": "(j : Num)",
    }),
    both([
      thm("zprev_snoc"),
      l("ALL_APPEND"),
      l("ALL"),
      l("LENGTH_APPEND"),
      l("LENGTH"),
      l("REPLICATE"),
      @equal.gsym(l("APPEND_ASSOC")),
      l("APPEND"),
      @arith.thm("ADD1"),
    ]),
    build_finish(),
  ])
  let body = cut(
    "zrepeat_step",
    repeat_state("0 < n && n == r"),
    @basics.dest_list(repeat_parts().1).to_array(),
    repeat_end(),
    [repeat_state("0 < n && n < r")] + expand_labels(),
    [side, step, step],
    inner=true,
    rules=["zws_store"],
  )
  let rank = ranked_by("(n : Num)")
  body.ranked("zrepeat", "r", "318", repeat_state("0 < n"), rank, rank)
}

///|
fn expanded() -> String {
  registers(
    ["start", "nll", "nd", "lens"],
    "\{dy_prior} && \{sizes_ok} && start < p && b < 8 && ALL((x : Num) => x <= 15,lens) && zlens(ws,0,lens) && LENGTH(lens) == nll+nd && zexpanded(\{dyn_args},nll,(p,lens)) == \{res}",
    [(19, "nll"), (23, "nd"), (22, "2")],
  )
}

///|
fn run_commit() -> Fragment raise {
  let l = @lists.thm
  let facts = seq([
    both([
      l("REPLICATE"),
      l("APPEND_NIL"),
      @arith.thm("ADD_CLAUSES"),
      @equal.gsym(@words.thm("WORD_ADD")),
    ]),
    comparisons(),
  ])
  let next = seq([
    facts,
    have("SUC((t : Num)-1) == t", @int.asm_arith_tac),
    witnesses({ "t": "(t : Num)-1" }),
    arw([]),
    @int.asm_arith_tac,
  ])
  let done = seq([
    facts,
    get_fact("zexpand_end", [
      "(t : Num)",
      expansion_size,
      "(tree : \{ns})",
      source,
      "(p : Num)",
      partial_lengths,
    ]),
    witnesses({}),
    resolve_by("zexpanded", []),
    @int.asm_arith_tac,
  ])
  cut(
    "zrun_commit",
    repeat_end(),
    repeat_parts().2,
    expanded(),
    expand_labels(),
    [next, done],
  )
}

///|
fn expand_loop() -> Fragment raise {
  let rank = ranked_by("\{expansion_size}-LENGTH(\{partial_lengths})")
  Book::CodeBook
  .search()
  .then_(run_decode())
  .then_(run_refill())
  .then_(run_extra())
  .then_(repeat_loop())
  .then_(run_commit())
  .ranked("zexpand", "s_rank", "318", expanding("true"), rank, rank)
}

///|
fn expand_init() -> Fragment raise {
  let init = seq([
    have(
      "!(286 < (nll : Num)) && !(32 < (nd : Num)) && SUC(\{expansion_size}-1) == nll+nd",
      @int.asm_arith_tac,
    ),
    @logic.split_conjs(),
    witnesses({ "lens": "(NIL : \{ns})", "t": expansion_size + "-1" }),
    resolve_by(
      "zcheck_cl",
      ["zcheck_cl", "expand_trees", "zexpanded", "zprev", "zlens"].map(thm) +
      [@lists.thm("LENGTH"), @lists.thm("ALL"), arith("∀ i : Num, !(i < 0)")],
    ),
    @int.asm_arith_tac,
  ])
  cut(
    "zexpand_init",
    Book::CodeBook.ready(),
    dyn_parts(10).0,
    expanding("true"),
    dyn_labels(),
    [init],
  )
}
