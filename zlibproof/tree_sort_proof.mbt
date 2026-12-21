///|
fn Book::scatter_state(self : Book, cmp : String) -> String {
  let xs = self.info().5
  self.prefix(true, "k < LENGTH(\{xs}) && LENGTH(\{xs})-k \{cmp} r")
}

///|
fn Book::scattered(self : Book) -> String {
  let (_, _, a, _, d, xs) = self.info()
  self.state(
    ["k"],
    "\{self.built()} && zsorted(ws,\{a},\{xs},\{d},k+1) && k < LENGTH(\{xs}) && LENGTH(\{xs})-k == r",
    [(10, "k")],
  )
}

///|
fn Book::scatter_code(
  self : Book,
) -> (Array[@kernel.Term], Array[@kernel.Term]) raise {
  let ops = @basics.dest_list(dyn_parts(self.info().1 + 4).1).to_array()
  for i, op in ops {
    if @logic.head_name(op) == "If" {
      return (ops[:i + 1].to_owned(), ops[i + 1:].to_owned())
    }
  }
  raise Failure("missing nonzero-width branch")
}

///|
fn Book::scatter(self : Book) -> Fragment raise {
  let (name, _, a, _, d, _) = self.info()
  let lens = self.widths()
  let k = "(k : Num)"
  let x = "EL(\{k},\{lens})"
  let f = "zfreq(widths_take(\{k},\{lens}),\{x})"
  let slot = "\{a+48}+(zoff(\{lens},\{x})+\{f})"
  let written = "list_update(list_update(\{ws},\{slot},word(\{k})),840+\{x},word(\{f}+1))"
  let side = seq([self.read_width(), arw([]), @int.asm_arith_tac])
  let begin = seq([
    self.read_width(),
    comparisons(),
    have("0 < \{x}", @int.asm_arith_tac),
    get_fact(
      "zstarts_read",
      [ws, "\{a}", lens, "\{d}", k],
      tac=seq([calc(), arw([])]),
    ),
    specialize_index(x),
    @tactics.rule_assum_tac(t => @equal.conv_rule(@calc_num.num_reduce_conv, t)),
    ws_el(),
    get_fact("zscatter_rank", [k, lens]),
    get_fact("zfreq_pos", [lens, x]),
    @logic.use_eqs(t => @logic.eq_of(t, "zfreq")),
    @tactics.assume_tac(at("zslot_limit", [lens, x])),
    both([
      arith(
        "∀ xs : \{ns}, ∀ k : Num, zfreq(widths_take(k,xs),EL(k,xs))+zoff(xs,EL(k,xs)) == zoff(xs,EL(k,xs))+zfreq(widths_take(k,xs),EL(k,xs))",
      ),
    ]),
    val_words_tac(),
  ])
  let put = seq([begin, arw([]), @int.asm_arith_tac])
  let args = [ws, "\{a}", lens, "\{d}", k]
  let write = seq([
    begin,
    get_fact("zsorted_step", args, tac=seq([arw([]), @int.asm_arith_tac])),
    @tactics.rule_assum_tac(t => @equal.conv_rule(@calc_num.num_reduce_conv, t)),
    witnesses({ "ws": written }),
    build_finish(),
  ])
  let skip = seq([
    self.read_width(),
    comparisons(),
    get_fact("zsorted_zero", args, tac=seq([arw([]), @int.asm_arith_tac])),
    witnesses({}),
    arw([]),
  ])
  cut(
    name + "_scatter_slot",
    self.scatter_state("=="),
    self.scatter_code().0,
    self.scattered(),
    [self.scatter_state("<")] + dyn_labels(),
    [side, side, side, put, put, write, skip],
    inner=true,
    rules=["zws_load", "zws_store"],
  )
}

///|
fn Book::ready(self : Book) -> String {
  let (_, _, a, _, d, xs) = self.info()
  if self is DistBook {
    return Book::LitBook.root_start()
  }
  self.state([], self.valid() + " && ztable(ws,\{a},\{xs},\{d})", [])
}

///|
fn Book::advance(self : Book) -> Fragment raise {
  let (name, _, a, _, d, _) = self.info()
  let k = "(k : Num)"
  let lens = self.widths()
  let next = seq([
    ws_reduce(),
    comparisons(),
    witnesses({ "k": k + "+1" }),
    arw([]),
    @int.asm_arith_tac,
  ])
  let done = seq([
    ws_reduce(),
    comparisons(),
    have("\{k}+1 == LENGTH(\{lens})", @int.asm_arith_tac),
    @tactics.pop_assum(t => both([t])),
    get_fact(
      "ztable_finish",
      [ws, "\{a}", lens, "\{d}"],
      tac=seq([calc(), arw([]), @int.asm_arith_tac]),
    ),
    if self is DistBook {
      seq([
        have(
          "SUC((fuel : Num)-1) == fuel && !((p : Num) == 0) && \{start_pos}-3 < p && p <= \{bit_end}",
          @int.asm_arith_tac,
        ),
        @logic.split_conjs(),
        witnesses({ "mode": "2", "fuel": "(fuel : Num)-1" }),
        resolve_by(
          "ztrees",
          ["ztrees", "dynamic_command", "zbooks"].map(thm) + commit_rules(),
        ),
        calc(),
        arw([]),
        @int.asm_arith_tac,
      ])
    } else {
      seq([witnesses({}), arw([])])
    },
  ])
  cut(
    name + "_advance_slot",
    self.scattered(),
    self.scatter_code().1,
    self.ready(),
    [self.scatter_state("<")] + dyn_labels(),
    [next, done],
    inner=true,
  )
}

///|
fn Book::sort(self : Book) -> Fragment raise {
  let rank = ranked_by("LENGTH(\{self.widths()})-(k : Num)")
  self
  .scatter()
  .then_(self.advance())
  .ranked(
    self.info().0 + "_scatter",
    "r",
    "318",
    self.first_prefix(true),
    rank,
    rank,
  )
}

///|
fn Book::build(self : Book) -> Fragment raise {
  self
  .clear(false)
  .then_(self.reset(false))
  .then_(self.tally())
  .then_(self.range_init())
  .then_(self.build_ranges())
  .then_(self.validate())
  .then_(self.clear(true))
  .then_(self.reset(true))
  .then_(self.sort())
}
