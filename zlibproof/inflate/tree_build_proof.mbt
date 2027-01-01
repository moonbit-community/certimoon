// The release has three inlined copies of the canonical builder. They
// differ in the input slice, depth, validation test and live memory.

///|
priv enum Book {
  CodeBook
  LitBook
  DistBook
}

///|
fn Book::info(self : Book) -> (String, Int32, Int32, String, Int32, String) {
  match self {
    CodeBook => ("zcl", 5, 340, "320", 7, "tree")
    LitBook => ("zll", 11, 412, "0", 15, "ll")
    DistBook => ("zdd", 16, 752, "LENGTH(ll)", 15, "dl")
  }
}

///|
fn Book::widths(self : Book) -> String {
  "(\{self.info().5} : \{ns})"
}

///|
let trees_cont = "ztrees(\{dyn_args},(p,ll,dl)) == \{res}"

///|
let tree_pair = "\{dy_prior} && start <= p && b < 8 && 257 <= LENGTH(ll) && LENGTH(ll) <= 286 && 1 <= LENGTH(dl) && LENGTH(dl) <= 32 && ALL((x : Num) => x <= 15,ll) && ALL((x : Num) => x <= 15,dl) && \{trees_cont}"

///|
fn Book::state(
  self : Book,
  extra : Array[String],
  facts : String,
  regs : Array[(Int32, String)],
) -> String {
  let (fields, req, live) = match self {
    CodeBook =>
      (
        ["start", "nll", "nd", "tree"],
        "\{dy_prior} && \{sizes_ok} && start <= p && b < 8 && LENGTH(tree) == 19 && ALL((x : Num) => x <= 7,tree) && zlens(ws,320,tree) && zcheck_cl(\{dyn_args},nll,nd,p,tree) == \{res}",
        [(19, "nll"), (24, "nd")],
      )
    LitBook =>
      (
        ["start", "ll", "dl"],
        "\{tree_pair} && zlens(ws,0,ll) && zlens(ws,LENGTH(ll),dl) && !(EL(256,ll) == 0)",
        [(19, "LENGTH(ll)"), (24, "LENGTH(dl)")],
      )
    DistBook =>
      (
        ["start", "ll", "dl"],
        "\{tree_pair} && valid_litlen_tree(ll) && ztable(ws,412,ll,15) && zlens(ws,LENGTH(ll),dl)",
        [(19, "LENGTH(ll)"), (24, "LENGTH(dl)")],
      )
  }
  registers(fields + extra, "\{req} && \{facts}", [(23, "2")] + live + regs)
}

///|
fn Book::valid(self : Book) -> String {
  match self {
    CodeBook => "valid_code_tree(tree)"
    LitBook => "valid_litlen_tree(ll)"
    DistBook => "valid_distance_tree(dl)"
  }
}

///|
fn Book::counts(self : Book) -> String {
  let (_, _, a, _, d, xs) = self.info()
  "ztally(ws,\{a},\{xs},\{d})"
}

///|
fn Book::starts(self : Book) -> String {
  let (_, _, a, _, d, xs) = self.info()
  "\{self.counts()} && zstarts(ws,\{a},\{xs},\{d+1})"
}

///|
fn Book::built(self : Book) -> String {
  self.starts() + " && " + self.valid()
}

///|
fn Book::zeroed(self : Book, cursor : Bool, test_ : String) -> String {
  let (_, _, a, _, _, _) = self.info()
  let extra = if cursor { self.built() + " && " } else { "" }
  let base = if cursor { 840 } else { a }
  self.state(["k"], "\{extra}zzero(ws,\{base},k) && \{test_}", [(10, "k")])
}

///|
fn Book::clean(self : Book, cursor : Bool) -> String {
  let d = self.info().4
  self.zeroed(cursor, "k <= \{d} && \{d}-k < \{d+1}")
}

///|
fn Book::blank(self : Book, cursor : Bool) -> String {
  let d = self.info().4
  self.zeroed(cursor, "k <= \{d+1} && \{d+1} <= k")
}

///|
fn build_finish() -> @tactics.Tactic raise {
  let keep = ["zlens_keep", "ztally_keep", "zstarts_keep", "ztable_keep"].map(n => {
    @tactics.match_mp_tac(thm(n))
  })
  seq([
    arw([thm("length_list_update")]),
    @tactics.repeat_tac(@tactics.first(@list.List([@tactics.conj_tac] + keep))),
    arw([]),
    @int.asm_arith_tac,
  ])
}

///|
fn Book::clear(self : Book, cursor : Bool) -> Fragment raise {
  let (name, part, a, _, d, _) = self.info()
  let k = "(k : Num)"
  let ix = if cursor { 840 } else { a }
  let op = if cursor { "_cursors" } else { "_counts" }
  let body = dyn_parts(part + (if cursor { 3 } else { 0 })).1
  let side = seq([ws_reduce(), arw([]), @int.asm_arith_tac])
  let step = seq([
    ws_reduce(),
    comparisons(),
    get_fact(
      "zclear_step",
      [ws, "\{ix}", k],
      tac=seq([arw([]), @int.asm_arith_tac]),
    ),
    witnesses({ "k": k + "+1", "ws": "list_update(\{ws},\{ix}+\{k},word(0))" }),
    build_finish(),
  ])
  let rank = ranked_by("\{d}-\{k}")
  let state = (test_ : String) => {
    self.zeroed(cursor, "k <= \{d} && \{d}-k \{test_} r")
  }
  cut(
    name + op + "_step",
    state("=="),
    @basics.dest_list(body).to_array(),
    self.blank(cursor),
    [state("<")] + dyn_labels(),
    [side, step, step],
    inner=true,
    rules=["zws_store"],
  ).ranked(name + op, "r", "\{d}", self.clean(cursor), rank, rank)
}

///|
fn Book::prefix(self : Book, scatter : Bool, test_ : String) -> String {
  let (_, _, a, _, d, xs) = self.info()
  let prefix = if scatter {
    "\{self.built()} && zsorted(ws,\{a},\{xs},\{d},k)"
  } else {
    "ztally(ws,\{a},widths_take(k,\{xs}),\{d})"
  }
  self.state(["k"], "\{prefix} && \{test_}", [(10, "k")])
}

///|
fn Book::first_prefix(self : Book, scatter : Bool) -> String {
  self.prefix(scatter, "k < LENGTH(\{self.info().5})")
}

///|
fn Book::last_prefix(self : Book, scatter : Bool) -> String {
  let xs = self.info().5
  self.prefix(scatter, "k <= LENGTH(\{xs}) && LENGTH(\{xs}) <= k")
}

///|
fn Book::reset(self : Book, scatter : Bool) -> Fragment raise {
  let (name, part, a, _, d, xs) = self.info()
  let op = if scatter { "_scatter_init" } else { "_tally_init" }
  let init = seq([
    have("(k : Num) == \{d+1}", @int.asm_arith_tac),
    @logic.subst_only("k"),
    witnesses({ "k": "0" }),
    rw([thm("widths_take")]),
    asimp([thm("zblank"), thm("zsorted_init"), arith("\{d}+1 == \{d+1}")]),
    @int.asm_arith_tac,
  ])
  ignore(xs)
  ignore(a)
  cut(
    name + op,
    self.blank(scatter),
    dyn_parts(part + (if scatter { 4 } else { 1 })).0,
    self.first_prefix(scatter),
    dyn_labels(),
    [init],
  )
}

///|
fn table_reads() -> Unit raise {
  let vars = "∀ ws : \{ws_ty}, ∀ a : Num, ∀ xs : \{ns}, ∀ d : Num, ∀ k : Num, "
  let x = "EL(k,xs)"
  let _ = lemma(
    "zlens_read",
    vars +
    "zlens(ws,a,xs) && ALL((x : Num) => x <= d,xs) && k < LENGTH(xs) → EL(a+k,ws) == word(\{x}) && \{x} <= d",
    seq([
      rw([thm("zlens"), @equal.gsym(@lists.thm("ALL_EL"))]),
      strip(),
      asimp([]),
    ]),
  )
  let _ = lemma(
    "ztally_read",
    vars + "ztally(ws,a,xs,d) && k <= d → EL(a+k,ws) == word(zfreq(xs,k))",
    seq([rw([thm("ztally")]), strip(), asimp([])]),
  )
  let _ = lemma(
    "zstarts_read",
    vars +
    "zstarts(ws,a,xs,d+1) && zsorted(ws,a,xs,d,k) → (∀ e : Num, 0 < e && e <= d → EL(a+32+e,ws) == word(zoff(xs,e)) && EL(840+e,ws) == word(zfreq(widths_take(k,xs),e)))",
    seq([
      rw([thm("zstarts"), thm("zsorted")]),
      strip(),
      have("(e : Num)<(d : Num)+1", @int.asm_arith_tac),
      asimp([]),
    ]),
  )
}

///|
fn ws_el() -> @tactics.Tactic raise {
  seq([
    @logic.use_eqs(t => @logic.eq_of(t, "EL")),
    both([@equal.gsym(@words.thm("WORD_ADD"))]),
    val_words_tac(),
  ])
}

///|
fn Book::read_width(self : Book) -> @tactics.Tactic raise {
  let (_, _, _, origin, d, _) = self.info()
  let k = "(k : Num)"
  let base = if self is DistBook { "LENGTH((ll : \{ns}))" } else { origin }
  seq([
    ws_reduce(),
    get_fact("zlens_read", [ws, base, self.widths(), "\{d}", k], tac=arw([])),
    if self is DistBook {
      both([arith("∀ k : Num, k+LENGTH((ll : \{ns})) == LENGTH(ll)+k")])
    } else {
      @tactics.all_tac
    },
    both([@arith.thm("ADD_CLAUSES")]),
    ws_el(),
  ])
}

///|
fn Book::tally(self : Book) -> Fragment raise {
  let (name, part, a, _, d, xs) = self.info()
  let k = "(k : Num)"
  let lens = self.widths()
  let x = "EL(\{k},\{lens})"
  let prefix = "widths_take(\{k},\{lens})"
  let freq = "zfreq(\{prefix},\{x})"
  let side = seq([self.read_width(), arw([]), @int.asm_arith_tac])
  let step = seq([
    self.read_width(),
    get_fact("ztally_read", [ws, "\{a}", prefix, "\{d}", x], tac=arw([])),
    ws_el(),
    comparisons(),
    get_fact("zsplit_next", [k, lens]),
    get_fact(
      "ztally_step",
      [ws, "\{a}", prefix, "\{d}", x],
      tac=seq([arw([]), @int.asm_arith_tac]),
    ),
    witnesses({
      "ws": "list_update(\{ws},\{a}+\{x},word(\{freq}+1))",
      "k": k + "+1",
    }),
    build_finish(),
  ])
  let state = (cmp : String) => {
    self.prefix(false, "k < LENGTH(\{xs}) && LENGTH(\{xs})-k \{cmp} r")
  }
  let rank = ranked_by("LENGTH(\{lens})-\{k}")
  cut(
    name + "_tally_step",
    state("=="),
    @basics.dest_list(dyn_parts(part + 1).1).to_array(),
    self.last_prefix(false),
    [state("<")] + dyn_labels(),
    [side, side, side, step, step],
    inner=true,
    rules=["zws_load", "zws_store"],
  ).ranked(name + "_tally", "r", "318", self.first_prefix(false), rank, rank)
}

///|
fn Book::ranges(self : Book, test_ : String) -> String {
  let (_, _, a, _, _, xs) = self.info()
  self.state(
    ["e"],
    "\{self.counts()} && zstarts(ws,\{a},\{xs},e) && 1 <= e && \{test_}",
    [(12, "e"), (13, "first(\{xs},e)"), (17, "zoff(\{xs},e)")],
  )
}

///|
fn Book::range_init(self : Book) -> Fragment raise {
  let (name, part, _, _, d, _) = self.info()
  let init = seq([
    have("(k : Num) == LENGTH(\{self.widths()})", @int.asm_arith_tac),
    @logic.subst_only("k"),
    both([thm("zsplit_end")]),
    witnesses({ "e": "1" }),
    arw([
      thm("zoff_start"),
      thm("zstarts"),
      arith("∀ e : Num, !(0 < e && e < 1)"),
    ]),
    calc(),
    rw([]),
  ])
  cut(
    name + "_range_init",
    self.last_prefix(false),
    dyn_parts(part + 2).0,
    self.ranges("e <= \{d}"),
    dyn_labels(),
    [init],
  )
}

///|
fn Book::range_end(self : Book) -> String {
  let d = self.info().4
  self.ranges("\{d+1} <= e && e <= \{d+1}")
}

///|
fn Book::build_ranges(self : Book) -> Fragment raise {
  let (name, part, a, _, d, _) = self.info()
  let lens = self.widths()
  let e = "(e : Num)"
  let first = "first(\{lens},\{e})"
  let off = "zoff(\{lens},\{e})"
  let count = "count(\{lens},\{e})"
  let w1 = "list_update(\{ws},\{a+16}+\{e},word(\{first}))"
  let w2 = "list_update(\{w1},\{a+32}+\{e},word(\{off}))"
  let side = seq([ws_reduce(), arw([]), @int.asm_arith_tac])
  let step = seq([
    ws_reduce(),
    comparisons(),
    get_fact(
      "zstarts_step",
      [ws, "\{a}", lens, e],
      tac=seq([arw([]), @int.asm_arith_tac]),
    ),
    @tactics.rule_assum_tac(t => @equal.conv_rule(@calc_num.num_reduce_conv, t)),
    get_fact("ztally_read", [ws, "\{a}", lens, "\{d}", e], tac=arw([])),
    get_fact("zfreq_pos", [lens, e]),
    get_fact("zoff_step", [lens, e]),
    have(
      "!(\{a}+\{e} == \{a+16}+\{e}) && !(\{a}+\{e} == \{a+32}+\{e})",
      @int.asm_arith_tac,
    ),
    @logic.split_conjs(),
    witnesses({ "ws": w2, "e": e + "+1" }),
    take_star(),
    asimp([thm("el_list_update_other"), thm("length_list_update")]),
    @tactics.disch_tac,
    get_fact(
      "zshl",
      ["1", if source_leaf() { "\{first}+\{count}" } else { "\{count}+\{first}" }],
    ),
    arw(
      [@equal.gsym(@words.thm("WORD_ADD")), thm("zfirst_next")] +
      (if source_leaf() {
        []
      } else {
        [arith("∀ x : Num, ∀ y : Num, 2*(x+y) == 2*(y+x)")]
      }),
    ),
    calc(),
    build_finish(),
  ])
  let state = (cmp : String) => self.ranges("e <= \{d} && \{d}-e \{cmp} r")
  let rank = ranked_by("\{d}-\{e}")
  cut(
    name + "_ranges_step",
    state("=="),
    @basics.dest_list(dyn_parts(part + 2).1).to_array(),
    self.range_end(),
    [state("<")] + dyn_labels(),
    [side, side, side, step, step],
    inner=true,
    rules=["zws_store", "zws_load"],
  ).ranked(name + "_ranges", "r", "\{d}", self.ranges("e <= \{d}"), rank, rank)
}
