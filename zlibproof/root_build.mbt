// The outer rank counts uninitialized slots. The inner rank counts
// untested bits in this slot. The input, output and both canonical
// tables are invariant throughout these two loops.

///|
fn Book::root_info(self : Book) -> (Int32, Int32, Int32, Int32) {
  if self is LitBook {
    (21, 0, 8, 256)
  } else {
    (22, 256, 6, 64)
  }
}

///|
fn Book::root_regs(
  self : Book,
  fields : Array[String],
  facts : String,
  regs : Array[(Int32, String)],
) -> String {
  let keep = if self is LitBook { "" } else { "zroot(ws,0,ll,8,256) && " }
  registers(
    ["ll", "dl"] + fields,
    "\{keep}LENGTH(ll) <= 286 && LENGTH(dl) <= 32 && ztable(ws,412,ll,15) && ztable(ws,752,dl,15) && \{remaining} <= outer && \{remaining} <= fuel && \{tokens_scan} == \{res} && \{facts}",
    [(23, "2")] + regs,
  )
}

///|
fn Book::root_start(self : Book) -> String {
  self.root_regs([], "true", [])
}

///|
fn Book::root_state(
  self : Book,
  test_ : String,
  scanning~ : Bool = false,
  written~ : Bool = false,
) -> String {
  let (_, a, w, n) = self.root_info()
  let xs = self.info().5
  let k = if written { "k+1" } else { "k" }
  let valid = "zroot(ws,\{a},\{xs},\{w},\{k}) && k < \{n}"
  let check = if scanning {
    "d < \{w} && c < EXP(2,d) && first(\{xs},d+1) <= 2*c && zpath(\{xs},\{w},k,d,c) && "
  } else {
    ""
  }
  self.root_regs(
    ["k"] + (if scanning { ["d", "c"] } else { [] }),
    "\{valid} && \{check}\{test_}",
    [(10, "k")] + (if scanning { [(9, "c"), (11, "d")] } else { [] }),
  )
}

///|
fn Book::root_step(
  self : Book,
  body : @kernel.Term,
  labels : Array[String],
) -> Fragment raise {
  let (name, _, table, _, _, _) = self.info()
  let (_, base, w, n) = self.root_info()
  let k = "(k : Num)"
  let d = "(d : Num)"
  let c = "(c : Num)"
  let e = "\{d}+1"
  let xs = self.widths()
  let y = "2*\{c}+zroot_bit(\{k},\{d})"
  let first = "first(\{xs},\{e})"
  let limit = "\{first}+count(\{xs},\{e})"
  let offset = "\{y}-\{first}"
  let sym = "symbol_at(\{xs},\{e},\{offset},0)"
  let bound = "\{n}-k == s_rank"
  let state = (s : String) => self.root_state("\{bound} && \{s}", scanning=true)
  let args = [xs, "\{w}", k, d, c]
  let side = seq([ws_reduce(), arw([]), @int.asm_arith_tac])
  let facts = seq([
    @tactics.strip_assume_tac(at("zroot_digit", [k, d])),
    get_fact("zroot_range", [d, c, k]),
    get_fact("zshl", ["1", c]),
    use_words(),
    both([
      arith("EXP(2,1) == 2"),
      @equal.gsym(@words.thm("WORD_ADD")),
      arith("∀ x : Num, ∀ c : Num, x+2*c == 2*c+x"),
    ]),
    ws_reduce(),
    get_fact(
      "zlookup_row",
      [ws, "\{table}", xs, "15", e],
      tac=seq([arw([]), @int.asm_arith_tac]),
    ),
    @tactics.rule_assum_tac(t => @equal.conv_rule(@calc_num.num_reduce_conv, t)),
    ws_el(),
    get_fact("zcode_bound", [xs, e]),
    comparisons(),
  ])
  let hit = seq([
    facts,
    have("\{y}<\{limit}", @int.asm_arith_tac),
    @tactics.assume_tac(at("zslot_limit", [xs, e])),
    get_fact("zword_sub", [y, first]),
    use_words(),
    both([@equal.gsym(@words.thm("WORD_ADD"))]),
    val_words_tac(),
    get_fact(
      "zlookup_slot",
      [ws, "\{table}", xs, "15", e, offset],
      tac=seq([arw([]), @int.asm_arith_tac]),
    ),
    @tactics.rule_assum_tac(t => @equal.conv_rule(@calc_num.num_reduce_conv, t)),
    ws_el(),
  ])
  let put = (value : String) => {
    let index = "\{base}+\{k}"
    seq([
      get_fact(
        "zroot_extend",
        [ws, "\{base}", xs, "\{w}", k, value],
        tac=seq([arw([]), @int.asm_arith_tac]),
      ),
      witnesses({ "ws": "list_update(\{ws},\{index},\{value})" }),
      both([@arith.thm("ADD_CLAUSES")]),
      arw([thm("length_list_update")]),
      @tactics.repeat_tac(
        @tactics.first(
          @list.List([
            @tactics.conj_tac,
            @tactics.match_mp_tac(thm("ztable_keep")),
            @tactics.match_mp_tac(thm("zroot_keep")),
          ]),
        ),
      ),
      arw([]),
      @int.asm_arith_tac,
    ])
  }
  let fill = seq([
    hit,
    get_fact("zpath_hit", args, tac=seq([arw([]), @int.asm_arith_tac])),
    get_fact("zshl", ["4", sym]),
    use_words(),
    both([arith("EXP(2,4) == 16"), @equal.gsym(@words.thm("WORD_ADD"))]),
    put("(word(16*\{sym}+(\{e})) : Word[32])"),
  ])
  let miss = seq([
    facts,
    get_fact("zpath_miss", args, tac=seq([arw([]), @int.asm_arith_tac])),
    @tactics.assume_tac(at("zfirst_next", [xs, e])),
    witnesses({ "d": e, "c": y }),
    arw([]),
    @int.asm_arith_tac,
  ])
  let zero = seq([
    ws_reduce(),
    have("zroot_entry(word(0),\{xs},\{w},\{k})", rw([thm("zroot_entry")])),
    put("(word(0) : Word[32])"),
  ])
  let rank = ranked_by("\{w}-\{d}")
  cut(
    name + "_prefix_step",
    state("\{w}-d == r"),
    @basics.dest_list(body).to_array(),
    self.root_state(bound, written=true),
    [state("\{w}-d < r")] + labels,
    [
      side,
      side,
      side,
      seq([hit, arw([]), @int.asm_arith_tac]),
      side,
      fill,
      miss,
      side,
      zero,
    ],
    inner=true,
    rules=["zws_load", "zws_store"],
  ).ranked(name + "_prefix", "r", "\{w}", state("true"), rank, rank)
}

///|
fn Book::compile_root(self : Book) -> Fragment raise {
  let name = self.info().0
  let (part, _, _, n) = self.root_info()
  let (init, loop_, _) = dyn_parts(part)
  let (setup, body, advance) = split_loop(loop_)
  let start = self.root_state("true")
  let bound = "\{n}-k == s_rank"
  let labels = [self.root_state("\{n}-k < s_rank")] + dyn_labels()
  let outer = cut(
    name + "_root_start",
    self.root_start(),
    init,
    start,
    dyn_labels(),
    [
      seq([
        witnesses({ "k": "0" }),
        arw([thm("zroot"), arith("∀ k : Num, !(k<0)")]),
        calc(),
        rw([]),
      ]),
    ],
  )
  let inner = cut(
    name + "_prefix_start",
    self.root_state(bound),
    setup,
    self.root_state("\{bound} && true", scanning=true),
    labels,
    [
      seq([
        witnesses({ "d": "0", "c": "0" }),
        arw([thm("zpath_start")]),
        calc(),
        rw([thm("zsearch_start")]),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let done = if self is LitBook {
    Book::DistBook.root_start()
  } else {
    tokens()
  }
  let finish = seq([
    ws_reduce(),
    comparisons(),
    have("(k : Num)+1 == \{n}", @int.asm_arith_tac),
    @tactics.pop_assum(t => both([t])),
    witnesses({ "mode": "2" }),
    arw([thm("zbooks")]),
    calc(),
    rw([]),
  ])
  let next = seq([
    ws_reduce(),
    comparisons(),
    witnesses({ "k": "(k : Num)+1" }),
    arw([]),
    @int.asm_arith_tac,
  ])
  let end = cut(
    name + "_root_advance",
    self.root_state(bound, written=true),
    advance,
    done,
    labels,
    [next, finish],
  )
  let rank = ranked_by("\{n}-(k : Num)")
  outer.then_(
    inner
    .then_(self.root_step(body, labels))
    .then_(end)
    .ranked(name + "_root", "s_rank", "\{n}", start, rank, rank),
  )
}
