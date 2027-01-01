///|
let start_pos = "(start : Num)"

///|
let cl_cont = "zcl_input(\{dyn_args},nll,nd,ncl) == \{res}"

///|
let sizes_ok = "257 <= nll && nll <= 286 && 1 <= nd && nd <= 32"

///|
fn header_math() -> Unit raise {
  let args = "seed,win,input,cap,fuel,start,hist,last"
  def(
    "zcl_input",
    "zcl_input(\{args},nll,nd,ncl) == (if start+14+3*ncl <= 8*LENGTH(input) { zcheck_cl(\{args},nll,nd,start+14+3*ncl,cl_lengths(input,start+14,ncl)) } else { MemberResultOf(1,0,hist) })",
  )
  let nll = "257+le_bits(input,start,5)"
  let nd = "1+le_bits(input,start+5,5)"
  let nc = "4+le_bits(input,start+10,4)"
  let _ = lemma(
    "zbegin_fields",
    "∀ seed : \{bs}, ∀ win : Num, ∀ input : \{bs}, ∀ cap : Num, ∀ fuel : Num, ∀ start : Num, ∀ hist : \{bs}, ∀ last : Num, start+14 <= 8*LENGTH(input) → zbegin(\{args}) == (if 286 < \{nll} { MemberResultOf(1,0,hist) } else { zcl_input(\{args},\{nll},\{nd},\{nc}) })",
    seq([
      strip(),
      arw(
        [
          "zbegin", "block_command", "dynamic_header", "zcl_input", "zcheck_cl",
          "ztrees", "in_bits",
        ].map(thm) +
        [arith("∀ p : Num, ∀ n : Num, p+(14+3*n) == p+14+3*n")],
      ),
      calc(),
      rw([]),
      @class.asm_cases_tac(tm("286 < 257+le_bits(\{source},\{start_pos},5)")),
      @class.asm_cases_tac(
        tm("\{start_pos}+14+3*(4+le_bits(\{source},start+10,4)) <= \{bit_end}"),
      ),
      arw([]),
      arw(["expand_trees", "dynamic_command"].map(thm) + commit_rules()),
    ]),
  )
}

///|
fn dyn_refill(
  name : String,
  k : String,
  value : String,
  state : (String) -> String,
  pre : String,
  post : String,
  code : @kernel.Term,
  labels : Array[String],
  eof : @tactics.Tactic,
) -> Fragment raise {
  let rank = "\{k}-b"
  let step = seq([
    comparisons(),
    have("(b : Num)<24", @int.asm_arith_tac),
    witnesses({ "b": "(b : Num)+8", "i": "(i : Num)+1" }),
    asimp([thm("zrefill"), @equal.gsym(@words.thm("WORD_ADD"))]),
    @int.asm_arith_tac,
  ])
  let stop = seq([comparisons(), witnesses({}), arw([]), @int.asm_arith_tac])
  let body = cut(
    name + "_refill_step",
    state("\{rank} == r"),
    @basics.dest_list(code).to_array(),
    post,
    [state("\{rank} < r")] + labels,
    [
      seq([comparisons(), eof]),
      seq([comparisons(), @int.asm_arith_tac]),
      step,
      stop,
    ],
    inner=true,
  )
  let proof = ranked_by(value + "-(b : Num)")
  body.ranked(name + "_refill", "r", "13", pre, proof, proof)
}

///|
fn count_state(index : Int32, bound : String) -> String {
  let k = if index == 2 { 4 } else { 5 }
  let base = "b < \{k}+8 && \{bound}"
  if index == 0 {
    registers(
      [],
      "3 <= p && \{remaining} < outer && \{remaining} < fuel && zbegin(seed,win,input,LENGTH(buf),fuel,p,hist,last) == \{res} && \{base}",
      [(23, "2")],
    )
  } else {
    let off = index * 5
    registers(
      ["start"],
      "\{dy_prior} && start+\{off} <= p && p <= start+\{off} && zbegin(\{dyn_args}) == \{res} && \{base}",
      [(23, "2"), (19, "257+le_bits(input,start,5)")] +
      (if index == 2 { [(24, "1+le_bits(input,start+5,5)")] } else { [] }),
    )
  }
}

///|
fn cl_state(bound : String, zero : Bool) -> String {
  let prefix = if zero {
    "p <= start+14 && start+14 <= p && k < 19 && zzero(ws,320,k)"
  } else {
    "p <= start+14+3*k && start+14+3*k <= p && k < ncl && zlens(ws,320,cl_lengths(input,start+14,k))"
  }
  registers(
    ["start", "nll", "nd", "ncl", "k"],
    "\{dy_prior} && \{sizes_ok} && 4 <= ncl && ncl <= 19 && \{cl_cont} && \{prefix} && \{bound}",
    [(23, "2"), (19, "nll"), (24, "nd"), (28, "ncl"), (10, "k")],
  )
}

///|
fn count_field(index : Int32) -> Fragment raise {
  let width = if index == 2 { "4" } else { "5" }
  let start = if index == 0 { "(p : Num)" } else { start_pos }
  let pre = if index == 0 { dyn_entry() } else { count_state(index, "b < 8") }
  let ready = count_state(index, width + " <= b")
  let post = if index == 2 {
    cl_state("b < 8", true)
  } else {
    count_state(index + 1, "b < 8")
  }
  let fail = seq([
    have("!(\{start}+14 <= \{bit_end})", @int.asm_arith_tac),
    resolve_by("zbegin", ["zbegin", "block_command", "in_bits"].map(thm)),
    calc(),
    rw(commit_rules()),
    member_done(),
  ])
  let fill = dyn_refill(
    "zcount\{index}",
    width,
    width,
    x => count_state(index, x),
    pre,
    ready,
    dyn_parts(index).1,
    dyn_labels(),
    fail,
  )
  let p = "(p : Num)"
  let b = "(b : Num)"
  let consume = seq([
    get_fact("zconsume", [source, p, b, width]),
    get_fact("zbits_" + width, [source, p, b]),
    use_words(),
    both([
      @equal.gsym(@words.thm("WORD_ADD")),
      arith("∀ a : Num, a+257 == 257+a"),
    ]),
  ])
  let changes = { "b": "\{b}-\{width}", "p": "\{p}+\{width}", "start": start }
  let size = "257+le_bits(\{source},\{start},5)"
  let nd = "1+le_bits(\{source},\{start}+5,5)"
  let nc = "4+le_bits(\{source},\{start}+10,4)"
  let done = if index < 2 {
    [
      seq([
        consume,
        witnesses(changes),
        if index == 1 {
          have("\{p} == \{start}+5", @int.asm_arith_tac)
        } else {
          @tactics.all_tac
        },
        arw([arith("∀ x : Num, x+1 == 1+x")]),
        @int.asm_arith_tac,
      ]),
    ]
  } else {
    let facts = seq([
      consume,
      have("\{p} == \{start}+10", @int.asm_arith_tac),
      get_fact("zbegin_fields", [
        "(seed : \{bs})", "(win : Num)", source, capacity, "(fuel : Num)", start, history, "(last : Num)",
      ]),
      @tactics.mp_tac(at("le_bits_bound", ["5", source, start])),
      @tactics.mp_tac(at("le_bits_bound", ["5", source, start + "+5"])),
      @tactics.mp_tac(at("le_bits_bound", ["4", source, start + "+10"])),
      calc(),
      @tactics.disch_tac,
      @tactics.disch_tac,
      @tactics.disch_tac,
      comparisons(),
    ])
    changes["nll"] = size
    changes["nd"] = nd
    changes["ncl"] = nc
    changes["k"] = "0"
    [
      seq([
        facts,
        have("286 < \{size}", @int.asm_arith_tac),
        resolve_by("zbegin", []),
        member_done(),
      ]),
      seq([
        facts,
        have("!(286 < \{size})", @int.asm_arith_tac),
        witnesses(changes),
        resolve_by("zbegin", [
          arith("∀ x : Num, x+4 == 4+x"),
          thm("zzero"),
          arith("∀ i : Num, !(i<0)"),
        ]),
        @int.asm_arith_tac,
      ]),
    ]
  }
  fill.then_(
    cut(
      "zcount\{index}_read",
      ready,
      dyn_parts(index + 1).0,
      post,
      dyn_labels(),
      done,
    ),
  )
}

///|
fn ws_reduce() -> @tactics.Tactic raise {
  seq([
    @tactics.rule_assum_tac(t => @equal.conv_rule(@calc_num.num_reduce_conv, t)),
    calc(),
    both([@equal.gsym(@words.thm("WORD_ADD")), thm("length_list_update")]),
    val_words_tac(),
  ])
}

///|
fn cl_clear() -> Fragment raise {
  let k = "(k : Num)"
  let pre = cl_state("b < 8", true)
  let post = cleared()
  let step = seq([
    ws_reduce(),
    comparisons(),
    get_fact(
      "zclear_step",
      [ws, "320", k],
      tac=seq([arw([]), @int.asm_arith_tac]),
    ),
    witnesses({ "k": k + "+1", "ws": "list_update(\{ws},320+\{k},word(0))" }),
    arw([thm("length_list_update")]),
    @int.asm_arith_tac,
  ])
  let rank = ranked_by("19-\{k}")
  let body = cut(
    "zcl_clear_step",
    cl_state("b < 8 && 19-k == r", true),
    @basics.dest_list(dyn_parts(3).1).to_array(),
    post,
    [cl_state("b < 8 && 19-k < r", true)] + dyn_labels(),
    [seq([ws_reduce(), arw([]), @int.asm_arith_tac]), step, step],
    inner=true,
    rules=["zws_store"],
  )
  body.ranked("zcl_clear", "r", "19", pre, rank, rank)
}

///|
fn cleared() -> String {
  cl_state("b < 8 && 19 <= k", true).replace_all(old="k < 19", new="k <= 19")
}

///|
fn cl_read_entry() -> String {
  cl_state("b < 8", false)
}

///|
fn cl_read_start() -> Fragment raise {
  let init = seq([
    have("(k : Num) == 19", @int.asm_arith_tac),
    @logic.subst_only("k"),
    get_fact("zcl_blank", [ws, source, start_pos + "+14"], tac=arw([])),
    witnesses({ "k": "0" }),
    calc(),
    arw([@arith.thm("ADD_CLAUSES")]),
    @int.asm_arith_tac,
  ])
  cut(
    "zcl_read_init",
    cleared(),
    dyn_parts(4).0,
    cl_read_entry(),
    dyn_labels(),
    [init],
  )
}

///|
fn cl_done() -> String {
  registers(
    ["start", "nll", "nd", "tree"],
    "\{dy_prior} && \{sizes_ok} && start <= p && b < 8 && LENGTH(tree) == 19 && ALL((x : Num) => x <= 7,tree) && zlens(ws,320,tree) && zcheck_cl(\{dyn_args},nll,nd,p,tree) == \{res}",
    [(23, "2"), (19, "nll"), (24, "nd")],
  )
}

///|
fn cl_read() -> Fragment raise {
  let p = "(p : Num)"
  let b = "(b : Num)"
  let k = "(k : Num)"
  let nc = "(ncl : Num)"
  let base = start_pos + "+14"
  let (ops, loop_, tail) = split_loop(dyn_parts(4).1)
  assert_true(ops.is_empty())
  let state = (s : String) => {
    cl_state("ncl-k == s_rank && b < 11 && \{s}", false)
  }
  let labels = [cl_state("b < 8 && ncl-k < s_rank", false)] + dyn_labels()
  let ready = state("3 <= b")
  let eof = seq([
    have("!(\{base}+3*\{nc} <= \{bit_end})", @int.asm_arith_tac),
    resolve_by("zcl_input", [thm("zcl_input")]),
    member_done(),
  ])
  let fill = dyn_refill(
    "zcl",
    "3",
    "3",
    state,
    cl_state("b < 8 && ncl-k == s_rank", false),
    ready,
    loop_,
    labels,
    eof,
  )
  let prep = seq([
    get_fact("zcl_order", [k]),
    get_fact(if source_leaf() { "source_cl_index" } else { "zcl_index" }, [k]),
    get_fact("zbits_3", [source, p, b]),
    get_fact("zconsume", [source, p, b, "3"]),
    use_words(),
    ws_reduce(),
  ])
  let value = "le_bits(\{source},\{base}+3*\{k},3)"
  let step = (done : Bool) => {
    let changes = {
      "ws": "list_update(\{ws},320+cl_formula(\{k}),word(\{value}))",
      "p": "\{p}+3",
      "b": b + "-3",
      "k": k + "+1",
    }
    changes["tree"] = "cl_lengths(\{source},\{base},\{nc})"
    seq([
      prep,
      comparisons(),
      have("\{p} == \{base}+3*\{k}", @int.asm_arith_tac),
      get_fact(
        "zcl_step",
        [ws, source, base, k],
        tac=seq([arw([]), @int.asm_arith_tac]),
      ),
      witnesses(changes),
      if done {
        seq([
          have("\{k}+1 == \{nc}", @int.asm_arith_tac),
          @tactics.pop_assum(t => seq([both([t]), @tactics.assume_tac(t)])),
          have("\{p}+3 == \{base}+3*\{nc}", @int.asm_arith_tac),
          have("\{base}+3*\{nc} <= \{bit_end}", @int.asm_arith_tac),
          resolve_by("zcl_input", [thm("zcl_input"), thm("zcl_size")]),
        ])
      } else {
        @tactics.all_tac
      },
      take_star(),
      arw([thm("length_list_update")]),
      @tactics.disch_tac,
      arw([]),
      @int.asm_arith_tac,
    ])
  }
  let finish = cut(
    "zcl_read_width",
    ready,
    tail,
    cl_done(),
    labels,
    [seq([prep, arw([]), @int.asm_arith_tac]), step(false), step(true)],
    rules=if source_leaf() {
      ["zselect32", "zws_store"]
    } else {
      ["zselect32", "zselect_raw", "zws_store"]
    },
  )
  let rank = ranked_by("\{nc}-\{k}")
  fill
  .then_(finish)
  .ranked("zcl_read", "s_rank", "19", cl_read_entry(), rank, rank)
}
