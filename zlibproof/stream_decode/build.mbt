// Extracted function 3. Both width and table pointers are relative to
// the state base. The three loops use symbol, depth and symbol ranks.

///|
let sd_bparams : Array[String] = ["p", "wid", "n", "tab", "lim", "allow"]

///|
let sd_bsrc = "word_add(\{word("p")},\{word("wid")})"

///|
let sd_bbase = "word_add(\{word("p")},\{word("tab")})"

///|
let sd_raw = "(raw : \{bs})"

///|
let sd_bguard : String = "0 < val(\{word("n")}) && val(n) == LENGTH(\{sd_lens}) && LENGTH(lens) <= 288 && " +
  "LENGTH(\{sd_raw}) == LENGTH(lens) && sd_widths(raw,0,lens) && ALL((v : Num) => v <= val(\{word("lim")}),lens) && " +
  "1 <= val(lim) && val(lim) <= 15 && val(\{word("allow")}) <= 1 && " +
  "val(\{sd_bsrc})+LENGTH(raw) <= 4294967296 && val(\{sd_bbase})+LENGTH((old : \{bs})) <= 4294967296 && 192+2*LENGTH(lens) <= LENGTH(old)"

///|
let sd_want = "sd_accept(\{sd_lens},val(\{word("lim")}),\{word("allow")})"

///|
fn sd_bmem(rows : String) -> String {
  region(["pts(val(\{sd_bbase}),\{rows})", "pts(val(\{sd_bsrc}),\{sd_raw})"])
}

///|
fn sd_build_contract() -> Contract {
  let post = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => ∃ built : \{bs}, " +
    "LENGTH(built) == LENGTH((old : \{bs})) && (\{sd_want} → sd_canonical(built,0,lens,val(lim))) && (\{sd_bmem("built")})(gs,ms,h)"
  exact_contract(
    5,
    sd_bparams,
    ["old : " + bs, "raw : " + bs, "lens : " + sd_ns],
    sd_bparams,
    ["wasm_bool(\{sd_want})"],
    sd_bmem("(old : \{bs})"),
    post,
    req=sd_bguard,
  )
}

///|
fn sd_build_views() -> Unit raise {
  def(
    "sd_accept",
    "sd_accept(\{sd_lens},\{sd_depth},\{word("allow")}) == " +
    "(tree_complete(lens,depth) || (!(depth == 7) && tree_singleton(lens)) || (allow == word(1) && ALL((x : Num) => x == 0,lens)))",
  )
  let z = word("word(0)")
  let first = @bool.gen_all(
    @simp.rewrite_rule(
      ths([
        @words.thm("WORD_ADD_0"),
        @words.thm("VAL_WORD_0"),
        @arith.thm("ADD_CLAUSES"),
        @wasm.thm("take"),
        @wasm.thm("drop"),
        @lists.thm("APPEND"),
      ]),
    )(
      at("st_memory_fill_slice", [
        "(v : List[Value])",
        "(l : List[Value])",
        word("base"),
        sd_rows,
        "(fp : \{rty})",
        z,
        z,
        word("word(64)"),
      ]),
    ),
  )
  @logic.record(
    "sd_zero_counts",
    @equal.conv_rule(@words.word_reduce_conv, first),
  )
  let i = word("i")
  let d = word("lim")
  let read = "(word_zx(EL(val(\{i}),\{sd_raw})) : Word[32])"
  let _ = lemma(
    "sd_build_width",
    "∀ raw : \{bs}, ∀ lens : \{sd_ns}, ∀ lim : Word[32], ∀ i : Word[32], " +
    "sd_widths(raw,0,lens) && ALL((v : Num) => v <= val(lim),lens) && val(i) < LENGTH(lens) → " +
    "val(\{read}) == EL(val(i),lens) && val(\{read}) <= val(lim) && !word_ugt(\{read},lim)",
    seq([
      rw([
        thm("sd_widths"),
        thm("zbyte"),
        @arith.thm("ADD_CLAUSES"),
        @equal.gsym(@lists.thm("ALL_EL")),
        thm("val_ugt"),
        thm("val_byte_zx"),
      ]),
      gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @logic.have(
        "EL(val(\{i}),\{sd_lens}) <= val(\{d})",
        seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])]),
      ),
      @simp.asm_simp_tac(ths([])),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_bstate(
  names : Array[String],
  local_ : Array[String],
  fact : String,
  stack~ : Array[String] = [],
) -> String {
  let args = ["p", sd_bsrc, "n", sd_bbase, "lim", "allow"]
  let vars = names.map(k => "∃ \{k} : Word[32], ").join("")
  state_lambda +
  "vs == \{values(stack)} && (∃ rows : \{bs}, \{vars}lc == \{values(args+local_)} && " +
  "\{sd_bguard} && LENGTH(rows) == LENGTH(old) && (\{fact}) && " +
  "star(pts(val(\{sd_bbase}),rows),star(pts(val(\{sd_bsrc}),raw),(fp : \{rty})(gs,ms)),h))"
}

///|
fn sd_tally_inv(
  check : String,
  read~ : Bool = false,
  exit_~ : Bool = false,
) -> String {
  let z = "word(0)"
  let idx = if exit_ { "n" } else { "i" }
  let val = if read { "word_zx(EL(val(i),raw))" } else { "d" }
  let vars = (if read { [] } else { ["d"] }) +
    ["b"] +
    (if exit_ { [] } else { ["i"] })
  let guard_ = if exit_ { "true" } else { "val(i) < val(n)" }
  sd_bstate(
    vars,
    [val, "b", idx, z, z, z],
    "\{guard_} && \{check} && sd_tally(rows,lens,val(lim),val(\{idx}))",
  )
}

///|
fn sd_iteration_goal(body : @kernel.Term, back : String) -> @kernel.Term raise {
  let (vars, triple) = @basics.strip_forall(body)
  let labels = @basics.list_mk_icomb(
    "CONS",
    @list.List([tm(back), parts(triple)[8]]),
  )
  @bool.list_mk_forall(
    vars,
    @bool.mk_forall(
      tm("(rank : Num)"),
      @kernel.mk_comb(@kernel.rator(triple), labels),
    ),
  )
}

///|
fn sd_build_count(f : Contract) -> Piece raise {
  let body = tm(f.goal())
  let a = parts(@basics.strip_forall(body).1)
  let code = ops(f)
  let start = sd_tally_inv("val(n)-val(i) < val(n)+1")
  let back = sd_tally_inv("val(n)-val(i) < (rank : Num)")
  let here = "val(n)-val(i) == (rank : Num)"
  let leave = sd_tally_inv("true", exit_=true)
  let pre = scalar_piece(
    "build_zero",
    body,
    a[5],
    code[:11].to_owned(),
    tm(start),
    extra_rules=["sd_zero_counts"],
    vcs=[
      @int.asm_arith_tac,
      seq([
        @tactics.exists_tac(
          tm("APPEND(REPLICATE(64,(word(0) : Word[8])),drop(64,(old : \{bs})))"),
        ),
        sd_fact(
          "sd_tally_initial",
          ["(old : \{bs})", sd_lens, "val(\{word("lim")})"],
          @int.asm_arith_tac,
        ),
        arw([@words.thm("VAL_WORD_0")]),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let loop_ = code[11]
  assert_eq(@logic.head_name(loop_), "Loop")
  let run = scalar_piece(
    "build_tally",
    sd_iteration_goal(body, back),
    tm(sd_tally_inv(here)),
    @basics.dest_list(@kernel.rand(loop_)).to_array(),
    tm(leave),
    vcs=sd_tally_vcs(),
    afters=[sd_tally_inv(here, read=true)],
    extra_rules=["sd_symbol_load", "sd_table_load32", "sd_table_store32"],
  )
  let rank = seq([
    strip,
    arw([]),
    sd_witness(["val(\{word("n")})-val(\{word("i")})"]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([
          sd_witness([sd_rows, word("d"), word("b"), word("i")]),
          arw([]),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  ])
  pre.then_(
    run.ranked(
      "sd_build_count_loop",
      "rank",
      "val(\{word("n")})",
      start,
      rank,
      rank,
    ),
  )
}

///|
fn sd_tally_vcs() -> Array[@tactics.Tactic] raise {
  let i = word("i'")
  let rows = "(rows' : \{bs})"
  let code = "(word_zx(EL(val(\{i}),\{sd_raw})) : Word[32])"
  let lim = word("lim")
  let at = "val(word_jshl(\{code},word(2)))+0"
  let next = "sd_write(\{rows},\{at},word_add(word(sd_at(\{rows},\{at})),word(1)))"
  let read = (j : String) => {
    sd_fact(
      "sd_build_width",
      [sd_raw, sd_lens, lim, j],
      seq([arw([]), @int.asm_arith_tac]),
    )
  }
  let room = seq([
    read(i),
    sd_fact("sd_row_stride_2", [code], @int.asm_arith_tac),
    @int.asm_arith_tac,
  ])
  let bump = seq([
    sd_witness([next]),
    read(i),
    sd_fact(
      "sd_tally_store",
      [rows, sd_lens, "val(\{lim})", "val(\{i})", code],
      seq([arw([]), @int.asm_arith_tac]),
    ),
    sd_fact("val_add_one", [i, word("n")], arw([])),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("val_ult")]))),
  ])
  let retry = seq([bump, arw([]), @int.asm_arith_tac])
  let leave = seq([
    bump,
    @logic.have(
      "val(\{i})+1 == LENGTH(\{sd_lens}) && word_add(\{i},word(1)) == \{word("n")}",
      seq([rw([@equal.gsym(@words.thm("VAL_EQ"))]), @int.asm_arith_tac]),
    ),
    @logic.split_conjs(),
    @tactics.undisch_tac(
      tm("sd_tally(\{next},\{sd_lens},val(\{lim}),val(\{i})+1)"),
    ),
    arw([]),
  ])
  [
    @int.asm_arith_tac,
    seq([read(word("i")), @tactics.pop_assum(t => @tactics.mp_tac(t)), arw([])]),
    seq([sd_witness([sd_rows]), arw([])]),
    room,
    room,
    retry,
    leave,
  ]
}

///|
fn sd_range_inv(check : String, exit_~ : Bool = false) -> String {
  let d = if exit_ { "lim" } else { "d" }
  let guard_ = if exit_ { "true" } else { "val(d) < val(lim)" }
  let vars = if exit_ { ["b"] } else { ["d", "b"] }
  sd_bstate(
    vars,
    [
      d,
      "b",
      "n",
      "word(sd_rank_start(lens,val(\{d})+1))",
      "word(code_space(lens,val(\{d})))",
      "word(0)",
    ],
    "\{guard_} && \{check} && sd_ranges(rows,lens,val(lim),val(\{d}))",
  )
}

///|
fn sd_build_range(f : Contract) -> Piece raise {
  let body = tm(f.goal())
  let code = ops(f)
  let start = sd_range_inv("val(lim)-val(d) < val(lim)+1")
  let back = sd_range_inv("val(lim)-val(d) < (rank : Num)")
  let here = sd_range_inv("val(lim)-val(d) == (rank : Num)")
  let enter = sd_tally_inv("true", exit_=true)
  let leave = sd_range_inv("true", exit_=true)
  let pre = scalar_piece(
    "build_range_start",
    body,
    tm(enter),
    code[12:14].to_owned(),
    tm(start),
    vcs=[
      seq([
        sd_witness([sd_rows]),
        sd_fact(
          "sd_range_initial",
          [sd_rows, sd_lens, "val(\{word("lim")})"],
          seq([
            @tactics.undisch_tac(
              tm(
                "sd_tally(\{sd_rows},\{sd_lens},val(\{word("lim")}),val(\{word("n")}))",
              ),
            ),
            arw([]),
          ]),
        ),
        arw([@words.thm("VAL_WORD_0"), thm("sd_rank_zero")]),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let loop_ = code[14]
  assert_eq(@logic.head_name(loop_), "Loop")
  let run = scalar_piece(
    "build_ranges",
    sd_iteration_goal(body, back),
    tm(here),
    @basics.dest_list(@kernel.rand(loop_)).to_array(),
    tm(leave),
    vcs=sd_range_vcs(),
    extra_rules=["sd_table_load32", "sd_table_store32"],
  )
  let rank = seq([
    strip,
    arw([]),
    sd_witness(["val(\{word("lim")})-val(\{word("d")})"]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([
          sd_witness([sd_rows, word("d"), word("b")]),
          arw([]),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  ])
  pre.then_(
    run.ranked(
      "sd_build_range_loop",
      "rank",
      "val(\{word("lim")})",
      start,
      rank,
      rank,
    ),
  )
}

///|
fn sd_range_vcs() -> Array[@tactics.Tactic] raise {
  let lim = word("lim")
  let d = word("d")
  let xs = sd_lens
  let inc = "word_add(\{d},word(1))"
  let o = "val(word_jshl(\{inc},word(2)))"
  let first = "word_jshl(word(code_space(\{xs},val(\{d}))),word(1))"
  let left = "sd_write(\{sd_rows},\{o}+64,\{first})"
  let freq = "word(sd_at(\{left},\{o}+0))"
  let sum = "word_add(word(sd_rank_start(\{xs},val(\{d})+1)),\{freq})"
  let both = "sd_write(\{left},\{o}+128,\{sum})"
  let step = seq([
    sd_fact("val_add_one", [d, lim], arw([])),
    sd_fact("sd_row_stride_2", [inc], @int.asm_arith_tac),
  ])
  let room = seq([
    step,
    sd_fact(
      "sd_write_view",
      [sd_rows, "\{o}+64", word(first)],
      @int.asm_arith_tac,
    ),
    @int.asm_arith_tac,
  ])
  let run = (done_ : Bool) => {
    seq([
      sd_witness([both]),
      step,
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("val_ugt")]))),
      if done_ {
        seq([
          @tactics.conj_tac,
          @tactics.try_tac(
            @logic.solve(
              seq([rw([@equal.gsym(@words.thm("VAL_EQ"))]), @int.asm_arith_tac]),
            ),
          ),
          @logic.have("val(\{lim}) == val(\{d})+1", @int.asm_arith_tac),
        ])
      } else {
        @tactics.all_tac
      },
      @tactics.first_x_assum(t => {
        if @logic.head_name(@kernel.concl(t)) == "star" {
          @tactics.mp_tac(t)
        } else {
          @tactics.no_tac
        }
      }),
      arw([]),
      @tactics.disch_tac,
      arw([]),
      sd_fact(
        "sd_range_store",
        [sd_rows, xs, "val(\{lim})", "val(\{d})"],
        seq([
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.first(
            @list.List([
              @tactics.first_assum(t => @tactics.accept_tac(t)),
              @int.asm_arith_tac,
            ]),
          ),
        ]),
      ),
      if done_ {
        @tactics.first_assum(t => {
          guard @kernel.concl(t) == tm("val(\{lim}) == val(\{d})+1") else {
            return @tactics.no_tac
          }
          @tactics.rule_assum_tac(@simp.rewrite_rule(ths([t])))
        })
      } else {
        @tactics.all_tac
      },
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          @tactics.first_assum(t => @tactics.accept_tac(t)),
          @int.asm_arith_tac,
        ]),
      ),
    ])
  }
  [seq([step, @int.asm_arith_tac]), room, room, room, run(false), run(true)]
}

///|
fn sd_build_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let body = sd_build_count(f)
    .then_(sd_build_range(f))
    .then_(sd_build_mark(f))
    .then_(sd_build_decide(f))
    .then_(sd_build_sort(f))
  ctx.finish(f, body)
}
