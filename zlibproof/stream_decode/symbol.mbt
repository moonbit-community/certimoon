// Partial Huffman search. Row zero supplies the search limit. At an
// occupied code, check the absolute rank before touching the u16 array.

///|
let sd_hparams : Array[String] = ["p", "src", "off", "len", "tab", "cap"]

///|
let sd_hinitial : Array[String] = ["used0", "hold0", "bits0", "code0", "depth0"]

///|
let sd_hbase = "word_add(\{word("p")},\{word("tab")})"

///|
let sd_hbad = "word(4294967294)"

///|
let sd_hshort = "word(4294967295)"

///|
let sd_hgoal = "sd_search(15-val(\{word("depth0")}),\{word("len")},(input : \{bs}),(rows : \{bs}),\{word("cap")},\{sd_hinitial.map(word).join(",")})"

///|
fn sd_hparts(xs : Array[String]) -> Array[String] {
  let offsets = [0, 48, 52, 72, 76]
  [
    "pts(val(\{sd_hbase}),(rows : \{bs}))",
    "pts(val(\{sd_fbase}),(input : \{bs}))",
  ] +
  xs.mapi((i, x) => {
    "pts(val(\{word("p")})+\{offsets[i]},serialise_i32(\{word(x)}))"
  })
}

///|
fn sd_hbounds(u : String) -> String {
  "val(\{u}) <= val(len) && val(len) == LENGTH((input : \{bs})) && val(\{sd_fbase})+LENGTH(input) <= 4294967296 && " +
  "val(\{sd_hbase})+LENGTH((rows : \{bs})) <= 4294967296 && 192+2*val(cap) <= LENGTH(rows)"
}

///|
fn sd_symbol_contract() -> Contract {
  let mut pair = sd_hgoal
  let fields = Array::makei(5, _ => {
    let x = "FST(\{pair})"
    pair = "SND(\{pair})"
    x
  })
  for i in [3, 4] {
    fields[i] = "if \{pair} == \{sd_hshort} { \{fields[i]} } else { word(0) }"
  }
  exact_contract(
    2,
    sd_hparams + sd_hinitial,
    ["input : " + bs, "rows : " + bs],
    sd_hparams,
    [pair],
    region(sd_hparts(sd_hinitial)),
    region(sd_hparts(fields)),
    req="val(depth0) < 15 && \{sd_hbounds("used0")}",
  )
}

///|
fn sd_symbol_views() -> Unit raise {
  let v = "(v : List[Value])"
  let l = "(l : List[Value])"
  let p = word("p")
  let xs = "(xs : \{bs})"
  let al = "(al : Num)"
  let first = at("sd_table_load32", [
    v,
    l,
    p,
    word("word(0)"),
    xs,
    al,
    "0",
    "(fp : \{rty})",
  ])
  @logic.record(
    "sd_table_first",
    @bool.gen_all(
      @simp.rewrite_rule(
        ths([
          @words.thm("WORD_ADD_0"),
          @words.thm("VAL_WORD_0"),
          @arith.thm("ADD_CLAUSES"),
        ]),
      )(first),
    ),
  )
  let frame = region(["pts(val(\{word("base")}),(rows : \{bs}))"])
  let read = normal(
    @kernel.inst_rule(
      @list.List([(tm(frame), tm("(fp : \{rty})"))]),
      @bool.spec_all(thm("st_load_byte_at")),
    ),
  )
  let focus = @equal.once_depth_conv(@logic.focus_region(1))
  let rotated = @equal.conv_rule(
    @equal.rand_conv(
      @equal.thenc(@equal.rator_conv(focus), @equal.rand_conv(focus)),
    ),
    read,
  )
  @logic.record(
    "sd_symbol_load",
    @bool.gen_all(@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(rotated)),
  )
  for shift in [1, 2] {
    let _ = lemma(
      "sd_stride_\{shift}",
      "∀ i : Word[32], val(word_jshl(i,word(\{shift}))) <= \{1<<shift}*val(i)",
      seq([
        gen,
        @tactics.mp_tac(at("val_jshl", [word("i"), word("word(\{shift})")])),
        @tactics.conv_tac(@words.word_reduce_conv),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        rw([]),
        @tactics.disch_tac,
        arw([@arith.thm("MOD_LE")]),
      ]),
    )
  }
}

///|
fn sd_hbit(
  u : String,
  r : String,
  w : String,
  a : String,
  g : String,
) -> Array[String] {
  [
    u,
    "word_jushr(\{r},word(1))",
    "word_sub(\{w},word(1))",
    "word_add(word_and(\{r},word(1)),word_jshl(\{a},word(1)))",
    "word_add(\{g},word(1))",
  ]
}

///|
fn sd_hstep(k : String, u : String, r : String, w : String) -> String {
  let next = sd_hbit(u, r, w, "a", "g").join(",")
  "sd_lookup(rows,cap,\{next},sd_search(\{k},len,input,rows,cap,\{next}))"
}

///|
fn sd_symbol_rules() -> Unit raise {
  sd_symbol_views()
  let rows = "(rows : \{bs})"
  let cap = word("cap")
  let v = ["u", "r", "w", "a", "g"]
  let fields = v.map(word).join(",")
  let ty = "Word[32],Word[32],Word[32],Word[32],Word[32],Word[32]"
  let offset = "val(word_jshl(\{word("g")},word(2)))"
  let count = "word(sd_at(\{rows},\{offset}+0))"
  let base = "word(sd_at(\{rows},\{offset}+64))"
  let start = "word(sd_at(\{rows},\{offset}+128))"
  let delta = "word_sub(\{word("a")},\{base})"
  let rank = "word_add(\{delta},\{start})"
  let symbol = "word(le_bits(rows,8*(val(word_jshl(\{rank},word(1)))+192),16))"
  def(
    "sd_lookup",
    "sd_lookup(\{rows},\{cap},\{fields},(rest : (\{ty}))) == " +
    "(if word_ult(\{delta},\{count}) { if word_uge(\{rank},cap) { (u,r,w,a,g,\{sd_hbad}) } else { (u,r,w,a,g,\{symbol}) } } else { rest })",
  )
  let input = "len,input,rows,cap,u,r,w,a,g"
  let args = "Word[32],\{bs},\{bs},Word[32],Word[32],Word[32],Word[32],Word[32],Word[32]"
  let bad = "(u,r,w,a,g,\{sd_hbad})"
  let short = "(u,r,w,a,g,\{sd_hshort})"
  let top = "word_uge(g,word(sd_at(rows,0)))"
  let fresh = sd_hstep(
    "k", "word_add(u,word(1))", "word_zx(EL(val(u),input))", "word(8)",
  )
  let held = sd_hstep("k", "u", "r", "w")
  let eqs = "(sd_search : (Num,\{args}) -> (\{ty}))(0,\{input}) == \{bad} && sd_search(SUC(k),\{input}) == " +
    "(if \{top} { \{bad} } else if w == word(0) { if len == u { \{short} } else { \{fresh} } } else { \{held} })"
  @logic.record(
    "sd_search",
    @recursion.new_recursive_definition(@nums.thm("num_RECURSION"))(tm(eqs)),
    kind="definition",
  )
  let all = "∀ k : Num, ∀ len : Word[32], ∀ input : \{bs}, ∀ rows : \{bs}, ∀ cap : Word[32], " +
    v.map(x => "∀ \{x} : Word[32], ").join("")
  let _ = lemma(
    "sd_search_more",
    all +
    "0 < k → sd_search(k,\{input}) == " +
    "(if \{top} { \{bad} } else if w == word(0) { if len == u { \{short} } else { \{fresh.replace_all(old="sd_search(k,",new="sd_search(k-1,")} } } else { \{held.replace_all(old="sd_search(k,",new="sd_search(k-1,")} })",
    seq([
      @nums.induct_tac,
      rw([thm("sd_search"), @arith.thm("SUC_SUB1"), arith("!(0 < 0)")]),
    ]),
  )
}

///|
priv enum SearchPoint {
  Head(String)
  Enter
  Refill
  Ready
  Miss
  Exit
  Save
}

///|
fn sd_hinv(point : SearchPoint) -> String {
  let out = point is Exit || point is Save
  let mark = if out { "result" } else { sd_hbad }
  let keep = (s : String) => {
    if point is Save {
      "if result == \{sd_hshort} { \{s} } else { word(0) }"
    } else {
      s
    }
  }
  let regs = [
    "p",
    sd_fbase,
    "off",
    "len",
    sd_hbase,
    "cap",
    keep("g"),
    "u",
    "r",
    "w",
    keep("a"),
    mark,
    "j",
    "b",
  ]
  let names = ["u", "r", "w", "a", "g", "j", "b"] +
    (if out { ["result"] } else { [] })
  let vars = names.map(v => "∃ \{v} : Word[32], ").join("")
  let image = if point is Save {
    ["u", "r", "w", "code0", "depth0"]
  } else {
    sd_hinitial
  }
  let mem = sd_hparts(image).rev_fold(init="(fp : \{rty})(gs,ms)", (fr, pt) => {
    "star(\{pt},\{fr})"
  })
  let live = "len,input,rows,cap,u,r,w,a,g"
  let rank = "(rank : Num)"
  let measure = "val(g) < 15 && val(g)+\{rank} == 15"
  let here = "sd_search(\{rank},\{live}) == \{sd_hgoal}"
  let fact = match point {
    Head(test_) =>
      "∃ k : Num, (\{test_}) && val(g) < 15 && val(g)+k == 15 && sd_search(k,\{live}) == \{sd_hgoal}"
    Enter => "\{measure} && \{here}"
    Refill =>
      "\{measure} && !word_uge(g,word(sd_at(rows,0))) && w == word(0) && !(len == u) && \{here.replace_all(old=",w,a,g",new=",word(0),a,g")}"
    Ready => "\{measure} && \{sd_hstep("rank-1","u","r","w")} == \{sd_hgoal}"
    Miss =>
      "0 < \{rank} && val(g)+(rank-1) == 15 && sd_search(rank-1,\{live}) == \{sd_hgoal}"
    Exit | Save => "\{sd_hgoal} == (u,r,w,a,g,result)"
  }
  state_lambda +
  "vs == NIL && (\{vars}lc == \{values(regs)} && \{sd_hbounds("u")} && (\{fact}) && \{mem}(h))"
}

///|
fn sd_symbol_rank(hold : String) -> @tactics.Tactic raise {
  let vs = ["u", hold, "w", "a", "g", "j", "b"].map(word)
  seq([
    strip,
    arw([]),
    sd_witness(["(k : Num)"]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([sd_witness(vs), arw([]), @int.asm_arith_tac]),
      ]),
    ),
  ])
}

///|
fn sd_symbol_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let body = tm(f.goal())
  let (vars, triple) = @basics.strip_forall(body)
  let a = parts(triple)
  let code = ops(f)
  let loop_ = code[25]
  assert_eq(@logic.head_name(loop_), "Loop")
  let start = sd_hinv(Head("k < 15+1"))
  let back = sd_hinv(Head("k < (rank : Num)"))
  let leave = sd_hinv(Exit)
  let pre = scalar_piece(
    "symbol_enter",
    body,
    a[5],
    code[:25].to_owned(),
    tm(start),
    vcs=[
      seq([
        sd_witness(["15-val(\{word("depth0")})"]),
        rw([]),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let more = @basics.list_mk_icomb("CONS", @list.List([tm(back), a[8]]))
  let loop_goal = @bool.list_mk_forall(
    vars,
    @bool.mk_forall(
      tm("(rank : Num)"),
      @kernel.mk_comb(@kernel.rator(triple), more),
    ),
  )
  let inner = @basics.dest_list(@kernel.rand(loop_)).to_array()
  let run = scalar_piece(
    "symbol_iteration",
    loop_goal,
    tm(sd_hinv(Enter)),
    inner,
    tm(leave),
    afters=[sd_hinv(Ready), sd_hinv(Refill), sd_hinv(Miss)],
    vcs=sd_symbol_vcs(),
    extra_rules=[
      "sd_table_first", "sd_table_load32", "sd_table_load16", "sd_symbol_load",
    ],
  )
  let repeated = run.ranked(
    "sd_symbol_loop",
    "rank",
    "15",
    start,
    sd_symbol_rank("r'"),
    sd_symbol_rank("r"),
  )
  let saved = tm(sd_hinv(Save))
  assert_eq(@logic.head_name(code[38]), "If")
  let post = scalar_piece(
    "symbol_result",
    body,
    tm(leave),
    code[26:39].to_owned(),
    saved,
    vcs=[seq([sd_witness([word("a"), word("g")]), @tactics.refl_tac])],
  ).then_(scalar_piece("symbol_exit", body, saved, code[39:].to_owned(), a[7]))
  ctx.finish(f, pre.then_(repeated).then_(post))
}

///|
fn sd_symbol_vcs() -> Array[@tactics.Tactic] raise {
  let rank = "(rank : Num)"
  let len = word("len")
  let input = "(input : \{bs})"
  let u = word("u'")
  let g = word("g'")
  let xs = [rank, len, input, "(rows : \{bs})", word("cap")]
  let regs = ["u", "r", "w", "a", "g"].map(word)
  let fresh = [u, word("r'"), word("word(0)"), word("a'"), g]
  let unroll = (args : Array[String]) => {
    seq([
      @logic.have("0 < \{rank}", @int.asm_arith_tac),
      @tactics.mp_tac(at("sd_search_more", xs + args)),
      @logic.subst_vars(),
      arw([]),
      @tactics.disch_tac,
      arw([]),
    ])
  }
  let start = unroll(regs)
  let read = seq([
    @tactics.undisch_tac(tm("!(\{len} == \{u})")),
    rw([@equal.gsym(@words.thm("VAL_EQ"))]),
    @int.asm_arith_tac,
  ])
  let refill = seq([
    @logic.have("val(\{u}) < val(\{len})", read),
    sd_fact("val_add_one", [u, len], arw([])),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([@int.asm_arith_tac, unroll(fresh)]),
    ),
  ])
  let inc = "word_add(\{g},word(1))"
  let bump = sd_fact("val_add_small", [g, "1"], @int.asm_arith_tac)
  let row = seq([
    bump,
    @tactics.mp_tac(at("sd_stride_2", [inc])),
    @int.asm_arith_tac,
  ])
  let lookup = @tactics.first_x_assum(t => {
    let c = @kernel.concl(t)
    if @basics.is_eq(c) && @logic.head_name(@equal.lhs(c)) == "sd_lookup" {
      @tactics.mp_tac(@simp.pure_rewrite_rule(ths([thm("sd_lookup")]))(t))
    } else {
      @tactics.no_tac
    }
  })
  let hit = seq([lookup, arw([]), @tactics.disch_tac, arw([])])
  let in_range = seq([
    @tactics.first_assum(t => {
      let c = @kernel.concl(t)
      if @basics.is_neg(c) && @logic.head_name(@kernel.rand(c)) == "word_uge" {
        let index = parts(@kernel.rand(c))[0]
        @tactics.mp_tac(@bool.ispec(index, thm("sd_stride_1")))
      } else {
        @tactics.no_tac
      }
    }),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("val_uge")]))),
    @int.asm_arith_tac,
  ])
  let miss = seq([
    bump,
    lookup,
    arw([]),
    @tactics.disch_tac,
    arw([]),
    @int.asm_arith_tac,
  ])
  let limit = @tactics.rule_assum_tac(
    @simp.rewrite_rule(
      ths([
        thm("val_ult"),
        @tactics.prove(
          tm("val((word(15) : Word[32])) == 15"),
          @tactics.conv_tac(@words.word_reduce_conv),
        ),
      ]),
    ),
  )
  let back = seq([limit, sd_witness(["\{rank}-1"]), arw([]), @int.asm_arith_tac])
  let done_ = seq([
    limit,
    @logic.have("\{rank}-1 == 0", @int.asm_arith_tac),
    @tactics.first_x_assum(t => {
      let c = @kernel.concl(t)
      if @basics.is_eq(c) &&
        @logic.head_name(@equal.lhs(c)) == "sd_search" &&
        @basics.aconv(parts(@equal.lhs(c))[0], tm("\{rank}-1")) {
        @tactics.mp_tac(t)
      } else {
        @tactics.no_tac
      }
    }),
    arw([thm("sd_search")]),
    @tactics.disch_tac,
    arw([]),
  ])
  [
    @int.asm_arith_tac,
    start,
    start,
    seq([@logic.subst_vars(), arw([])]),
    read,
    refill,
    start,
    row,
    row,
    row,
    hit,
    in_range,
    hit,
    miss,
    back,
    done_,
  ]
}
