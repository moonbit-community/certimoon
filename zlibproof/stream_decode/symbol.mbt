// Partial Huffman search. Row zero supplies the search limit. At an
// occupied code, check the absolute rank before touching the u16 array.

///|
let sd_hbad = "word(4294967294)"

///|
let sd_hshort = "word(4294967295)"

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
