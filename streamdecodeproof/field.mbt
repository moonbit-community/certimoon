// The field reader claims a fresh byte only when the reservoir is
// empty. An exit preserves the partial value exactly on starvation.

///|
let sd_fargs : Array[String] = ["p", "src", "off", "len", "need"]

///|
let sd_finitial : Array[String] = ["used0", "hold0", "bits0", "acc0", "got0"]

///|
let sd_fbase = "word_add(\{word("src")},\{word("off")})"

///|
let sd_fread_target = "sd_fread(val(\{word("need")}),\{word("need")},\{word("len")},(input : \{bs}),\{sd_finitial.map(word).join(",")})"

///|
fn sd_fparts(xs : Array[String]) -> Array[String] {
  let offsets = [0, 48, 52, 64, 68]
  ["pts(val(\{sd_fbase}),(input : \{bs}))"] +
  xs.mapi((i, x) => {
    "pts(val(\{word("p")})+\{offsets[i]},serialise_i32(\{word(x)}))"
  })
}

///|
fn sd_fmem(xs : Array[String]) -> String {
  region(sd_fparts(xs))
}

///|
fn sd_field_contract() -> Contract {
  let mut pair = sd_fread_target
  let fields = Array::makei(5, i => {
    let x = if i == 4 { pair } else { "FST(\{pair})" }
    pair = "SND(\{pair})"
    x
  })
  let short = "word_ugt(need,\{fields[4]})"
  let ret = "if \{short} { word(4294967295) } else { \{fields[3]} }"
  for i in [3, 4] {
    fields[i] = "if \{short} { \{fields[i]} } else { word(0) }"
  }
  exact_contract(
    1,
    sd_fargs + sd_finitial,
    ["input : " + bs],
    sd_fargs,
    [ret],
    sd_fmem(sd_finitial),
    sd_fmem(fields),
    req="val(used0) <= val(len) && val(len) == LENGTH(input) && val(\{sd_fbase})+LENGTH(input) <= 4294967296",
  )
}

///|
fn sd_fstep(
  k : String,
  u : String,
  r : String,
  w : String,
  g : String,
  a : String,
  t : String,
) -> String {
  let mask = "word_sub(word_jshl(word(1),\{t}),word(1))"
  let acc = "word_or(\{a},word_jshl(word_and(\{r},\{mask}),\{g}))"
  "sd_fread(\{k},need,len,input,\{u},word_jushr(\{r},\{t}),word_sub(\{w},\{t}),\{acc},word_add(\{g},\{t}))"
}

///|
fn sd_field_rules() -> Unit raise {
  let n = word("need")
  let g = word("g")
  let w = word("w")
  let diff = "word_sub(need,g)"
  def(
    "sd_fpart",
    "sd_fpart(\{n},\{g},\{w}) == (if word_ugt(\{diff},w) { w } else { \{diff} })",
  )
  let ty = "Word[32],Word[32],Word[32],Word[32],Word[32]"
  let fn_ty = "(Num,Word[32],Word[32],\{bs},\{ty}) -> (\{ty})"
  let argv = "need,len,input,u,r,w,a,g"
  let finished = "(u,r,w,a,g)"
  let stop = "word_ule(need,g) || (w == word(0) && len == u)"
  let empty = sd_fstep(
    "k", "word_add(u,word(1))", "word_zx(EL(val(u),input))", "word(8)", "g", "a",
    "sd_fpart(need,g,word(8))",
  )
  let more = sd_fstep("k", "u", "r", "w", "g", "a", "sd_fpart(need,g,w)")
  let eqs = "(sd_fread : \{fn_ty})(0,\{argv}) == \{finished} && sd_fread(SUC(k),\{argv}) == " +
    "(if \{stop} { \{finished} } else if w == word(0) { \{empty} } else { \{more} })"
  @logic.record(
    "sd_fread",
    @recursion.new_recursive_definition(@nums.thm("num_RECURSION"))(tm(eqs)),
    kind="definition",
  )
  let all = "∀ k : Num, ∀ need : Word[32], ∀ len : Word[32], ∀ input : \{bs}, ∀ u : Word[32], ∀ r : Word[32], ∀ w : Word[32], ∀ a : Word[32], ∀ g : Word[32], "
  let _ = lemma(
    "sd_fread_stop",
    all + "\{stop} → sd_fread(k,\{argv}) == \{finished}",
    seq([@nums.induct_tac, gen, @tactics.disch_tac, arw([thm("sd_fread")])]),
  )
  let _ = lemma(
    "sd_fread_more",
    all +
    "0 < k && !word_ule(need,g) && !(w == word(0) && len == u) → sd_fread(k,\{argv}) == " +
    "(if w == word(0) { \{empty.replace_all(old="sd_fread(k,",new="sd_fread(k-1,")} } else { \{more.replace_all(old="sd_fread(k,",new="sd_fread(k-1,")} })",
    seq([
      @nums.induct_tac,
      rw([arith("!(0 < 0)"), @arith.thm("SUC_SUB1")]),
      strip,
      arw([thm("sd_fread")]),
    ]),
  )
  let _ = lemma(
    "sd_fpart_progress",
    "∀ need : Word[32], ∀ g : Word[32], ∀ w : Word[32], val(g) < val(need) && !(w == word(0)) → val(g) < val(word_add(g,sd_fpart(need,g,w))) && val(word_add(g,sd_fpart(need,g,w))) <= val(need)",
    seq([
      gen,
      rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]),
      strip,
      @logic.have("val(\{g}) <= val(\{n})", @int.asm_arith_tac),
      @tactics.mp_tac(@bool.ispec(tm(n), @words.thm("VAL_BOUND"))),
      @tactics.mp_tac(at("val_add_nowrap", [g, "sd_fpart(\{n},\{g},\{w})"])),
      @simp.asm_simp_tac(
        ths([
          @words.thm("DIMINDEX_32"),
          thm("sd_fpart"),
          thm("val_ugt"),
          thm("val_sub_nowrap"),
        ]),
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @class.cond_cases_tac,
      @simp.asm_simp_tac(ths([thm("val_sub_nowrap")])),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_finv(condition : String, stage~ : Int32 = 0) -> String {
  let take = "sd_fpart(need,g,w)"
  let fixed = condition == "bound"
  let count = if fixed { "(rank : Num)" } else { "k" }
  let binder = if fixed { "" } else { "∃ k : Num, (\{condition}) && " }
  let step = sd_fstep("\{count}-1", "u", "r", "w", "g", "a", take)
  let (t, more) = match stage {
    3 => ("t", "\{sd_fread_target} == (u,r,w,a,g)")
    0 =>
      (
        "t",
        "\{binder}val(need) <= val(g)+\{count} && sd_fread(\{count},need,len,input,u,r,w,a,g) == \{sd_fread_target}",
      )
    _ =>
      (
        if stage == 1 {
          "t"
        } else {
          take
        },
        "\{binder}val(need) <= val(g)+\{count} && val(g) < val(need) && !(w == word(0)) && \{step} == \{sd_fread_target}",
      )
  }
  let regs = ["p", sd_fbase, "off", "len", "need", "w", "g", "u", "r", t, "a"]
  let names = ["u", "r", "w", "a", "g"] + (if stage == 2 { [] } else { ["t"] })
  let vars = names.map(v => "∃ \{v} : Word[32], ").join("")
  let mem = sd_fparts(sd_finitial).rev_fold(init="(fp : \{rty})(gs,ms)", (
    fr,
    pt,
  ) => "star(\{pt},\{fr})")
  state_lambda +
  "vs == NIL && (\{vars}lc == \{values(regs)} && val(u) <= val(len) && val(len) == LENGTH((input : \{bs})) && val(\{sd_fbase})+LENGTH(input) <= 4294967296 && (\{more}) && \{mem}(h))"
}

///|
fn sd_field_rank(hold : String) -> @tactics.Tactic raise {
  let vs = ["u", hold, "w", "a", "g", "t"].map(word)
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
fn sd_field_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let body = tm(f.goal())
  let (vars, triple) = @basics.strip_forall(body)
  let a = parts(triple)
  let code = ops(f)
  let loop_ = code[19]
  assert_eq(@logic.head_name(loop_), "Loop")
  let start = sd_finv("k < val(need)+1")
  let entry = sd_finv("bound")
  let back = sd_finv("k < (rank : Num)")
  let leave = sd_finv("true", stage=3)
  let afters = [1, 2].map(s => sd_finv("bound", stage=s))
  let pre = scalar_piece(
    "field_enter",
    body,
    a[5],
    code[:19].to_owned(),
    tm(start),
    vcs=[seq([sd_witness(["val(\{word("need")})"]), rw([]), @int.arith_tac])],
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
    "field_iteration",
    loop_goal,
    tm(entry),
    inner,
    tm(leave),
    afters~,
    vcs=sd_field_vcs(),
  )
  let repeated = run.ranked(
    "sd_field_loop",
    "rank",
    "val(\{word("need")})",
    start,
    sd_field_rank("r'"),
    sd_field_rank("r"),
  )
  let post = scalar_piece(
    "field_exit",
    body,
    tm(leave),
    code[20:].to_owned(),
    a[7],
  )
  ctx.finish(f, pre.then_(repeated).then_(post))
}

///|
fn sd_field_vcs() -> Array[@tactics.Tactic] raise {
  let n = word("need")
  let g = word("g")
  let u = word("u")
  let len = word("len")
  let k = "(rank : Num)"
  let input = "(input : \{bs})"
  let args = [k, n, len, input, u, word("r"), word("w"), word("a"), g]
  let done_ = seq([
    @tactics.mp_tac(at("sd_fread_stop", args)),
    @logic.subst_vars(),
    arw([]),
  ])
  let lt = seq([
    @tactics.undisch_tac(tm("!(\{len} == \{u})")),
    rw([@equal.gsym(@words.thm("VAL_EQ"))]),
    @int.asm_arith_tac,
  ])
  let advance = seq([
    @logic.have(
      "val(\{g}) < val(\{n})",
      seq([
        @tactics.undisch_tac(tm("!word_ule(\{n},\{g})")),
        rw([thm("val_ule")]),
        @int.arith_tac,
      ]),
    ),
    @logic.have("0 < \{k}", @int.asm_arith_tac),
    @tactics.mp_tac(at("sd_fread_more", args)),
    @logic.subst_vars(),
    arw([]),
    @tactics.disch_tac,
    arw([]),
  ])
  let refill = seq([
    @logic.have(
      "val(word_add(\{u},word(1))) <= LENGTH(\{input})",
      seq([
        @logic.have("val(\{u}) < LENGTH(\{input})", lt),
        @tactics.mp_tac(@bool.ispec(tm(len), @words.thm("VAL_BOUND"))),
        @tactics.mp_tac(at("val_add_nowrap", [u, word("word(1)")])),
        rw([@words.thm("VAL_WORD_1"), @words.thm("DIMINDEX_32")]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @int.asm_arith_tac,
      ]),
    ),
    @tactics.conv_tac(@words.word_reduce_conv),
    advance,
  ])
  let part = seq([arw([]), arw([thm("sd_fpart")])])
  let back = seq([
    sd_witness(["(rank : Num)-1"]),
    sd_fact("sd_fpart_progress", [n, word("g''"), word("w''")], arw([])),
    arw([]),
    @int.asm_arith_tac,
  ])
  [done_, done_, lt, refill, advance, part, part, back]
}
