// One emission updates the output slice and ring with the very same
// byte. The read precedes both stores, even when distance is 32768.

///|
let sd_emit_regs : Array[String] = ["p", "dst", "off", "pos", "d", "lit", "n"]

///|
let sd_ring_base = "word_add(\{word("p")},word(8192))"

///|
let sd_emit_target = "sd_emit_run(val(\{word("n")}),\{word("off")},\{word("pos")},\{word("d")},\{word("lit")},(ring : \{bs}),(buf : \{bs}))"

///|
fn sd_emit_mem(rs : String, ys : String) -> String {
  region(["pts(val(\{sd_ring_base}),\{rs})", "pts(val(\{word("dst")}),\{ys})"])
}

///|
fn sd_emit_limits(
  rs : String,
  ys : String,
  i : String,
  j : String,
  k : String,
) -> String {
  "0 < val(\{k}) && val(\{j}) < 32768 && LENGTH(\{rs}) == 32768 && " +
  "val(\{sd_ring_base})+32768 <= 4294967296 && val(\{word("dst")})+LENGTH(\{ys}) <= 4294967296 && val(\{i})+val(\{k}) <= LENGTH(\{ys})"
}

///|
fn sd_emit_contract() -> Contract {
  exact_contract(
    6,
    sd_emit_regs,
    ["ring : " + bs, "buf : " + bs],
    sd_emit_regs,
    [],
    sd_emit_mem("(ring : \{bs})", "(buf : \{bs})"),
    sd_emit_mem("FST(\{sd_emit_target})", "SND(\{sd_emit_target})"),
    req=sd_emit_limits("ring", "buf", "off", "pos", "n"),
  )
}

///|
fn sd_emit_rules() -> Unit raise {
  sd_rank_safety()
  let frame = region(["pts(val(\{word("base")}), (ring : \{bs}))"])
  let st = normal(
    at("st_store_byte_at", [
      "(al : Num)",
      "(v : List[Value])",
      "(lc : List[Value])",
      word("dst"),
      "(ys : \{bs})",
      word("i"),
      frame,
      word("x"),
    ]),
  )
  let focus = @equal.once_depth_conv(@logic.focus_region(1))
  let rotated = @equal.conv_rule(
    @equal.rand_conv(
      @equal.thenc(@equal.rator_conv(focus), @equal.rand_conv(focus)),
    ),
    st,
  )
  @logic.record(
    "sd_emit_store",
    @bool.gen_all(@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(rotated)),
  )
  let _ = lemma(
    "sd_mod_window",
    "∀ x : Word[32], val(word_and(x,word(32767))) < 32768",
    seq([
      gen,
      @tactics.mp_tac(at("val_low_mask", [word("x"), "15"])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.disch_tac,
      arw([]),
      rw([@arith.thm("MOD_LT_EQ")]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_emit_decrement",
    "∀ k : Word[32], 0 < val(k) → val(word_sub(k,word(1))) == val(k)-1 && ((word_sub(k,word(1)) == word(0)) == (val(k) == 1))",
    seq([
      strip,
      @simp.asm_simp_tac(
        ths([
          @equal.gsym(@words.thm("VAL_EQ")),
          thm("val_sub_nowrap"),
          @words.thm("VAL_WORD_1"),
          @words.thm("VAL_WORD_0"),
          arith("∀ n : Num, 0 < n → 1 <= n"),
        ]),
      ),
      @int.asm_arith_tac,
    ]),
  )
  def(
    "sd_emit_byte",
    "sd_emit_byte((rs : \{bs}),\{word("j")},\{word("d")},\{word("x")}) == " +
    "(if d == word(0) { x } else { word_zx(EL(val(word_and(word_sub(j,d),word(32767))),rs)) })",
  )
  let byte = "sd_emit_byte(rs,j,d,x)"
  let ring = "list_update(rs,val(j),word_zx(\{byte}))"
  let buf = "list_update(ys,val(i),word_zx(\{byte}))"
  let pos = "word_and(word_add(j,word(1)),word(32767))"
  let more = "word_add(i,word(1)),\{pos},d,\{byte},\{ring},\{buf}"
  let ty = "(Num,Word[32],Word[32],Word[32],Word[32],\{bs},\{bs}) -> (\{bs},\{bs})"
  let eqs = "(sd_emit_run : \{ty})(0,i,j,d,x,rs,ys) == (rs,ys) && " +
    "sd_emit_run(SUC(k),i,j,d,x,rs,ys) == sd_emit_run(k,\{more})"
  @logic.record(
    "sd_emit_run",
    @recursion.new_recursive_definition(@nums.thm("num_RECURSION"))(tm(eqs)),
    kind="definition",
  )
  let _ = lemma(
    "sd_emit_unroll",
    "∀ k : Num, ∀ i : Word[32], ∀ j : Word[32], ∀ d : Word[32], ∀ x : Word[32], ∀ rs : \{bs}, ∀ ys : \{bs}, " +
    "0 < k → sd_emit_run(k,i,j,d,x,rs,ys) == sd_emit_run(k-1,\{more})",
    seq([
      @nums.induct_tac,
      rw([thm("sd_emit_run"), @arith.thm("SUC_SUB1"), arith("!(0 < 0)")]),
    ]),
  )
}

///|
fn sd_emit_inv(rank : String, picked~ : Bool = false) -> String {
  let base = sd_ring_base
  let next = if picked { "sd_emit_byte(rs,j,d,x)" } else { "x" }
  let loc = values([base, "word_add(dst,i)", "off", "j", "d", next, "k"])
  state_lambda +
  "vs == NIL && (∃ rs : \{bs}, ∃ ys : \{bs}, ∃ i : Word[32], ∃ j : Word[32], ∃ x : Word[32], ∃ k : Word[32], " +
  "lc == \{loc} && (\{rank}) && \{sd_emit_limits("rs","ys","i","j","k")} && " +
  "sd_emit_run(val(k),i,j,d,x,rs,ys) == \{sd_emit_target} && star(pts(val(\{base}),rs),star(pts(val(\{word("dst")}),ys),(fp : \{rty})(gs,ms)),h))"
}

///|
fn sd_emit_rank() -> @tactics.Tactic raise {
  let items = [
    "(rs : \{bs})",
    "(ys : \{bs})",
    word("i"),
    word("j"),
    word("x"),
    word("k"),
  ]
  seq([
    strip,
    arw([]),
    sd_witness(["val(\{word("k")})"]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([@int.asm_arith_tac, seq([sd_witness(items), arw([])])]),
    ),
  ])
}

///|
fn sd_emit_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let body = tm(f.goal())
  let (vars, triple) = @basics.strip_forall(body)
  let a = parts(triple)
  let code = ops(f)
  let loop_ = code.last().unwrap()
  assert_eq(@logic.head_name(loop_), "Loop")
  let at_start = sd_emit_inv("val(k) < val(n)+1")
  let before = sd_emit_inv("val(k) == (r : Num)")
  let back = sd_emit_inv("val(k) < (r : Num)")
  let after = sd_emit_inv("val(k) == (r : Num)", picked=true)
  let sub = @words.word_rule(
    tm("word_sub((p : Word[32]),(z : Word[32])) == word_add(p,word_neg(z))"),
  )
  let fixed = @equal.conv_rule(
    @words.word_reduce_conv,
    @bool.spec(tm(word("word(4294959104)")), @bool.gen(tm(word("z")), sub)),
  )
  let pre = scalar_piece(
    "emit_enter",
    body,
    a[5],
    code[:code.length() - 1].to_owned(),
    tm(at_start),
    vcs=[
      seq([
        sd_witness(["(ring : \{bs})", "(buf : \{bs})", word("off")]),
        arw([fixed]),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let more = @basics.list_mk_icomb("CONS", @list.List([tm(back), a[8]]))
  let loop_goal = @bool.list_mk_forall(
    vars,
    @bool.mk_forall(
      tm("(r : Num)"),
      @kernel.mk_comb(@kernel.rator(triple), more),
    ),
  )
  let inner = @basics.dest_list(@kernel.rand(loop_)).to_array()
  let run = scalar_piece(
    "emit_iteration",
    loop_goal,
    tm(before),
    inner,
    a[7],
    afters=[after],
    extra_rules=["sd_emit_store"],
    vcs=sd_emit_vcs(),
  )
  let repeated = run.ranked(
    "sd_emit_loop",
    "r",
    "val(\{word("n")})",
    at_start,
    sd_emit_rank(),
    sd_emit_rank(),
  )
  ctx.finish(f, pre.then_(repeated))
}

///|
fn sd_emit_vcs() -> Array[@tactics.Tactic] raise {
  let pick = seq([
    sd_witness(["(rs : \{bs})", "(ys : \{bs})", word("i"), word("x")]),
    @logic.subst_vars(),
    arw([thm("sd_emit_byte")]),
  ])
  let rs = "(rs' : \{bs})"
  let ys = "(ys' : \{bs})"
  let i = word("i'")
  let j = word("j'")
  let x = word("x'")
  let k = word("k'")
  let d = word("d")
  let val_k = "val(\{k})"
  let byte = "(word_zx(sd_emit_byte(\{rs},\{j},\{d},\{x})) : Word[8])"
  let ring = "list_update(\{rs},val(\{j}),\{byte})"
  let dst = "list_update(\{ys},val(\{i}),\{byte})"
  let inc = "word_add(\{i},word(1))"
  let pos = "word_and(word_add(\{j},word(1)),word(32767))"
  let take = @tactics.mp_tac(at("sd_emit_unroll", [val_k, i, j, d, x, rs, ys]))
  let sub = sd_fact("sd_emit_decrement", [k], arw([]))
  let retry = seq([
    @logic.subst_only("r"),
    sd_witness([ring, dst, inc]),
    sub,
    @logic.have(
      "!(\{val_k} == 1)",
      seq([@tactics.mp_tac(at("sd_emit_decrement", [k])), arw([])]),
    ),
    @logic.have(
      "val(\{inc}) == val(\{i})+1",
      seq([
        @tactics.mp_tac(at("val_add_nowrap", [i, word("word(1)")])),
        rw([@words.thm("VAL_WORD_1")]),
        @int.asm_arith_tac,
      ]),
    ),
    @logic.have(
      "sd_emit_run(\{val_k}-1,\{inc},\{pos},\{d},sd_emit_byte(\{rs},\{j},\{d},\{x}),\{ring},\{dst}) == \{sd_emit_target}",
      seq([take, arw([]), @tactics.disch_tac, arw([])]),
    ),
    arw([
      thm("sd_mod_window"),
      thm("length_list_update"),
      @words.thm("WORD_ADD_ASSOC"),
    ]),
    @int.asm_arith_tac,
  ])
  let done_ = seq([
    @logic.subst_only("r"),
    @logic.have(
      "\{val_k}-1 == 0",
      seq([
        @tactics.mp_tac(at("sd_emit_decrement", [k])),
        arw([@words.thm("VAL_WORD_0")]),
        @int.asm_arith_tac,
      ]),
    ),
    take,
    arw([]),
    rw([thm("sd_emit_run")]),
    @tactics.disch_tac,
    arw([@pair.thm("FST"), @pair.thm("SND")]),
  ])
  [rw([thm("sd_mod_window")]), pick, pick, @int.asm_arith_tac, retry, done_]
}
