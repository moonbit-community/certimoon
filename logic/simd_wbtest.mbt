///|
fn simd_specs() -> @kernel.Term raise {
  tm("∀ n : Num, specs_ok(n,(G : \{specs_ty}),(fs : List[Cl]),(tabs : List[(Tab_t,List[V_ref])]),(inst : Inst))")
}

///|
test "SIMD framed store and load preserve a vector through a local" {
  load()
  let mem = (data : String) => bulk_region + "star(pts(val(k)+7,\{data}),fp(gs,ms))"
  let op = "[EConstNum(ConstInt32(k)),EConstVec(ConstVec128(x)),Local_tee(0),Store_vec(Store_128,0,7),EConstNum(ConstInt32(k)),Load_vec(Load_128,0,7)]"
  let v = "[V_vec(ConstVec128(x))]"
  let pre = "st(NIL,[V_vec(ConstVec128(y))],\{mem("serialise_v128(y)")})"
  let post = "st(\{v},\{v},\{mem("serialise_v128(x)")})"
  let safe = @bool.spec_all(sym_prove(
    "simd_roundtrip",
    "∀ G : \{specs_ty}, \{term_mod}∀ k : Word[32], ∀ x : V128, ∀ y : V128, ∀ fp : \{rty}, sl_triple_g(G,fs,tabs,inst,\{sa_false},\{pre},\{op},\{post},NIL)",
    [],[],rws=[@wasm.thm("serialise_v128_len"),thm("deserialise_serialise_v128")],
  ))
  let ok = simd_specs()
  let term = term_of_bound(@kernel.assume_rule(ok),safe)
  assert_eq(@kernel.rand(@kernel.concl(term)),tm("4"))
  assert_true(@kernel.hyp(@bool.disch(ok,total_g(safe,term))).is_empty())
}

///|
test "two iterations reduce byte lanes and decrease the remaining count" {
  load()
  let x = "mk_v128(word(1))"
  let y = "app_unop_vec_v(I16x8_extadd_pairwise_i8x16_u,\{x})"
  let z = "app_unop_vec_v(I32x4_extadd_pairwise_i16x8_u,\{y})"
  let one = @tactics.prove(
    tm("(word(v128_u32(\{z},0)) : Word[32]) == word(1)"),
    seq([
      @simp.simp_tac(ths([thm("lane_i32x4_extadd_pairwise_i16x8_u"),arith("0 < 4")])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.simp_tac(ths([thm("lane_i16x8_extadd_pairwise_i8x16_u"),arith("0 < 8"),arith("1 < 8")])),
      @tactics.conv_tac(@wasm.compute_conv([])),
    ]),
  )
  let ops = "[Local_get(0),EConstVec(ConstVec128(\{x})),Unop_vec(I16x8_extadd_pairwise_i8x16_u),Unop_vec(I32x4_extadd_pairwise_i16x8_u),Extract_vec(Svi(I32_4),U,0),Binop(T_i32,Binop_i(Sub)),Local_tee(0),Br_if(0)]"
  let pre = count_state(0,"r+1")
  let post = count_state(0,"0")
  let back = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => vs == NIL && lc == \{count_locals(0,"1")} && r == 1 && emp(h)"
  let cases = arith("∀ r : Num, r <= 1 → r == 0 || r == 1")
  let vc = seq([
    @tactics.first_assum(t => @tactics.strip_assume_tac(@drule.match_mp(cases)(t))),
    subst_only("r"),
    @tactics.repeat_tac(@tactics.pop_assum(t => @tactics.mp_tac(t))),
    term_rw([one]),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    @tactics.conv_tac(@words.word_reduce_conv),
    term_rw([]),
  ])
  let body = @bool.undisch(@bool.spec_all(sym_prove(
    "simd_decrement",
    "∀ G : \{specs_ty}, \{term_mod}∀ r : Num, r <= 1 → sl_triple_g(G,fs,tabs,inst,\{sa_false},\{pre},\{ops},\{post},[\{back}])",
    [],[vc,vc],rws=[one],
  )))
  let ok = @kernel.assume_rule(simd_specs())
  let term = count_loop(ok,total_g(body,term_of_bound(ok,body)),0)
  let safe = @bool.spec_all(sym_prove(
    "simd_reduce_loop",
    "∀ G : \{specs_ty}, \{term_mod}sl_triple_g(G,fs,tabs,inst,\{sa_false},\{count_state(0,"2")},[Loop(Tbv(NONE),\{ops})],\{post},NIL)",
    [count_inv(0)],count_vcs().map(t => seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([one]))),t])),rws=[one]+count_rules(),
  ))
  assert_true(@kernel.hyp(@bool.disch(simd_specs(),total_g(safe,term))).is_empty())
  @testkit.check_axioms()
}

///|
test "SIMD splat, vector local and addition return a wrapping i32 lane" {
  load()
  let packed = "v128_pack32((i : Num) => val(x))"
  let value = "v128_bin(I32x4_add,\{packed},\{packed})"
  let doubled = @tactics.prove(
    tm("∀ x : Word[32], v128_u32(\{value},3) == MOD(val(x)+val(x),4294967296)"),
    seq([
      @tactics.gen_tac,
      @tactics.mp_tac(term_at(@words.thm("VAL_BOUND"),["(x : Word[32])"])),
      term_rw([@words.thm("DIMINDEX_32")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.disch_tac,
      @simp.asm_simp_tac(ths([thm("lane_i32x4_add"),thm("v128_pack32_lane"),@arith.thm("MOD_LT"),arith("3 < 4")])),
    ]),
  )
  let ops = "[Splat_vec(Svi(I32_4)),Local_set(0),Local_get(0),Local_get(0),Binop_vec(I32x4_add),Extract_vec(Svi(I32_4),U,3)]"
  let pre = "st([V_num(ConstInt32(x))],[V_vec(ConstVec128(mk_v128(word(0))))],\{count_mem})"
  let post = "st([V_num(ConstInt32(word(MOD(val(x)+val(x),4294967296))))],[V_vec(ConstVec128(\{packed}))],\{count_mem})"
  let safe = @bool.spec_all(sym_prove(
    "simd_double",
    "∀ G : \{specs_ty}, \{term_mod}∀ x : Word[32], sl_triple_g(G,fs,tabs,inst,\{sa_false},\{pre},\{ops},\{post},NIL)",
    [],[],rws=[doubled],
  ))
  let ok = simd_specs()
  let term = term_of_bound(@kernel.assume_rule(ok),safe)
  assert_eq(@kernel.rand(@kernel.concl(term)),tm("6"))
  assert_true(@kernel.hyp(@bool.disch(ok,total_g(safe,term))).is_empty())
  @testkit.check_axioms()
}
