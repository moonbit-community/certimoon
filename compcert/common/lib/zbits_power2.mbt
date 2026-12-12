// CompCert v3.18, lib/Zbits.v. A singleton list of set bits
// determines both the exponent and the value.

///|
fn prove_z_single_bits() -> Unit raise {
  let _ = lemma("z_one_bits_singleton", (
    #|∀ n : Num, ∀ x : Int, ∀ i : Int,
    #|int_of_num(0) <= x && x < two_power_nat(n) →
    #|z_one_bits(n, x, int_of_num(0)) == CONS(i, NIL) →
    #|  x == two_p(i) && int_of_num(0) <= i && i < int_of_num(n)
  ), seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.disch_then(h => @tactics.disch_then(eq => {
      let simplify = @simp.rewrite_rule(ths([eq, @lists.thm("MEM"), thm("powerserie"), @int.thm("INT_ADD_RID")]))
      let reconstruct = simplify(@drule.match_mp(thm("z_one_bits_powerserie"))(h))
      let bounds = simplify(@bool.specl(@list.List(["(n : Num)", "(x : Int)", "(i : Int)"].map(tm)),
        thm("z_one_bits_range")))
      @tactics.accept_tac(@bool.conj(reconstruct, bounds))
    })),
  ]))
  let bits = thm("z_one_bits")
  let empty = lemma("z_one_bits_zero", (
    #|∀ n : Num, ∀ i : Int, z_one_bits(n, int_of_num(0), i) == NIL
  ), seq([
    @nums.induct_tac, rw([bits]), @tactics.conv_tac(@int.int_reduce_conv), asm_rw([]),
  ]))
  let one = "int_of_num(1)"
  let two = "int_of_num(2)"
  let predecessor = "(x : Int) - \{one}"
  let doubled = @tactics.prove(tm((
    $|∀ x : Int, \{z0} < x → two_p(x) == \{two} * two_p(x - \{one})
  )), seq([
    strip(), @tactics.mp_tac(@bool.spec(tm(predecessor), thm("two_p_S"))),
    rw([@int.thm("INT_SUB_ADD")]), asm_int_arith(),
  ]))
  let constants = int_arith_rule("!(\{two} == \{z0}) && !(\{z0} == \{one})")
  let _ = lemma("z_one_bits_two_p", (
    #|∀ n : Num, ∀ x : Int, ∀ i : Int, int_of_num(0) <= x && x < int_of_num(n) →
    #|  z_one_bits(n, two_p(x), i) == CONS(i + x, NIL)
  ), @tactics.thenl(@nums.induct_tac, @list.List([
    int_arith(),
    @tactics.pop_assum(ih => seq([
      rw([@equal.gsym(@int.thm("INT_OF_NUM_SUC"))]), strip(),
      @tactics.thenl(@class.asm_cases_tac(tm("(x : Int) == \{z0}")), @list.List([
        seq([
          subst_vars(), rw([bits, thm("two_p_num"), @arith.thm("EXP"), @int.thm("INT_ADD_RID")]),
          @tactics.conv_tac(@int.int_reduce_conv), rw([empty]),
        ]),
        seq([
          have("\{z0} < x", asm_int_arith()),
          asm_simp([bits, doubled, @int.thm("INT_DIV_MUL"), @int.thm("INT_REM_MUL"), constants]),
          @tactics.mp_tac(@bool.specl(@list.List([tm(predecessor), tm("(i : Int) + \{one}")]), ih)),
          rw([int_arith_rule("∀ i : Int, ∀ x : Int, i + \{one} + (x - \{one}) == i + x")]),
          @tactics.thenl(@tactics.ants_tac, @list.List([asm_int_arith(), rw([])])),
        ]),
      ])),
    ])),
  ])))
}

///|
/// HOL's Int has no positive constructor. On positive inputs,
/// pos_of_succ_nat recovers the binary digits used by Coq.
fn prove_z_power2() -> Unit raise {
  prove_z_single_bits()
  let ptest = def("p_is_power2", (
    #|(p_is_power2 : (Positive) -> Bool)(XH) == true &&
    #|p_is_power2(XO(p)) == p_is_power2(p) && p_is_power2(XI(p)) == false
  ))
  let plog = def("p_log2", (
    #|(p_log2 : (Positive) -> Int)(XH) == int_of_num(0) &&
    #|p_log2(XO(p)) == p_log2(p) + int_of_num(1) &&
    #|p_log2(XI(p)) == p_log2(p) + int_of_num(1)
  ))
  let positive = "pos_of_succ_nat(num_of_int(x) - 1)"
  let log = def("z_log2", (
    $|∀ x : Int, z_log2(x) == (if \{z0} < x { p_log2(\{positive}) } else { \{z0} })
  ))
  let ztest = def("z_is_power2", (
    $|∀ x : Int, z_is_power2(x) == (if \{z0} < x && p_is_power2(\{positive}) {
    #|  SOME(z_log2(x))
    #|} else { NONE })
  ))
  let positive_induct = thm("positive_induct")
  let plog_pos = @tactics.prove(tm("∀ p : Positive, \{z0} <= p_log2(p)"),
    seq([induct(positive_induct), rw([plog]), asm_int_arith()]))
  let log_pos = lemma("z_log2_nonneg", "∀ x : Int, \{z0} <= z_log2(x)",
    seq([@tactics.gen_tac, rw([log]), @class.cond_cases_tac, rw([plog_pos, @int.thm("INT_LE_REFL")])]))
  let pos = thm("zpos")
  let recovers = @tactics.prove(tm("∀ x : Int, \{z0} < x → zpos(\{positive}) == x"), seq([
    strip(), nonneg("x"),
    rw([pos, thm("pos_to_num_of_succ_nat"), @int.thm("NUM_OF_INT_OF_NUM"), @int.thm("INT_OF_NUM_EQ")]),
    @tactics.pop_assum(h => @tactics.mp_tac(h)), rw([@int.thm("INT_OF_NUM_LT")]), arith(),
  ]))
  let converts = [pos, @int.thm("INT_OF_NUM_LT"), thm("pos_to_num_pos"),
    @int.thm("NUM_OF_INT_OF_NUM"), thm("pos_of_succ_nat_to_num")]
  let log_zpos = @tactics.prove(tm("∀ p : Positive, z_log2(zpos(p)) == p_log2(p)"), rw([log] + converts))
  let double = @tactics.prove(tm((
    #|∀ p : Positive, zpos(XO(p)) == int_of_num(2) * zpos(p)
  )), rw([pos, thm("pos_to_num"), @int.thm("INT_OF_NUM_MUL")]))
  let sound_pos = lemma("p_is_power2_sound", (
    #|∀ p : Positive, p_is_power2(p) → zpos(p) == two_p(z_log2(zpos(p)))
  ), seq([
    rw([log_zpos]), @tactics.match_mp_tac(positive_induct), @tactics.repeat_tac(@tactics.conj_tac),
    asm_simp([ptest, plog, double, thm("two_p_S"), plog_pos]),
    strip(), asm_simp([]), rw([pos, thm("pos_to_num"), thm("two_p_num"), @arith.thm("EXP")]),
  ]))
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let success = "∀ x : Int, ∀ i : Int, z_is_power2(x) == SOME(i) → "
  let sound = lemma("z_is_power2_sound", success + "x == two_p(i) && i == z_log2(x)", seq([
    gens, rw([ztest]), @class.cond_cases_tac,
    rw([@ind_types.distinctness("option"), @ind_types.injectivity("option")]),
    @tactics.disch_tac, subst_vars(), rw([]),
    @tactics.pop_assum(h => {
      let eq = @drule.match_mp(recovers)(@bool.conjunct1(h))
      let power = @drule.match_mp(sound_pos)(@bool.conjunct2(h))
      @tactics.accept_tac(@simp.rewrite_rule(ths([eq]))(power))
    }),
  ]))
  let nonnegative = lemma("z_is_power2_nonneg", success + "\{z0} <= i", meson([sound, log_pos]))
  let _ = lemma("z_is_power2_range", (
    #|∀ n : Int, ∀ x : Int, ∀ i : Int,
    #|int_of_num(0) <= n → int_of_num(0) <= x && x < two_p(n) →
    #|z_is_power2(x) == SOME(i) → int_of_num(0) <= i && i < n
  ), seq([
    gens, @tactics.disch_tac, @tactics.strip_tac,
    @tactics.disch_then(h => seq([
      @tactics.mp_tac(@drule.match_mp(nonnegative)(h)),
      @tactics.mp_tac(@bool.conjunct1(@drule.match_mp(sound)(h))),
      @tactics.mp_tac(@bool.specl(@list.List(["(n : Int)", "(i : Int)"].map(tm)), thm("two_p_monotone"))),
      asm_int_arith(),
    ])),
  ]))
  let positive_case = @tactics.prove(tm((
    #|∀ p : Positive, z_is_power2(zpos(p)) ==
    #|  (if p_is_power2(p) { SOME(p_log2(p)) } else { NONE })
  )), rw([ztest, log] + converts))
  let powers = @tactics.prove(tm((
    #|∀ n : Num, ∃ p : Positive,
    #|  zpos(p) == two_p(int_of_num(n)) && p_is_power2(p) && p_log2(p) == int_of_num(n)
  )), @tactics.thenl(@nums.induct_tac, @list.List([
    seq([@tactics.exists_tac(tm("XH")),
      rw([pos, thm("pos_to_num"), thm("two_p_num"), @arith.thm("EXP"), ptest, plog])]),
    seq([
      @tactics.pop_assum(@tactics.strip_assume_tac),
      @tactics.exists_tac(tm("XO((p : Positive))")),
      asm_rw([double, ptest, plog, thm("two_p_num"), @arith.thm("EXP"), @int.thm("INT_OF_NUM_MUL"),
        @int.thm("INT_OF_NUM_SUC")]),
    ]),
  ])))
  let _ = lemma("z_is_power2_complete", (
    #|∀ i : Int, int_of_num(0) <= i → z_is_power2(two_p(i)) == SOME(i)
  ), seq([
    strip(), nonneg("i"),
    @tactics.choose_then(h => {
      let facts = @bool.conjuncts_rule(h).to_array()
      rw([@equal.sym(facts[0]), positive_case, facts[1], facts[2]])
    })(@bool.spec(tm("num_of_int((i : Int))"), powers)),
  ]))
}
