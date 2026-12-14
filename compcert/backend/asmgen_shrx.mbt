// CompCert v3.18, common/Values.v, shrx_shr_2 and shrxl_shrl_2,
// and lib/Integers.v, shrx_shr_2 and shrx'_shr_2. By Xavier Leroy,
// INRIA. Copyright INRIA. Distributed under LGPL version 2.1 or
// later or the INRIA Non-Commercial License Agreement.

///|
/// Dividing a negative value by a positive power of two truncates
/// towards zero. Adding one less than the divisor before the arithmetic
/// shift compensates for its rounding towards negative infinity.
fn prove_asmgen_shrx_word() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let have = selectdiv_have
  let arith = @int.asm_int_arith_tac
  let div = kildall_spec_at(@int.thm("INT_DIVISION"), ["-(a : Int)", "(b : Int)"])
  lemma("asmgen_shrx_quot", (
    #|∀ a : Int, ∀ b : Int, int_of_num(0) < b →
    #|  zquot(a, b) == div(a + (if a < int_of_num(0) { b - int_of_num(1) } else { int_of_num(0) }), b)
  ), seq([
    gens, @tactics.disch_tac, have("!((b : Int) < int_of_num(0))", arith),
    have("abs((b : Int)) == b", arith),
    @tactics.thenl(@class.asm_cases_tac(tm("(a : Int) < int_of_num(0)")), @list.List([
      seq([
        have("abs((a : Int)) == -a", arith), kildall_asm_rw([thm("zquot")]),
        @tactics.conv_tac(@equal.sym_conv), @tactics.match_mp_tac(@int.thm("INT_DIV_UNIQ")),
        @tactics.exists_tac(tm("(b : Int) - int_of_num(1) - rem(-(a : Int), b)")),
        @tactics.mp_tac(div), arith,
      ]),
      seq([have("abs((a : Int)) == a", arith), kildall_asm_rw([thm("zquot"), @int.thm("INT_ADD_RID")])]),
    ])),
  ]))
  let dim = "dimindex((UNIV : (N) -> Bool))"
  let head = "∀ x : Word[N], ∀ n : Num, n < \{dim} - 1 → "
  let high = "word_ishr(x, \{dim} - 1)"
  let shifted = "word_ushr(\{high}, \{dim} - n)"
  let neg = "ival(x) < int_of_num(0)"
  let p = "pow(int_of_num(2), n)"
  let half = "pow(int_of_num(2), \{dim} - 1)"
  let mask = "word(EXP(2, n) - 1)"
  lemma("asmgen_shrx_mask", head + "\{shifted} == (if \{neg} { \{mask} } else { word(0) })", seq([
    gens, @tactics.disch_tac, rw([@words.thm("WORD_ISHR_MSB"), @words.thm("MSB_IVAL")]),
    @class.cond_cases_tac, rw([
      @words.thm("WORD_EQ_BITS_ALT"), @words.thm("BIT_WORD_USHR"), @words.thm("BIT_WORD_MASK"),
      @words.thm("BIT_MASK_WORD"), @words.thm("BIT_WORD_0"),
    ]),
    @int.asm_arith_tac,
  ]))
  let positive = @tactics.prove(tm("∀ n : Num, int_of_num(0) < \{p}"),
    seq([gens, @tactics.match_mp_tac(@int.thm("INT_POW_LT")), @int.int_arith_tac]))
  let small = @tactics.prove(tm((
    $|∀ n : Num, ∀ k : Num, n < k → \{p} < pow(int_of_num(2), k)
  )), seq([
    rw([@int.thm("INT_OF_NUM_POW"), @int.thm("INT_OF_NUM_LT"), @arith.thm("LT_EXP")]),
    @tactics.conv_tac(@calc_num.num_reduce_conv), @int.arith_tac,
  ]))
  let unsigned = @tactics.prove(tm("∀ n : Num, (\{mask} : Word[N]) == iword(\{p} - int_of_num(1))"), seq([
    gens, @tactics.mp_tac(@bool.spec(tm("(n : Num)"), positive)),
    rw([@int.thm("INT_OF_NUM_POW"), @int.thm("INT_OF_NUM_LT"), @words.thm("WORD_IWORD")]),
    @tactics.disch_tac, have("1 <= EXP(2, (n : Num))", @int.asm_arith_tac),
    @simp.asm_simp_tac(@list.List([@int.thm("INT_OF_NUM_SUB")])),
  ]))
  let add = @tactics.prove(tm((
    #|∀ x : Word[N], ∀ b : Int, word_add(x, iword(b)) == iword(ival(x) + b)
  )), rw([@words.thm("IWORD_INT_ADD"), @words.thm("IWORD_IVAL")]))
  let correction = "(if \{neg} { \{p} - int_of_num(1) } else { int_of_num(0) })"
  let sum = "word_add(x, \{shifted})"
  let fits = (z : String) => have("ival((iword(\{z}) : Word[N])) == \{z}",
    seq([@tactics.match_mp_tac(@words.thm("IVAL_IWORD")), arith]))
  let n = "(n : Num)"
  let x = "(x : Word[N])"
  let pow = "pow(int_of_num(2), \{n})"
  lemma("asmgen_shrx_word", head + (
    $|iword(zquot(ival(x), ival((iword(\{p}) : Word[N])))) == word_ishr(\{sum}, n)
  ), seq([
    gens, @tactics.disch_tac,
    @tactics.assume_tac(@bool.spec(tm(n), positive)),
    have("\{pow} < \{half}", seq([@tactics.match_mp_tac(small), kildall_asm_rw([])])),
    @tactics.assume_tac(@bool.spec(tm(x), @words.thm("IVAL_BOUND"))),
    fits(pow),
    have("ival(word_add(\{x}, word_ushr(word_ishr(x, \{dim} - 1), \{dim} - \{n}))) == ival(x) + \{correction}", seq([
      @simp.asm_simp_tac(@list.List([thm("asmgen_shrx_mask")])),
      @class.cond_cases_tac, rw([unsigned, add, @words.thm("WORD_ADD_0"), @int.thm("INT_ADD_RID")]),
      @tactics.match_mp_tac(@words.thm("IVAL_IWORD")), arith,
    ])),
    @simp.asm_simp_tac(@list.List([thm("asmgen_shrx_quot"), @words.thm("word_ishr")])),
  ]))
}

///|
/// Both RV64 right shifts take 32-bit counts.
fn asmgen_shrx_long_shifts() -> @kernel.Thm raise {
  let tm = @common.tm
  let positive = @tactics.prove(tm("∀ n : Num, int_of_num(0) < int_of_num(EXP(2, n))"), seq([
    rw([@int.thm("INT_OF_NUM_LT"), @arith.thm("EXP_LT_0")]),
    @tactics.conv_tac(@calc_num.num_reduce_conv), rw([]),
  ]))
  @tactics.prove(tm((
    #|∀ x : Word[64], ∀ y : Word[32],
    #|  int64_shr'(x, y) == word_ishr(x, val(y)) && int64_shru'(x, y) == word_ushr(x, val(y))
  )), seq([
    @simp.simp_tac(@list.List([
      thm("int64_shr'"), thm("int64_shru'"), thm("integers_signed_ival"), thm("integers_unsigned"),
      thm("two_p_num"), thm("integers_repr"), thm("zdiv_pos"), positive,
    ])),
    rw([@words.thm("word_ishr"), @words.thm("word_ushr"), @int.thm("INT_OF_NUM_DIV"),
      @int.thm("INT_OF_NUM_POW"), @words.thm("WORD_IWORD")]),
  ]))
}

///|
fn prove_asmgen_shrx_values() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let num = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let n = "(n : Word[32])"
  let long_shifts = asmgen_shrx_long_shifts()
  let eq = [thm("integers_eq"), thm("integers_unsigned"), @int.thm("INT_OF_NUM_EQ"), @words.thm("VAL_EQ")]
  let small = [thm("integers_ltu"), thm("integers_unsigned"), thm("integers_eq"), thm("integers_zero_word"),
    thm("integers_iwordsize"), thm("int64_iwordsize'"), thm("integers_sub_word"), thm("integers_repr"),
    @equal.gsym(@words.thm("WORD_IWORD")), @int.thm("INT_OF_NUM_EQ"), @int.thm("INT_OF_NUM_LT"),
    @words.thm("VAL_WORD_SUB_CASES"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]
  for width in [32, 64] {
    let sign = width - 1
    let long = width == 64
    let size = if long { "int64_iwordsize'" } else { "integers_iwordsize" }
    let mask = "integers_repr(int_of_num(\{sign}))"
    let count = "integers_sub(\{size}, n)"
    let bound = "integers_ltu(n, \{mask})"
    let zero = "integers_eq(n, integers_zero)"
    let bounds = @tactics.prove(tm((
      $|∀ n : Word[32], \{bound} → !\{zero} →
      $|  integers_ltu((\{mask} : Word[32]), \{size}) && integers_ltu(\{count}, \{size}) &&
      $|  integers_ltu(n, \{size}) && val(\{count}) == \{width} - val(n) &&
      $|  val((\{mask} : Word[32])) == \{sign} && val(n) < \{sign}
    )), seq([
      rw(small), num, gens, @tactics.disch_tac, @tactics.disch_tac,
      @class.cond_cases_tac, @int.asm_arith_tac,
    ]))
    let word = "Word[\{width}]"
    let op = if long { "int64_shrx'" } else { "integers_shrx" }
    let shl = if long { "int64_shl'" } else { "integers_shl" }
    let ctor = if long { "Vlong" } else { "Vint" }
    let suffix = if long { "l" } else { "" }
    let val_op = "val_shrx" + suffix
    let shr = "val_shr" + suffix
    let add = "val_add" + suffix
    let logical = shr + "u"
    let result = (x : String) => (
      $|(if \{zero} { \{x} } else {
      $|  \{shr}(\{add}(\{x}, \{logical}(\{shr}(\{x}, Vint(\{mask})), Vint(\{count}))), Vint(n))
      #|})
    )
    let specialized = @bool.spec(tm("val(\{n})"), @bool.ispec(tm("(x : \{word})"), thm("asmgen_shrx_word")))
    let arithmetic = @equal.conv_rule(@calc_num.num_reduce_conv,
      @simp.rewrite_rule(@list.List([@words.thm("DIMINDEX_\{width}")]))(specialized))
    let same = if long { thm("int64_shrx'_zero") } else {
      @tactics.prove(tm("∀ x : Word[32], integers_shrx(x, integers_zero) == x"), seq([
        gens, @tactics.match_mp_tac(thm("integers_shrx_zero")), selectdiv_arith(),
      ]))
    }
    let values = @tactics.prove(tm("∀ x : \{word}, ∀ n : Word[32], \{bound} → \{ctor}(\{op}(x, n)) == " +
      result("\{ctor}(x)")), seq([
        gens, @tactics.disch_then(valid => @tactics.thenl(
          @class.asm_cases_tac(tm("integers_eq(\{n}, integers_zero)")), @list.List([
            @tactics.pop_assum(zero_case => rw([zero_case, @simp.rewrite_rule(@list.List(eq))(zero_case), same, thm("integers_eq_true")])),
            @tactics.pop_assum(zero_case => {
              let limits = @bool.conjuncts_rule(rtlgen_apply(bounds, [valid, zero_case])).to_array()
              seq([
                rw([zero_case, thm(shr), thm(logical), thm(add)] + limits), @tactics.ap_term_tac,
                rw([thm(op), thm(shl), thm("integers_unsigned_one"), @int.thm("INT_MUL_LID"),
                  thm("integers_divs"), thm("integers_signed_ival"), thm("integers_add_word"),
                  long_shifts, thm("integers_shr_word"), thm("integers_shru_word")] + limits),
                rw([thm("integers_repr"), thm("integers_unsigned"), thm("two_p_num"),
                  @equal.gsym(@int.thm("INT_OF_NUM_POW"))]),
                @tactics.accept_tac(@bool.mp(arithmetic, limits[5])),
              ])
            }),
          ]),
        )),
      ]))
    lemma("asmgen_shrx" + suffix + "_shr" + suffix + "_2", (
      $|∀ x : Val, ∀ n : Word[32], ∀ v : Val, \{val_op}(x, Vint(n)) == SOME(v) → v == \{result("x")}
    ), seq([
      gens, cases_on("x", "Val", "val"), rw([thm(val_op), @ind_types.distinctness("option")]),
      @class.asm_cases_tac(tm("integers_ltu(\{n}, \{mask})")),
      kildall_asm_rw([@ind_types.distinctness("option"), @ind_types.injectivity("option")]),
      @tactics.disch_then(h => seq([rw([@equal.sym(h)]), @tactics.match_mp_tac(values), kildall_asm_rw([])])),
    ]))
  }
}

///|
fn prove_asmgen_shrx() -> Unit raise {
  prove_asmgen_shrx_word()
  prove_asmgen_shrx_values()
}
