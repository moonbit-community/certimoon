///|
/// Closed computations at the word boundaries in Integers.v and Values.v.
/// The value-level signed division rejects overflow and shifts require a
/// count smaller than the word width. Ptrofs has the RISC-V width of 64.
test "CompCert integer and pointer boundaries compute with the v3.18 results" {
  @common.load()
  let cs = @compute.bool_compset(())
  @calc_num.num_compute_add_convs(cs)
  @int.int_compute_add_convs(cs)
  @words.word_compute_add_convs(cs)
  let t = @common.tm
  let th = @common.thm
  // Use the port's certified word equations as the computation rules.
  // This keeps word-sized operands in binary throughout normalization.
  let all_ones = @tactics.prove(t("(integers_mone : Word[32]) == word(4294967295)"),
    @tactics.then_tac(@simp.rewrite_tac(@list.List([th("integers_mone_word")])), @tactics.conv_tac(@words.word_reduce_conv)))
  let divide_by_minus_one = @simp.rewrite_rule(@list.List([all_ones, th("integers_neg_word")]))(
    @bool.ispec(t("(x : Word[32])"), th("integers_divs_mone")))
  let minimum = @tactics.prove(
    t("(integers_repr(-zdiv(two_power_nat(32), int_of_num(2))) : Word[32]) == word(2147483648)"),
    @tactics.every(@list.List([
      @simp.rewrite_tac(@list.List([th("integers_repr"), th("zdiv"), th("two_power_nat")])),
      @tactics.conv_tac(@calc_num.num_reduce_conv), @tactics.conv_tac(@int.int_reduce_conv),
      @tactics.conv_tac(@words.word_reduce_conv),
    ])),
  )
  let eq = @tactics.prove(t("∀ x : Word[32], ∀ y : Word[32], integers_eq(x, y) == (x == y)"),
    @simp.rewrite_tac(@list.List([th("integers_eq"), th("integers_unsigned"), @int.thm("INT_OF_NUM_EQ"), @words.thm("VAL_EQ")])))
  let lt = @tactics.prove(t("∀ x : Word[32], ∀ y : Word[32], integers_ltu(x, y) == word_ult(x, y)"),
    @simp.rewrite_tac(@list.List([th("integers_ltu"), th("integers_unsigned"), @int.thm("INT_OF_NUM_LT"), @words.thm("WORD_ULT")])))
  let signed_div = @tactics.prove(
    t("∀ x : Word[32], ∀ y : Word[32], val_divs(Vint(x), Vint(y)) == (if integers_eq(y, integers_zero) || (integers_eq(x, integers_repr(-zdiv(two_power_nat(32), int_of_num(2)))) && integers_eq(y, integers_mone)) { NONE } else { SOME(Vint(integers_divs(x, y))) })"),
    @simp.rewrite_tac(@list.List([th("val_divs")])),
  )
  let shift = @tactics.prove(
    t("∀ x : Word[32], ∀ y : Word[32], val_shl(Vint(x), Vint(y)) == (if integers_ltu(y, integers_iwordsize) { Vint(integers_shl(x, y)) } else { Vundef })"),
    @simp.rewrite_tac(@list.List([th("val_shl")])),
  )
  let offset = @tactics.prove(
    t("∀ b : Positive, ∀ x : Word[64], ∀ y : Word[64], val_offset_ptr(Vptr(b, x), y) == Vptr(b, integers_add(x, y))"),
    @simp.rewrite_tac(@list.List([th("val_offset_ptr")])),
  )
  let equations = [
    @simp.rewrite_rule(@list.List([minimum, eq, all_ones, th("integers_zero_word")]))(signed_div),
    shift, offset, divide_by_minus_one, lt, @words.thm("DIMINDEX_32"), @words.thm("DIMINDEX_64"),
  ]
  for name in [
    "integers_shl_word", "integers_repr", "integers_iwordsize", "integers_add_word", "archi_ptr64",
  ] {
    equations.push(th(name))
  }
  @compute.add_thms(@list.List(equations), cs)
  @compute.set_skip(cs, t("(COND : (Bool, A, A) -> A)"), Some(1L))
  let eval = @compute.weak_cbv_conv(cs)
  for (call, expected) in [
    ("integers_divs((word(2147483648) : Word[32]), word(4294967295))", "(word(2147483648) : Word[32])"),
    ("val_divs(Vint(word(2147483648)), Vint(word(4294967295)))", "(NONE : Option[Val])"),
    ("integers_shl((word(1) : Word[32]), word(32))", "(word(0) : Word[32])"),
    ("val_shl(Vint(word(1)), Vint(word(31)))", "Vint(word(2147483648))"),
    ("val_shl(Vint(word(1)), Vint(word(32)))", "Vundef"),
    ("val_shl(Vint(word(1)), Vint(word(33)))", "Vundef"),
    ("archi_ptr64", "true"),
    ("val_offset_ptr(Vptr(XH, word(4294967295)), word(1))", "Vptr(XH, word(4294967296))"),
    ("val_offset_ptr(Vptr(XH, word(18446744073709551615)), word(1))", "Vptr(XH, word(0))"),
  ] {
    let result = eval(t(call))
    let (lhs, rhs) = @kernel.dest_eq(@kernel.concl(result))
    assert_true(@basics.aconv(lhs, t(call)))
    if !@basics.aconv(rhs, t(expected)) {
      raise Failure(call + " computed " + @term_syntax.print_term(rhs) + ", expected " + expected)
    }
    assert_true(@kernel.hyp(result).is_empty())
  }
}
