// Closed applications of the power-of-two identities. Evaluate the
// shift or mask selected by each theorem, including mixed-width shifts.

///|
test "integer power-of-two operations wrap, mask and truncate toward zero" {
  @lib.load()
  let expand = @simp.rewrite_tac(@list.List([
    "integers_eq", "integers_shl", "integers_shru", "integers_shrx",
    "int64_shl'", "int64_shru'", "int64_shrx'", "integers_divs",
    "integers_unsigned_one", "integers_and", "integers_sub_word", "integers_one_word",
    "integers_signed_repr_eq", "integers_unsigned_repr_eq",
  ].map(@lib.thm)))
  let simplify = @simp.rewrite_conv(@list.List([
    "integers_signed", "integers_unsigned", "two_p_num", "two_power_nat",
    "zdiv", "zmod", "zquot",
  ].map(@lib.thm) + [@words.thm("DIMINDEX_32"), @words.thm("DIMINDEX_64")]))
  let compute = @tactics.conv_tac(@equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(simplify), @equal.changed_conv(@words.word_reduce_conv),
    @equal.changed_conv(@calc_num.num_reduce_conv), @equal.changed_conv(@int.int_reduce_conv),
  ]))))
  let calculate = @tactics.every(@list.List([
    @tactics.match_mp_tac(@lib.thm("integers_same_if_eq")), expand, compute,
  ]))
  for (width, top, mask, max) in [
    (32, "2147483648", "2147483647", "4294967295"),
    (64, "9223372036854775808", "9223372036854775807", "18446744073709551615"),
  ] {
    let word = (n : String) => "(word(\{n}) : Word[\{width}])"
    let neg = (n : Int) => "(integers_repr(-int_of_num(\{n})) : Word[\{width}])"
    let check = (op : String, x : String, d : String, i : Int, expected : String) => {
      let wide = width == 64 && op != "modu_and"
      let name = if wide { "int64_" + op + "'" } else { "integers_" + op }
      let count = if wide { 32 } else { width }
      let args = [x, word(d), "(word(\{i}) : Word[\{count}])"].map(@lib.tm)
      let rule = @bool.ispecl(@list.List(args), @lib.thm(name))
      let power = check_power2(@basics.dest_imp(@kernel.concl(rule)).0)
      let formula = @bool.mp(rule, power)
      let selected = @equal.rhs(@kernel.concl(formula))
      let proof = @tactics.prove(@basics.mk_eq(selected, @lib.tm(expected)), calculate)
      assert_true(@kernel.hyp(proof).is_empty())
      assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
    }
    check("mul_pow2", word(max), top, width - 1, word(top))
    check("divu_pow2", word(max), top, width - 1, word("1"))
    check("modu_and", word(max), top, width - 1, word(mask))
    check("modu_and", word(max), "1", 0, word("0"))
    check("divs_pow2", word(top), top, width - 1, word("1"))
    check("divs_pow2", neg(9), "4", 2, neg(2))
  }
}
