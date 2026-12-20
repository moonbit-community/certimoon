// Closed computations for CompCert's power-of-two recognizers.

///|
fn check_power2(goal : @kernel.Term) -> @kernel.Thm raise {
  let bits = @lib.thm("z_one_bits")
  let rules = ["integers_is_power2", "int64_is_power2'", "integers_unsigned", "integers_repr"].map(@lib.thm)
  let simplify = @simp.rewrite_conv(@list.List(rules + [
    @words.thm("DIMINDEX_32"), @words.thm("DIMINDEX_64"),
    @equal.gsym(@words.thm("WORD_IWORD")), @bool.conjunct1(bits),
  ]))
  let step = @equal.thenc(
    @equal.rator_conv(@equal.land_conv(@calc_num.num_conv)),
    @simp.rewr_conv(@bool.conjunct2(bits)),
  )
  let eval = @equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(simplify), @equal.changed_conv(@words.word_reduce_conv),
    @equal.thenc(step, @equal.thenc(@int.int_reduce_conv, simplify)),
  ])))
  let result = @tactics.prove(goal, @tactics.conv_tac(eval))
  assert_true(@kernel.hyp(result).is_empty())
  assert_true(@kernel.frees(@kernel.concl(result)).is_empty())
  result
}

///|
test "power-of-two recognition rejects zero and mixed bits, and returns the low and high counts" {
  @lib.load()
  for (name, width, top, mixed, count) in [
    ("integers_is_power2", 32, "2147483648", "2147483649", 31),
    ("integers_is_power2", 64, "9223372036854775808", "9223372036854775809", 63),
    ("int64_is_power2'", 64, "9223372036854775808", "9223372036854775809", 63),
  ] {
    for (x, expected) in [("0", "NONE"), ("1", "SOME(word(0))"), (top, "SOME(word(\{count}))"), (mixed, "NONE")] {
      ignore(check_power2(@lib.tm("\{name}((word(\{x}) : Word[\{width}])) == \{expected}")))
    }
  }
}
