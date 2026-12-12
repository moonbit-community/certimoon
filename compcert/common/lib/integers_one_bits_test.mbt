// Closed computations for the set-bit positions used by SelectOp and
// SelectLong. Check the order as well as the two boundary positions.

///|
test "integer one_bits enumerates shift counts from low to high" {
  @lib.load()
  let bits = @lib.thm("z_one_bits")
  let rules = ["integers_one_bits", "int64_one_bits'", "integers_unsigned", "integers_repr"].map(@lib.thm)
  let simplify = @simp.rewrite_conv(@list.List(rules + [
    @words.thm("DIMINDEX_32"), @words.thm("DIMINDEX_64"), @lists.thm("MAP"),
    @equal.gsym(@words.thm("WORD_IWORD")), @bool.conjunct1(bits),
  ]))
  // Expose SUC(n) in the width and decide the parity test before
  // descending into the next step, so only one branch is evaluated.
  let step = @equal.thenc(
    @equal.rator_conv(@equal.land_conv(@calc_num.num_conv)),
    @simp.rewr_conv(@bool.conjunct2(bits)),
  )
  let eval = @equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(simplify), @equal.changed_conv(@words.word_reduce_conv),
    @equal.thenc(step, @equal.thenc(@int.int_reduce_conv, simplify)),
  ])))
  for (fn_name, width, x, expected) in [
    ("integers_one_bits", 32, "0", "NIL"),
    ("integers_one_bits", 32, "2147483648", "[word(31)]"),
    ("integers_one_bits", 32, "2147483653", "[word(0), word(2), word(31)]"),
    ("int64_one_bits'", 64, "0", "NIL"),
    ("int64_one_bits'", 64, "9223372036854775808", "[word(63)]"),
    ("int64_one_bits'", 64, "9223372036854775809", "[word(0), word(63)]"),
  ] {
    let call = "\{fn_name}((word(\{x}) : Word[\{width}]))"
    let result = eval(@lib.tm(call))
    let (lhs, rhs) = @kernel.dest_eq(@kernel.concl(result))
    assert_true(@basics.aconv(lhs, @lib.tm(call)))
    if !@basics.aconv(rhs, @lib.tm("(\{expected} : List[Word[32]])")) {
      raise Failure(call + " computed " + @lib.show(rhs) + ", expected " + expected)
    }
    assert_true(@kernel.hyp(result).is_empty())
  }
}
