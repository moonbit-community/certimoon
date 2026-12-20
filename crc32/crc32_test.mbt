///|
test "CRC-32 proofs have no hypotheses and preserve the core listing" {
  @logic.load()
  let core = @logic.listing_json()
  @crc32.load()
  @testkit.check_axioms()
  assert_eq(@logic.listing_json(), core)
  for name in @crc32.names() {
    assert_true(@kernel.hyp(@crc32.thm(name)).is_empty(), msg=name)
  }
}

///|
/// The review site resolves the binary proofs' CRC-32 dependencies here.
test "the CRC-32 theory as data" (t : @test.Test) {
  t.write(@crc32.listing_json())
  t.snapshot(filename="theory.json")
}

///|
/// crc_bit(w) for a word literal w, to a word literal.
fn crc_bit_conv(t : @kernel.Term) -> @kernel.Thm raise {
  guard @basics.strip_comb(t).0 is Const("crc_bit", _) else {
    raise Failure("crc_bit_conv")
  }
  let cond = @simp.rewrite_conv(@list.List([@class.thm("COND_CLAUSES")]))
  @equal.thenc(
    @equal.rand_conv(@words.word_reduce_conv),
    @equal.thenc(
      @simp.rewr_conv(@crc32.thm("crc_bit")),
      @equal.thenc(@words.word_reduce_conv, @equal.thenc(cond, @words.word_reduce_conv)),
    ),
  )(t)
}

///|
fn crc_bits_8() -> @kernel.Thm raise {
  @tactics.prove(
    @logic.tm(
      "∀ c : Word[32], crc_bits(8, c) == crc_bit(crc_bit(crc_bit(crc_bit(crc_bit(crc_bit(crc_bit(crc_bit(c))))))))",
    ),
    @tactics.then_tac(
      @tactics.gen_tac,
      @simp.rewrite_tac(
        @list.List([
          @int.arith_rule(@logic.tm("8 == SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(0))))))))")),
          @crc32.thm("crc_bits"),
        ]),
      ),
    ),
  )
}

///|
test "the specification computes the standard CRC-32 check value and table" {
  @crc32.load()
  // crc32("123456789") = 0xCBF43926, the check value of CRC-32/ISO-HDLC
  let digits = Array::makei(9, k => "(word(\{49 + k}) : Word[8])").join(", ")
  let th = @equal.thenc(
    @simp.rewrite_conv(
      @list.List([@crc32.thm("crc32"), @crc32.thm("crc_upd"), @crc32.thm("crc_byte"), crc_bits_8()]),
    ),
    @equal.thenc(@equal.depth_conv(crc_bit_conv), @words.word_reduce_conv),
  )(@logic.tm("crc32([\{digits}])"))
  assert_true(@kernel.hyp(th).is_empty())
  assert_true(
    @basics.aconv(@equal.rhs(@kernel.concl(th)), @logic.tm("(word(3421780262) : Word[32])")),
    msg=@logic.show(@kernel.concl(th)),
  )
  // the first table's entry 1 is 0x77073096, as in zlib's table
  let entry = @tactics.prove(
    @logic.tm("EL(1, crc_tables) == (word(1996959894) : Word[32])"),
    @tactics.then_tac(
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List([@logic.tm("0"), @logic.tm("(word(1) : Word[32])")]),
          @crc32.thm("crc_tables_el"),
        ),
      ),
      @tactics.then_tac(
        @tactics.conv_tac(@words.word_reduce_conv),
        @tactics.then_tac(
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          @tactics.then_tac(
            @simp.rewrite_tac(@list.List([crc_bits_8()])),
            @tactics.then_tac(
              @tactics.conv_tac(@equal.depth_conv(crc_bit_conv)),
              @simp.rewrite_tac(@list.List([])),
            ),
          ),
        ),
      ),
    ),
  )
  assert_true(@kernel.hyp(entry).is_empty())
  @testkit.check_axioms()
}
