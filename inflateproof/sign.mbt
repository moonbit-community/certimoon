///|
fn sign_rule() -> Unit raise {
  let w = @words.thm
  let nonneg = lemma(
    "zsmall_sign",
    "∀ n : Num, n < 2147483648 → !word_ilt((word(n) : Word[32]),word(0))",
    seq([
      gen(),
      @tactics.disch_tac,
      rw([w("WORD_ILT"), w("IVAL_WORD_0")]),
      have(
        "ival((word((n : Num)) : Word[32])) == int_of_num(val((word(n) : Word[32])))",
        seq([
          @tactics.match_mp_tac(w("IVAL_EQ_VAL")),
          rw([w("DIMINDEX_32")]),
          calc(),
          val_words_tac(),
          @int.asm_arith_tac,
        ]),
      ),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "zmember_sign",
    "∀ res : MemberResult, LENGTH(zout(res)) < 2147483648 → (word_ilt(zmember_ret(res),word(0)) == !(zkind(res) == 0))",
    seq([
      strip(),
      rw([thm("zmember_ret")]),
      @tactics.repeat_tac(@class.cond_cases_tac),
      asimp([nonneg]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
    ]),
  )
}
