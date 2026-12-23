///|
fn return_rules() -> Unit raise {
  let w = @words.thm
  let _ = lemma(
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
  let _ = lemma("enc_sign",
    "∀ b : Bool, ∀ n : Num, (b → n < 2147483648) → (word_ilt(if b { (word(n) : Word[32]) } else { \{full} },word(0)) == !b)",
    seq([gen(),@class.bool_cases_tac(tm("(b : Bool)")),rw([]),@tactics.try_tac(solve(@tactics.match_accept_tac(thm("zsmall_sign")))),
      @tactics.conv_tac(@words.word_reduce_conv),rw([])]))
  let _ = lemma("enc_test",
    "∀ a : Num, ∀ b : Num, a < 4294967296 && b < 4294967296 → (((word(a) : Word[32]) == word(b)) == (a == b))",
    seq([strip(),rw([@equal.gsym(@words.thm("VAL_EQ"))]),val_words_tac()]))
  def("enc_after_fast","enc_after_fast(\{mode}) == (mode == word(0) || mode == word(2))")
  def("enc_mode","enc_mode(\{mode}) == (mode == word(0) || mode == word(1) || mode == word(2))")
  let _ = lemma("enc_mode_test","∀ mode : Word[32], word_ugt(mode,word(2)) == !enc_mode(mode)",
    seq([gen(),rw([thm("enc_mode"),thm("val_ugt"),@equal.gsym(w("VAL_EQ"))]),val_words_tac(),@int.arith_tac]))
  for k in [64,8192,196672,360512] {
    let _ = lemma("enc_lt_\{k}",
      "∀ n : Num, n < 2147483648 → (word_ilt((word(n) : Word[32]),word(\{k})) == (n < \{k}))",
      seq([strip(),rw([w("WORD_ILT")]),
        have("ival((word((n : Num)) : Word[32])) == int_of_num(val((word(n) : Word[32])))",
          seq([@tactics.match_mp_tac(w("IVAL_EQ_VAL")),rw([w("DIMINDEX_32")]),calc(),val_words_tac(),@int.asm_arith_tac])),
        arw([]),@tactics.conv_tac(@words.word_reduce_conv),val_words_tac(),@int.asm_arith_tac]))
  }
}
