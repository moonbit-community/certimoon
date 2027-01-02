// Bit-count and boolean-selection arithmetic for Fast vs Stored block pricing.

///|
fn fast_price() -> Unit raise {
  let w = @words.thm
  let _ = lemma(
    "enc_choose_bool",
    "∀ a : Bool, ∀ b : Bool, word_and(wasm_bool(a),wasm_bool(b)) == wasm_bool(a && b)",
    seq([
      gen(),
      @class.bool_cases_tac(tm("(a : Bool)")),
      @class.bool_cases_tac(tm("(b : Bool)")),
      rw([@wasm.thm("wasm_bool")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
    ]),
  )
  let _ = lemma(
    "enc_shift_3",
    "∀ n : Num, n < 4294967296 → word_jushr((word(n) : Word[32]),word(3)) == word(DIV(n,8))",
    seq([
      strip(),
      rw([w("word_jushr"), w("word_ushr"), w("DIMINDEX_32")]),
      val_words_tac(),
      calc(),
      rw([]),
    ]),
  )
  let _ = lemma(
    "enc_scale_8",
    "∀ n : Num, word_jshl((word(n) : Word[32]),word(3)) == word(8*n)",
    seq([gen(), asimp([thm("enc_shl"), arith("3 < 32")]), calc(), rw([])]),
  )
  let _ = lemma(
    "enc_bool_add",
    "∀ n : Num, ∀ b : Bool, word_add((word(n) : Word[32]),wasm_bool(b)) == word(n+(if b { 1 } else { 0 }))",
    seq([
      gen(),
      @class.bool_cases_tac(tm("(b : Bool)")),
      rw([@wasm.thm("wasm_bool"), w("WORD_ADD")]),
    ]),
  )
}
