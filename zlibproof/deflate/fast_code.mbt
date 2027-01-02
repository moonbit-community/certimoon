// Word-level RFC 1951 length and distance index/extra-bit formulas and
// fixed-Huffman match pricing.

///|
fn fast_code() -> Unit raise {
  let w = @words.thm
  let n = "(n : Num)"
  let word = (x : String) => "(word(\{x}) : Word[32])"
  for
    (kind, base, high, j, c) in [
      ("length", 3, 257, 2, 29),
      ("distance", 1, 32768, 1, 30),
    ] {
    let x = "(\{n}-\{base})"
    let i = "fixed_\{kind}_index(\{n})"
    let f = "\{kind}_formula(\{i})"
    let k = "SND(\{f})"
    let r = "\{n}-FST(\{f})"
    let z = "word_clz(word_or(\{word(x)},word(\{1<<j})))"
    let wk = word(k)
    let mask = "word_sub(word_jshl(\{word("1")},\{wk}),word(1))"
    let _ = lemma(
      "enc_\{kind}_uint",
      "∀ n : Num, \{base} <= n && n <= \{high} → " +
      "word_sub(\{word(c.to_string())},word(\{z})) == \{wk} && " +
      "word_add(word_jshl(\{wk},word(\{j})),word_jushr(\{word(x)},\{wk})) == \{word(i)} && " +
      "word_and(\{word(x)},\{mask}) == \{word(r)}",
      seq([
        gen(),
        @tactics.disch_tac,
        get_fact("enc_\{kind}_group", [n], tac=arw([])),
        @tactics.match_mp_tac(thm("enc_group_words")),
        calc(),
        arw([]),
        @int.asm_arith_tac,
      ]),
    )
  }
  let _ = lemma(
    "enc_len_price",
    "∀ i : Num, i < 29 → word_add(wasm_bool(word_uge(\{word("i+257")},word(280))),word(12)) == word(fixed_width(i+257)+5)",
    seq([
      strip(),
      rw([thm("val_uge"), thm("fixed_width"), @wasm.thm("wasm_bool")]),
      val_words_tac(),
      @tactics.repeat_tac(@class.cond_cases_tac),
      rw([@equal.gsym(w("WORD_ADD"))]),
      calc(),
      rw([]),
      @int.asm_arith_tac,
    ]),
  )
}
