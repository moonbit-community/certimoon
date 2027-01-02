// Extra-bit width functions and shift bridges for packed tokens.

///|
fn fast_fields() -> Unit raise {
  let w = @words.thm
  def(
    "enc_lbits",
    "enc_lbits(s) == (if s < 285 && s >= 265 { DIV(s-261,4) } else { 0 })",
  )
  def("enc_dbits", "enc_dbits(s) == (if s >= 4 { DIV(s,2)-1 } else { 0 })")
  for
    (kind, m, expr) in [
      ("length", 29, "enc_lbits(i+257)"),
      ("distance", 30, "enc_dbits(i)"),
    ] {
    let _ = lemma(
      "enc_\{kind}_width",
      "∀ i : Num, i < \{m} → \{expr} == SND(\{kind}_formula(i))",
      seq([
        @tactics.conv_tac(@calc_num.expand_cases_conv),
        rw([thm(kind + "_formula"), thm("enc_lbits"), thm("enc_dbits")]),
        calc(),
        rw([@pair.thm("SND")]),
        calc(),
        rw([]),
      ]),
    )
  }
  for j in [1, 2, 9, 14, 19] {
    let _ = lemma(
      "enc_ushr_const_\{j}",
      "∀ v : Word[32], word_jushr(v,word(\{j})) == word_ushr(v,\{j})",
      seq([rw([w("word_jushr"), w("DIMINDEX_32"), w("VAL_WORD")]), calc(), rw([])]),
    )
  }
}
