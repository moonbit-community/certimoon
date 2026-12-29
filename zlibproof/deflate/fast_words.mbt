// Both joins in the emitted field loop are ORs. The low code and
// reservoir occupy disjoint bit ranges from the shifted operand.

///|
fn fast_words() -> Unit raise {
  let w = @words.thm
  let a = @arith.thm
  let n = "(n : Num)"
  let x = "(x : Num)"
  let y = "(y : Num)"
  let varx = "(word(\{x}) : Word[32])"
  let vary = "(word(\{y}) : Word[32])"
  let term = "word_or(\{varx},word_jshl(\{vary},word(\{n})))"
  let _ = lemma("enc_field_small","∀ n : Num, ∀ x : Num, n <= 32 && x < EXP(2,n) → x < 4294967296",
    seq([strip(),have("EXP(2,\{n}) <= EXP(2,32)",seq([rw([a("LE_EXP")]),@int.asm_arith_tac])),
      @tactics.pop_assum(t=>@tactics.mp_tac(t)),calc(),@int.asm_arith_tac]))
  let _ = lemma("enc_shl","∀ n : Num, ∀ y : Num, n < 32 → "+
    "word_jshl(\{vary},word(n)) == word(EXP(2,n)*y)",
    seq([strip(),have("\{n} < 4294967296",@int.asm_arith_tac),
      asimp([w("word_jshl"),w("DIMINDEX_32"),thm("zval"),a("MOD_LT"),w("WORD_SHL_WORD")])]))
  let masks = Array::makei(10,i=>{
    let m = (1<<i)-1
    let low = "word_and((lo : Word[32]),word(\{m}))"
    let hi = "word_shl((hi : Word[32]),\{i})"
    let add = @bool.gen_all(@words.bitblast_rule(tm("word_or(\{low},\{hi}) == word_add(\{low},\{hi})")))
    let mask = @equal.conv_rule(@calc_num.num_reduce_conv,
      @bool.ispecl(@list.List([tm(varx),tm(i.to_string())]),@bool.conjunct1(w("WORD_AND_MASK_WORD"))))
    lemma("enc_join_\{i}","∀ x : Num, ∀ y : Num, x < \{1<<i} → "+
      "word_or(\{varx},word_jshl(\{vary},word(\{i}))) == word(x+\{1<<i}*y)",
      seq([strip(),have("word_and(\{varx},word(\{m})) == word(x)",
        seq([rw([mask]),val_words_tac(),asimp([a("MOD_LT")])])),
        @tactics.mp_tac(@kernel.inst_rule(@list.List([(tm(varx),tm("(lo : Word[32])")),(tm(vary),tm("(hi : Word[32])"))]),@bool.spec_all(add))),
        arw([w("word_jshl"),w("VAL_WORD"),w("DIMINDEX_32")]),calc(),rw([]),
        @tactics.disch_then(t=>rw([t,w("WORD_SHL_WORD"),@equal.gsym(w("WORD_ADD"))])),calc(),rw([])]))
  })
  let cases = Array::makei(10,i=>"(n : Num) == \{i}").join(" || ")
  let _ = lemma("enc_append_i32","∀ n : Num, ∀ k : Num, ∀ x : Num, ∀ y : Num, "+
    "n <= 9 && n+k <= 25 && x < EXP(2,n) && y < EXP(2,k) → "+
    "\{term} == word(FST(append_bits(x,n,y,k))) && val(\{term}) == x+EXP(2,n)*y",
    seq([gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      have("\{x}+EXP(2,\{n})*\{y} < 4294967296",seq([
        @tactics.match_mp_tac(thm("enc_field_small")),@tactics.exists_tac(tm("\{n}+(k : Num)")),
        @tactics.conj_tac,@tactics.first(@list.List([solve(@int.asm_arith_tac),seq([@tactics.match_mp_tac(thm("append_bits_bound")),arw([])])]))])),
      have("(\{cases})",@int.asm_arith_tac),@tactics.pop_assum(t=>@tactics.strip_assume_tac(t)),
      subst_vars(),both([thm("append_bits"),@pair.thm("FST")]),@tactics.rule_assum_tac(t=>@equal.conv_rule(@calc_num.num_reduce_conv,t)),
      calc(),asimp(masks),@tactics.match_mp_tac(thm("zval")),@int.asm_arith_tac]),kind="theorem")
}
