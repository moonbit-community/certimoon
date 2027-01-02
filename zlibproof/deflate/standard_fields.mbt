// A canonical table cell is read in three different ways. Header preparation
// and pricing read the low byte. Run verification and emission mask and
// shift the whole word. Both views must recover the same width.

///|
fn std_field_access() -> Unit raise {
  let l = @lists.thm
  let w = @words.thm
  let a = @arith.thm
  let i = width_i
  let ws = code_words
  let ls = width_ls
  let x = "(x : Num)"
  let y = "(y : Num)"
  let v = as_word("word(\{x}+256*\{y})")
  let _ = lemma("enc_cell_byte","∀ i : Num, ∀ weights : \{word_list}, i < LENGTH(weights) → "+
    "EL(4*i,words_bytes(weights)) == word(val(EL(i,weights)))",
    seq([@nums.induct_tac,@lists.list_induct_tac,
      rw([l("LENGTH"),l("EL"),l("HD"),l("TL"),l("APPEND"),thm("words_bytes"),thm("enc_serial"),a("MULT_CLAUSES"),
        a("LT_SUC"),arith("∀ n : Num, !(n < 0)"),arith("∀ n : Num, n+4 == SUC(SUC(SUC(SUC(n))))"),
        arith("∀ n : Num, 4+n == SUC(SUC(SUC(SUC(n))))")]),strip(),@tactics.first_assum(@tactics.match_mp_tac),arw([])]))
  let mask = @equal.conv_rule(@calc_num.num_reduce_conv,
    @bool.ispecl(@list.List([tm(v),tm("8")]),@bool.conjunct1(w("WORD_AND_MASK_WORD"))))
  let _ = lemma("enc_cell_unpack","∀ x : Num, ∀ y : Num, x <= 15 && y < EXP(2,x) → "+
    "(word(val(\{v})) : Word[8]) == word(x) && word_and(\{v},word(255)) == word(x) && word_jushr(\{v},word(8)) == word(y)",
    seq([strip(),have("EXP(2,\{x}) <= EXP(2,15)",seq([rw([a("LE_EXP")]),@int.asm_arith_tac])),
      @tactics.pop_assum(t=>@tactics.mp_tac(t)),calc(),@tactics.disch_tac,
      have("\{x} < 256",@int.asm_arith_tac),rw([mask,w("word_jushr"),w("word_ushr"),w("DIMINDEX_32")]),
      val_words_tac(),calc(),asimp([thm("enc_backlog_byte"),a("MOD_MULT_ADD"),a("MOD_LT"),a("DIV_LT"),
        arith("!(256 == 0)"),a("ADD_CLAUSES")]),rw([])]))
  let k = "EL(\{i},\{ls})"
  let c = "dynamic_code(\{ls},\{i})"
  let _ = lemma("enc_field_access","∀ ls : List[Num], ∀ d : Num, ∀ allow : Bool, ∀ weights : \{word_list}, ∀ i : Num, "+
    "enc_shape(ls,d,allow) && d <= 15 && enc_coded(ls,LENGTH(ls),weights) && i < LENGTH(ls) → "+
    "\{k} <= d && \{c} < EXP(2,\{k}) && EL(i,weights) == enc_field_word(ls,i) && "+
    "word_and(EL(i,weights),word(255)) == word(\{k}) && word_jushr(EL(i,weights),word(8)) == word(\{c}) && "+
    "(word_zx(EL(4*i,words_bytes(weights))) : Word[32]) == word(\{k})",
    seq([rw([thm("enc_coded")]),strip(),get_fact("enc_code_depth",[ls,i,width_d,"(allow : Bool)"],tac=arw([])),
      have("\{c} < EXP(2,\{k})",rw([thm("dynamic_code"),thm("reverse_bits_bound")])),
      get_fact("enc_cell_unpack",[k,c]),get_fact("enc_cell_byte",[i,ws]),have("\{k} < 19",@int.asm_arith_tac),
      asimp([thm("enc_field_word"),thm("enc_cl_widen")])]),kind="theorem")
}
///|
let alpha_ll = "(ll : List[Num])"
///|
let alpha_dl = "(dl : List[Num])"
///|
let alpha_cl = "(cl : List[Num])"
