///|
fn gate_rules() -> Unit raise {
  let vars = "∀ input : \{bs}, ∀ nw : Word[32], "
  let all = vars+"∀ seed : \{bs}, ∀ has : Word[32], "
  let ok = lemma("zvalid_window",
    "∀ input : \{bs}, zheader_valid(input) → 2 <= LENGTH(input) && zwindow(input) <= 32768",
    seq([rw(["zheader_valid","zwindow"].map(thm)),strip(),
      @tactics.mp_tac(at("zwindow_word",["EL(0,\{source})"])),arw([@equal.gsym(thm("zbyte"))]),
      strip(),arw([])]))
  let _ = lemma("zhead_fdict",vars+"(\{head_result} == word(4294967293)) == \{need}",
    seq([gen(),@tactics.mp_tac(specialize(ok,[source])),
      @class.asm_cases_tac(tm("zheader_valid(\{source})")),
      @class.asm_cases_tac(tm("has_dictionary(\{source})")),
      @class.asm_cases_tac(tm("\{size} < 4096")),
      arw(["zhead","zearly","zready","zneed","zmember_ret","zkind"].map(thm)),
      calc(),rw([@equal.gsym(@words.thm("VAL_EQ"))]),strip(),val_words_tac(),@int.asm_arith_tac]))
  let _ = lemma("zgate_bounds",all+"\{active} → \{gate} == word(zwindow(input)) && \{dict_start} <= LENGTH(input) && zwindow(input) <= 32768 && !\{pending} && !(\{size} < 4096)",
    seq([gen(),@tactics.thenl(@class.asm_cases_tac(tm(need)),@list.List([
      seq([
        have("!\{ready}",seq([both(["zready","zneed"].map(thm)),@logic.split_conjs(),arw([])])),
        arw(["zgate","zorigin","zpending","zactive"].map(thm)),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),arw([thm("zid_result")]),
        both([thm("zneed")]),@logic.split_conjs(),@tactics.mp_tac(specialize(ok,[source])),arw([]),@int.asm_arith_tac,
      ]),
      seq([
        arw(["zgate","zorigin","zpending","zactive"].map(thm)),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),arw([thm("zhead")]),
        both([thm("zready")]),@logic.split_conjs(),@tactics.mp_tac(specialize(ok,[source])),arw([]),@int.asm_arith_tac,
      ]),
    ]))]))
  let _ = lemma("zgate_sign",all+"word_ilt(\{gate},word(0)) == !\{active}",
    seq([gen(),@class.asm_cases_tac(tm(need)),
      arw(["zactive","zgate","zhead_sign"].map(thm)),
      have("!\{ready}",seq([both(["zready","zneed"].map(thm)),@logic.split_conjs(),arw([])])),
      have("zheader_valid(\{source})",seq([both([thm("zneed")]),@logic.split_conjs(),arw([])])),
      get_fact("zvalid_window",[source],tac=arw([])),
      have("zwindow(\{source}) < 2147483648",@int.asm_arith_tac),
      arw([thm("zid_result")]),@tactics.repeat_tac(@class.cond_cases_tac),
      asimp([thm("zsmall_sign")]),@tactics.conv_tac(@words.word_reduce_conv),arw([])]))
  def("zunused","zunused(input,size,\{seed}) == (if zneed(input,size) { NIL } else { seed })")
  let _ = lemma("zseed_regions",
    "∀ dp : Word[32], ∀ input : \{bs}, ∀ nw : Word[32], ∀ seed : \{bs}, ∀ fr : \{hprop}, star(pts(val(dp),\{history_seed}),star(pts(val(dp),zunused(input,val(nw),seed)),fr)) == star(pts(val(dp),seed),fr)",
    seq([gen(),@class.asm_cases_tac(tm(need)),arw(["zseed","zunused","pts_nil","star_emp_l"].map(thm))]))
  let _ = lemma("zcheck_sign",
    "∀ out : \{bs}, ∀ tag : Word[32], LENGTH(out) < 2147483648 → (word_ilt(zcheck(out,tag),word(0)) == !(tag == word(adler32(out))))",
    seq([strip(),rw([thm("zcheck")]),@class.cond_cases_tac,asimp([thm("zsmall_sign")]),
      @tactics.conv_tac(@words.word_reduce_conv),arw([])]))
  let _ = lemma("zshort_signed",
    "∀ n : Num, n < 2147483648 → (word_ilt((word(n) : Word[32]),word(6)) == (n < 6))",
    seq([strip(),rw([@words.thm("WORD_ILT")]),
      have("ival((word((n : Num)) : Word[32])) == int_of_num(val((word(n) : Word[32])))",
        seq([@tactics.match_mp_tac(@words.thm("IVAL_EQ_VAL")),rw([@words.thm("DIMINDEX_32")]),calc(),val_words_tac(),@int.asm_arith_tac])),
      arw([]),@tactics.conv_tac(@words.word_reduce_conv),val_words_tac(),@int.asm_arith_tac]))
}
