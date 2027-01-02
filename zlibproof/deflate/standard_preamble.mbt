// A prefix of header cells is consumed before the first token. The
// cursor advances one word per field, regardless of the bit width.

///|
fn prefix_supply(fs : String,i : String) -> String {
  "enc_supply("+([fs]+supply_globals+[i,"0","false",as_word(zero),"0","0"]).join(",")+")"
}
///|
fn preamble_start() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let vs = "∀ fields : \{fast_fields_ty}, ∀ ws : \{word_list}, ∀ off : Num, "
  let b = "(b : Num)"
  let fs = stream_fields
  let _ = lemma("enc_cells_cons",vs+"∀ h : (Num,Num), enc_fields_at(ws,off,CONS(h,fields)) == "+
    "(FST(h) <= 15 && EL(off,ws) == word(FST(h)+256*SND(h)) && enc_fields_at(ws,off+1,fields))",
    seq([rw([thm("enc_fields_at"),l("LENGTH")]),gen(),
      @tactics.thenl(@tactics.eq_tac,@list.List([
        seq([@tactics.disch_tac,@tactics.first_assum(t=>@tactics.mp_tac(@bool.spec(tm("0"),t))),
          rw([l("EL"),l("HD"),a("ADD_CLAUSES"),arith("∀ n : Num, 0 < SUC(n)")]),@tactics.disch_then(@tactics.strip_assume_tac),
          arw([]),gen(),@tactics.first_assum(t=>@tactics.mp_tac(@bool.spec(tm("SUC(\{b})"),t))),
          rw([l("EL"),l("TL"),a("LT_SUC"),arith("∀ i : Num, ∀ j : Num, i+SUC(j) == i+1+j")])]),
        seq([@tactics.disch_then(@tactics.strip_assume_tac),gen(),@tactics.struct_cases_tac(@bool.spec(tm(b),@nums.thm("num_CASES"))),
          arw([l("EL"),l("HD"),l("TL"),a("LT_SUC"),a("ADD_CLAUSES"),arith("∀ i : Num, ∀ j : Num, i+SUC(j) == i+1+j")]),
          strip(),asimp([arith("∀ i : Num, ∀ j : Num, SUC(i+j) == i+1+j")])]),
      ]))]))
  let _ = lemma("enc_cells_append",vs+"∀ tail : \{fast_fields_ty}, enc_fields_at(ws,off,fields) && enc_fields_at(ws,off+LENGTH(fields),tail) → "+
    "enc_fields_at(ws,off,APPEND(fields,tail))",
    seq([@lists.list_induct_tac,rw([thm("enc_cells_cons"),l("APPEND"),l("LENGTH"),a("ADD_CLAUSES")]),
      strip(),arw([]),@tactics.first_assum(@tactics.match_mp_tac),arw([arith("∀ i : Num, ∀ j : Num, i+1+j == SUC(i+j)")])]))
  let idx = supply_h
  let current = prefix_supply("APPEND(\{fs},\{feed_tail})",idx)
  let _ = lemma("enc_supply_prefix","∀ fields : \{fast_fields_ty}, "+body_tables+"∀ idx : Num, ∀ tail : \{fast_fields_ty}, "+
    "packet_legal(fields) && enc_fields_at(headerw,idx,fields) && idx+LENGTH(fields) == numhdr && "+
    prefix_supply(feed_tail,supply_limit)+" → \{current}",
    @tactics.thenl(@lists.list_induct_tac,@list.List([
      seq([rw([l("APPEND"),l("LENGTH"),a("ADD_CLAUSES")]),strip(),@logic.subst_only("idx"),arw([])]),
      seq([gen(),rw([l("APPEND"),l("LENGTH"),thm("packet_legal"),thm("enc_cells_cons")]),@tactics.disch_then(@tactics.strip_assume_tac),
        have("\{idx} < \{supply_limit} && idx <= numhdr",@int.asm_arith_tac),@logic.split_conjs(),
        arw([thm("enc_supply"),arith("∀ i : Num, 0 <= i")]),
        @tactics.first_assum(@tactics.match_mp_tac),arw([]),@int.asm_arith_tac]),
    ])))
}
