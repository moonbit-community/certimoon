// A prefix of header cells is consumed before the first token. The
// cursor advances one word per field, regardless of the bit width.

///|
let preamble_count = "(\{check_nc}+1+\{check_nr})"

///|
let preamble_lo = "(LENGTH(\{alpha_ll})-257)"

///|
let preamble_mid = "(LENGTH(\{alpha_dl})-1)"

///|
let preamble_hi = "(\{check_nc}-4)"

///|
let preamble_value = "(\{preamble_lo}+32*(\{preamble_mid}+32*\{preamble_hi}))"

///|
let preamble_fields = "CONS((14,\{preamble_value}),APPEND(\{column_list},\{stream_fields}))"

///|
let preamble_width = "(14+3*\{check_nc}+\{stream_total})"

///|
let preamble_vars = "∀ ll : List[Num], ∀ dl : List[Num], ∀ cl : List[Num], ∀ nc : Num, ∀ nr : Num, ∀ ws : \{word_list}, ∀ total : Num, ∀ fields : \{fast_fields_ty}, "

///|
let preamble_args : Array[String] = [alpha_ll,alpha_dl,alpha_cl,check_nc,check_nr,check_ws,stream_total,stream_fields]

///|
let preamble_sizes = "257 <= LENGTH(\{alpha_ll}) && LENGTH(ll) <= 286 && 1 <= LENGTH(\{alpha_dl}) && LENGTH(dl) <= 30 && 4 <= \{check_nc} && nc <= 19"

///|
let preamble_ok : String = "\{preamble_sizes} && valid_code_tree(\{alpha_cl}) && \{record_cl} && \{quote_hdr(check_ws)} && \{check_output}"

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

///|
let preamble_info : String = "LENGTH(\{preamble_fields}) == \{preamble_count} && packet_legal(\{preamble_fields}) && "+
  "enc_fields_at(\{check_ws},0,\{preamble_fields}) && (∀ p : Num, field_end(\{preamble_fields},p) == p+\{preamble_width}) && "+
  "(∀ ip : \{bs}, ∀ p : Num, p+\{preamble_width} <= 8*LENGTH(ip) && write_fields(\{preamble_fields},ip,p) → "+
  "dynamic_header_fields(ip,p,\{check_nc},\{alpha_cl},\{alpha_ll},\{alpha_dl},p+\{preamble_width}))"

///|
fn preamble_rules() -> Unit raise {
  let a = @arith.thm
  let l = @lists.thm
  let pair = [@pair.thm("FST"),@pair.thm("SND")]
  let cl = alpha_cl
  let nc = check_nc
  let ws = check_ws
  let fields = preamble_fields
  let p = fast_cursor
  let ip = fast_ip
  let f = "fixed_field(ip,p,14,\{preamble_value})"
  let lo = preamble_lo
  let mid = preamble_mid
  let hi = preamble_hi
  let rest = "(\{mid}+32*\{hi})"
  let _ = lemma("enc_counts_read","∀ ll : List[Num], ∀ dl : List[Num], ∀ nc : Num, ∀ ip : \{bs}, ∀ p : Num, "+
    "\{preamble_sizes} && \{f} → fixed_field(ip,p,5,\{lo}) && fixed_field(ip,p+5,5,\{mid}) && fixed_field(ip,p+10,4,\{hi})",
    seq([strip(),get_fact("enc_fixed_split",[ip,p,"5","9",lo,rest],tac=seq([calc(),arw([]),@int.asm_arith_tac])),
      get_fact("enc_fixed_split",[ip,"\{p}+5","5","4",mid,hi],tac=seq([calc(),arw([]),@int.asm_arith_tac])),
      both([arith("∀ x : Num, x+5+5 == x+10")]),arw([])]))
  let arr = "enc_fields_at(\{ws},1,APPEND(\{column_list},\{stream_fields}))"
  let size = "LENGTH(\{fields}) == \{preamble_count}"
  let _ = lemma("enc_preamble",preamble_vars+"\{preamble_ok} → \{preamble_info}",
    seq([gen(),@tactics.disch_then(@tactics.strip_assume_tac),
      get_fact("enc_column_fields",[cl,nc,ws],tac=arw([])),
      have(arr,seq([@tactics.match_mp_tac(thm("enc_cells_append")),arw([arith("∀ x : Num, 1+x == x+1")])])),
      have(size,seq([arw([l("LENGTH"),l("LENGTH_APPEND")]),@int.asm_arith_tac])),
      have("\{preamble_value} < EXP(2,14)",seq([calc(),@int.asm_arith_tac])),
      arw([thm("packet_legal"),thm("packet_append"),thm("enc_cells_cons"),a("ADD_CLAUSES"),arith("14 <= 15"),
        thm("field_end"),thm("field_end_append"),thm("write_fields"),thm("write_fields_append")]+pair),
      @tactics.try_tac(@tactics.conj_tac),@tactics.try_tac(solve(seq([gen(),@int.asm_arith_tac]))),
      strip(),get_fact("enc_counts_read",[alpha_ll,alpha_dl,nc,ip,p],tac=arw([])),
      both([l("LENGTH_APPEND")]),arw([thm("dynamic_header_fields"),thm("in_bits"),a("ADD_ASSOC")]),
      asimp([a("ADD_ASSOC")]),@int.asm_arith_tac]),kind="theorem")
}
