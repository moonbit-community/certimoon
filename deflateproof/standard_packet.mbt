// One field stream, with no padding between the header, commands and
// EOB. Its total width is the price that won the block comparison.

///|
let packet_commands = "MAP(enc_token_word,\{fast_ts})"

///|
let packet_sign = "(\{emission_stop}+4)"

///|
let packet_contents = "APPEND(\{preamble_fields},\{payload_end})"

///|
let packet_all = "CONS((3,\{packet_sign}),\{packet_contents})"

///|
let packet_number = "FST(pack_fields(\{packet_all}))"

///|
let packet_size = "SND(pack_fields(\{packet_all}))"

///|
let packet_scope : String = hand_vars+"∀ pool : \{word_list}, "+preamble_vars

///|
let packet_inputs : Array[String] = hand_args+[fast_pool]+preamble_args

///|
let packet_condition : String = "\{hand_ready} && \{preamble_ok} && \{alpha_valid} && \{tariff_trees()} && "+
  "\{preamble_count} <= 384 && enc_covered(\{quote_count},\{candidate_tape},\{alpha_ll},\{alpha_dl})"

///|
let packet_supply = "enc_supply(\{packet_contents},\{check_ws},\{preamble_count},\{packet_commands},\{alpha_ll},\{alpha_dl},0,0,false,word(0),0,0)"

///|
let packet_ready : String = "\{packet_supply} && LENGTH(\{packet_contents}) <= \{writer_bound} && "+
  "packet_legal(\{packet_all}) && \{packet_size} == \{quote_rate}"

///|
let packet_inverse = "enc_std_fields(\{fast_ts},\{fast_stop},\{quote_rate},\{packet_number})"

///|
fn std_packet_proof() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let ip = fast_ip
  let p = fast_cursor
  let ll = alpha_ll
  let dl = alpha_dl
  let cl = alpha_cl
  let nc = check_nc
  let wire = fast_ts
  let last = fast_stop
  let fs = packet_all
  let shape = [check_ws,preamble_count,packet_commands,ll,dl]
  let token_args = [wire,fast_hist,nil]+shape+[fast_pool,"(NIL : \{word_list})",as_word(zero)]
  let r = "(\{p}+3+\{preamble_width})"
  let eob = "field_end(\{payload_tag},\{r})"
  let zeroes = [l("LENGTH_MAP"),@bool.conjunct1(l("APPEND")),@bool.conjunct1(l("LENGTH")),a("ADD_CLAUSES"),thm("enc_dynamic_cost")]
  let pair = [@pair.thm("FST"),@pair.thm("SND")]
  let _ = lemma("enc_dynamic_tag","∀ ip : \{bs}, ∀ p : Num, ∀ stop : Bool, fixed_field(ip,p,3,\{packet_sign}) → "+
    "in_bits(ip,p,3) && ((stream_bit(ip,p) == 1) == stop) && le_bits(ip,p+1,2) == 2",
    seq([rw([thm("fixed_field")]),gen(),@tactics.disch_then(@tactics.strip_assume_tac),
      @tactics.undisch_tac(tm("le_bits(\{ip},\{p},3) == \{packet_sign}")),
      @tactics.mp_tac(at("stream_bit_bound",[ip,p])),@class.asm_cases_tac(tm(last)),
      arw([arith("3 == SUC(2)"),thm("le_bits")]),@tactics.disch_tac,@tactics.disch_tac,
      have("le_bits(\{ip},\{p}+1,2) == 2",@int.asm_arith_tac),@int.asm_arith_tac]))
  let facts = seq([gen(),@tactics.disch_then(@tactics.strip_assume_tac),
    get_fact("enc_scan_finish",[fast_hist,xs,chunk,wire,fast_hist,nil,nil],tac=arw([l("REVERSE"),l("APPEND"),l("APPEND_NIL"),a("LE_REFL")])),
    get_fact("enc_preamble",preamble_args,tac=arw([])),
    get_fact("enc_end_fields",[ll],tac=seq([arw([thm("enc_in_tree")]),@int.asm_arith_tac])),
    get_fact("enc_codes_body_ok",token_args,tac=seq([arw([thm("enc_in_tree")]+zeroes),@int.asm_arith_tac])),
    both(zeroes)])
  let _ = lemma("enc_packet_priced",packet_scope+"\{packet_condition} → \{packet_ready}",
    seq([facts,get_fact("enc_supply_prefix",[preamble_fields]+shape+["0",payload_end],tac=arw([a("ADD_CLAUSES")])),
      have("\{packet_sign} < EXP(2,3)",seq([@class.asm_cases_tac(tm(last)),arw([]),calc(),rw([])])),
      have("packet_legal(\{fs})",seq([@simp.pure_once_rewrite_tac(ths([thm("packet_legal")])),arw([thm("packet_append")]+pair)])),
      @tactics.mp_tac(at("field_end_width",[fs,"0"])),
      arw([thm("field_end"),thm("field_end_append"),
        l("LENGTH_APPEND"),a("ADD_CLAUSES")]+pair),@int.asm_arith_tac]))
  let decode = "write_fields(\{fs},\{ip},\{p})"
  let _ = lemma("enc_packet_fields",packet_scope+"\{packet_condition} → \{packet_inverse}",
    seq([facts,get_fact("enc_packet_priced",packet_inputs,tac=arw([])),
      rw([thm("enc_std_fields"),thm("fixed_field")]),gen(),@tactics.disch_then(@tactics.strip_assume_tac),
      have(decode,seq([@tactics.mp_tac(at("pack_fields_inverse",[fs,ip,p,"0"])),arw([a("ADD_CLAUSES")])])),
      @tactics.undisch_tac(tm(decode)),@simp.pure_once_rewrite_tac(ths([thm("write_fields")])),arw([thm("write_fields_append"),thm("field_end_append")]+pair),
      @tactics.disch_then(@tactics.strip_assume_tac),get_fact("enc_dynamic_tag",[ip,p,last],tac=arw([])),
      have("\{r} <= 8*LENGTH(\{ip})",seq([both([thm("in_bits")]),@int.asm_arith_tac])),
      exs([ll,dl,nc,cl,r,eob]),asimp([]),@int.asm_arith_tac]),kind="theorem")
}
