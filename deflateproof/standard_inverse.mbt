// This predicate has no history or continuation parameters. A field writer
// can establish it solely from the bits in one validated dynamic packet.
// The scan supplies the history-dependent part of dynamic_block_inverse.

///|
fn std_dynamic_inverse() -> Unit raise {
  let l = @lists.thm
  let nums = "List[Num]"
  let ll = "(ll : \{nums})"
  let dl = "(dl : \{nums})"
  let cl = "(cl : \{nums})"
  let n = "(n : Num)"
  let p = fast_cursor
  let r = "(r : Num)"
  let z = "(z : Num)"
  let h = route_prior
  let next = route_history
  let fields = "enc_std_fields(\{fast_ts},\{fast_stop},\{std_rate},\{std_fields_value})"
  let field = "fixed_field(\{fast_ip},\{p},\{std_rate},\{std_fields_value})"
  let witness = "∃ ll : \{nums}, ∃ dl : \{nums}, ∃ n : Num, ∃ cl : \{nums}, ∃ r : Num, ∃ z : Num, "
  let emitted = "valid_litlen_tree(ll) && valid_distance_tree(dl) && in_bits(ip,p,3) && ((stream_bit(ip,p) == 1) == stop) && "+
    "le_bits(ip,p+1,2) == 2 && dynamic_header_fields(ip,p+3,n,cl,ll,dl,r) && p < r && r <= 8*LENGTH(ip) && "+
    "dynamic_payload(ts,ip,r,ll,dl,z) && dynamic_symbol(ip,z,ll,256) && z+EL(256,ll) == p+rate"
  def("enc_std_fields","\{fields} == (∀ ip : \{bs}, ∀ p : Num, \{field} → (\{witness}\{emitted}))")
  let args = [fast_ip,p,fast_seed_bytes,h,fast_stop,ll,dl,source,n,cl,r,fast_ts,z,"(k : Num)","(q : Num)"]
  let _ = lemma("enc_std_dynamic_inverse",hand_vars+"∀ rate : Num, ∀ packed : Num, "+
    "\{hand_scan} && \{fields} → \{std_dynamic}",
    seq([rw([thm("enc_std_dynamic"),thm("enc_std_transition")]),strip(),
      @tactics.undisch_then(tm(fields),t=>@tactics.mp_tac(specialize(@simp.pure_rewrite_rule(ths([thm("enc_std_fields")]))(t),[fast_ip,p]))),
      @tactics.thenl(@tactics.ants_tac,@list.List([use_hypotheses(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t))])),
      get_fact("enc_scan_finish",[fast_hist,xs,chunk,fast_ts,fast_seed_bytes,h,scan_past],
        tac=arw([l("REVERSE_REVERSE"),@arith.thm("LE_REFL")])),
      have("LENGTH(\{next}) <= \{source_len}",seq([both([l("LENGTH_APPEND"),l("LENGTH_REVERSE")]),@int.asm_arith_tac])),
      exs(["SUC(LENGTH(\{fast_ts})+(k : Num))"]),@tactics.mp_tac(at("dynamic_block_inverse",args)),arw([])]),kind="theorem")
  let _ = lemma("enc_std_accept",std_plan_args+"∀ ts : \{token_list}, ∀ packed : Num, "+
    "\{hand_scan} && \{fields} && \{wire_carry} < EXP(2,\{wire_bits}) && "+
    "standard_type(true,rembits,LENGTH(xs),enc_price(ts),rate) == 2 && enc_packet(\{std_packet_args.join(",")}) → \{std_plan}",
    seq([gen(),rw([thm("enc_std_plan"),thm("standard_dynamic_choice")]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      @tactics.disj2_tac,exs([std_fields_value]),arw([thm("fast_use_fixed")]),
      @tactics.mp_tac(at("enc_std_dynamic_inverse",hand_args+[std_rate,std_fields_value])),arw([])]),kind="theorem")
}
