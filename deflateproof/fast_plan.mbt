// The matcher supplies a witness, not a canonical choice. Pricing and
// the bytes to be emitted are determined only after that witness is known.

///|
let plan_args : String = "∀ hist : \{bs}, ∀ xs : \{bs}, ∀ wire : \{bs}, ∀ carry : Num, ∀ rembits : Num, "+
  "∀ stop : Bool, ∀ ts : \{token_list}, ∀ next : \{bs}, ∀ y : Num, ∀ s : Num, "

///|
let plan_values : Array[String] = [fast_hist,xs,wire_bytes,wire_carry,wire_bits,fast_stop,fast_ts,packet_next,packet_y,packet_s]

///|
let fast_plan = "enc_plan(\{plan_values.join(",")})"

///|
let fast_rate = "enc_price(\{fast_ts})"

///|
let fast_choice = "fast_use_fixed(\{wire_bits},\{chunk},\{fast_rate})"

///|
let fast_bill = "fast_cost(\{fast_stop},\{wire_bits},\{chunk},\{fast_rate})"

///|
fn plan_rules() -> Unit raise {
  let env = [fast_seed_bytes,source,lead,wire_bytes,wire_carry,wire_bits,xs,packet_next,packet_y,packet_s,fast_stop]
  let w = wire_bytes
  let r = wire_bits
  let n = "\{r}+\{fast_rate}"
  let bits = "\{wire_carry}+EXP(2,\{r})*FST(pack_fields(fixed_block_fields(\{fast_stop},\{fast_ts})))"
  let packet = [w,n,bits,fast_stop,packet_next,packet_y,packet_s]
  let ok = "enc_scan(hist,xs,LENGTH(xs),ts) && \{chunk} <= 32768 && rembits < 8 && carry < EXP(2,rembits)"
  def("enc_plan","\{fast_plan} == (\{ok} && (if \{fast_choice} { enc_packet(\{packet.join(",")}) } "+
    "else { next == \{store_wire} && y == 0 && s == 0 }))")
  let _ = lemma("enc_packet_carry",packet_args+"\{packet_result} → s < 8 && y < EXP(2,s)",
    seq([gen(),rw([thm("enc_packet")]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      @class.asm_cases_tac(tm(fast_stop)),arw([]),calc(),rw([])]))
  let _ = lemma("enc_plan_bound",plan_args+"\{fast_plan} → LENGTH(ts) <= LENGTH(xs) && enc_price(ts) <= 1048586 && "+
    "LENGTH(next) == LENGTH(wire)+FST(\{fast_bill}) && s == SND(\{fast_bill}) && s < 8 && y < EXP(2,s) && "+
    "(stop → y == 0 && s == 0)",
    seq([gen(),rw([thm("enc_plan")]),@class.asm_cases_tac(tm(fast_choice)),arw([thm("fast_cost"),@pair.thm("FST"),@pair.thm("SND")]),
      @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),get_fact("enc_scan_size",[fast_hist,xs,chunk,fast_ts],tac=arw([])),
      @tactics.first(@list.List([
        solve(seq([get_fact("enc_packet_carry",packet,tac=arw([])),
          @tactics.mp_tac(at("enc_packet_size",packet)),arw([]),@class.asm_cases_tac(tm(fast_stop)),
          arw([@pair.thm("FST"),@pair.thm("SND")]),@int.asm_arith_tac])),
        seq([get_fact("enc_store_end",[w,r,store_joined,xs],tac=arw([])),arw([]),calc(),arw([])]),
      ]))]),kind="theorem")
  let more = "∀ seed : \{bs}, ∀ input : \{bs}, ∀ lead : \{bs}, ∀ past : \{bs}, "
  let hist = "APPEND(seed,lead) == APPEND(past,hist) && LENGTH(\{route_next}) <= \{source_len}"
  let _ = lemma("enc_plan_emitted",plan_args+more+"\{fast_plan} && \{hist} → \{wire_emit}",
    seq([gen(),rw([thm("enc_plan")]),@class.asm_cases_tac(tm(fast_choice)),arw([]),
      @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      @tactics.first(@list.List([
        solve(seq([@tactics.mp_tac(at("enc_emitted_fixed",env+[fast_ts,fast_hist,scan_past])),arw([])])),
        seq([@tactics.mp_tac(at("enc_emitted_stored",env[:7].to_owned()+[fast_stop])),arw([])]),
      ]))]),kind="theorem")
  let _ = lemma("enc_plan_continue",plan_args+more+"\{fast_plan} && \{hist} && \{wire_open} && !stop → "+
    "enc_prefix(seed,input,\{route_next},next,y,s)",
    seq([strip(),get_fact("enc_plan_emitted",plan_values+env[:3].to_owned()+[scan_past],
      tac=seq([@tactics.repeat_tac(@tactics.conj_tac),@tactics.first_assum(t=>@tactics.accept_tac(t))])),
      @tactics.mp_tac(at("enc_prefix_next",env)),@tactics.thenl(@tactics.ants_tac,@list.List([
        seq([@tactics.repeat_tac(@tactics.conj_tac),@tactics.first_assum(t=>@tactics.accept_tac(t))]),rw([])]))]),kind="theorem")
  let _ = lemma("enc_plan_complete",plan_args+more+"\{fast_plan} && \{hist} && \{wire_open} && stop && input == \{route_next} → "+
    "fast_wire(seed,input,next)",
    seq([strip(),get_fact("enc_plan_emitted",plan_values+env[:3].to_owned()+[scan_past],
        tac=seq([@tactics.repeat_tac(@tactics.conj_tac),@tactics.first_assum(t=>@tactics.accept_tac(t))])),
      get_fact("enc_plan_bound",plan_values,tac=@tactics.first_assum(t=>@tactics.accept_tac(t))),
      @tactics.undisch_then(tm("(stop : Bool) → (y : Num) == 0 && (s : Num) == 0"),t=>@tactics.mp_tac(t)),
      @tactics.thenl(@tactics.ants_tac,@list.List([arw([]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t))])),
      @tactics.mp_tac(at("enc_prefix_close",env)),@tactics.thenl(@tactics.ants_tac,@list.List([
        seq([@tactics.repeat_tac(@tactics.conj_tac),@tactics.first(@list.List([
          @tactics.first_assum(t=>@tactics.accept_tac(t)),@int.asm_arith_tac]))]),rw([])]))]),kind="theorem")
}
