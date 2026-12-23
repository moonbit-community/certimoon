// Reserve the final partial byte only for BFINAL. The witnesses here
// serve both the machine contract and the decoder-facing block plan.

///|
let target_names : Array[String] = ["stream : \{fast_fields_ty}","p : \{bs}","y : Num","s : Num"]

///|
let target_vars : Array[String] = target_names.map(v=>"(\{v})")

///|
let target_prefix = "(p : \{bs})"

///|
let target_stream = "(stream : \{fast_fields_ty})"

///|
let target_flush = "(\{fast_stop} && !(\{packet_s} == 0))"

///|
let target_written = "(if \{target_flush} { APPEND(\{target_prefix},[(word(\{packet_y}) : Word[8])]) } else { \{target_prefix} })"

///|
let target_y = "(if \{fast_stop} {0} else {\{packet_y}})"

///|
let target_s = "(if \{fast_stop} {0} else {\{packet_s}})"

///|
let target_plan_args : Array[String] = hand_args[:6].to_owned()+[quote_rate,target_written,target_y,target_s]

///|
let target_plan = "enc_std_plan(\{target_plan_args.join(",")})"

///|
let target_start = "(\{wire_carry}+EXP(2,\{wire_bits})*\{packet_sign})"

///|
let target_pending = "enc_backlog(\{wire_bytes},\{wire_bits}+3,\{target_start},\{target_stream},\{target_prefix},\{packet_y},\{packet_s})"

///|
let target_state : String = packet_supply.replace_all(old=packet_contents,new=target_stream)+" && "+
  "LENGTH(\{target_stream}) <= \{writer_bound} && \{target_pending} && LENGTH(\{target_prefix}) <= \{cap} && "+
  "(\{target_flush} → LENGTH(\{target_prefix}) < \{cap}) && \{target_plan}"

///|
fn std_target() -> Unit raise {
  let r = wire_bits
  let c = wire_carry
  let n = "(\{r}+\{quote_rate})"
  let x = "(\{c}+EXP(2,\{r})*\{packet_number})"
  let w = wire_bytes
  let p = target_prefix
  let y = packet_y
  let s = packet_s
  let last = fast_stop
  let pending = "enc_pending(\{w},\{n},\{x},\{p},\{y},\{s})"
  let start = target_pending.replace_all(old=target_stream,new=packet_contents)
  let _ = lemma("enc_emission_target",packet_scope+"∀ buf : \{bs}, \{packet_condition} && "+
    "standard_type(true,\{wire_bits},\{chunk},enc_price(\{fast_ts}),\{quote_rate}) == 2 && \{quote_room} → "+
    "("+target_names.map(v=>"∃ \{v}, ").join("")+target_state+")",
    seq([gen(),@tactics.disch_then(@tactics.strip_assume_tac),
      get_fact("enc_packet_priced",packet_inputs,tac=arw([])),get_fact("enc_packet_fields",packet_inputs,tac=arw([])),
      get_fact("pack_fields_bound",[packet_all],tac=arw([])),
      get_fact("append_bits_bound",[r,quote_rate,c,packet_number],tac=seq([
        @tactics.undisch_tac(tm("\{packet_number} < EXP(2,\{packet_size})")),arw([])])),
      get_fact("enc_drain_capacity",[w,n,x,last,cap],tac=seq([both([thm("standard_dynamic_choice")]),@logic.split_conjs(),@class.asm_cases_tac(tm(last)),@tactics.undisch_tac(tm(quote_room)),
        arw([thm("fast_cost"),thm("fast_use_fixed"),@pair.thm("FST")])])),
      have(start,seq([@tactics.undisch_tac(tm(pending)),
        @tactics.mp_tac(@kernel.assume_rule(tm("\{packet_size} == \{quote_rate}"))),
        @tactics.disch_then(t=>rw([@equal.gsym(t),@equal.gsym(thm("enc_backlog")),thm("enc_backlog_push")]))])),
      exs([packet_contents,p,y,s]),arw([]),
      @tactics.match_mp_tac(at("enc_std_accept",target_plan_args+[fast_ts,packet_number])),
      arw([thm("enc_packet")]),exs([p,y,s]),arw([])]),kind="theorem")
}
