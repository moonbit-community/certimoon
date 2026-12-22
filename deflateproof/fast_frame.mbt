// Carry bytes belong to the raw stream. Factor the already emitted
// frame header out of the block plan before using the stream invariant.

///|
let framed_wire = "APPEND(\{head},\{wire_bytes})"

///|
let framed_plan : String = fast_plan.replace_all(old=wire_bytes,new=framed_wire)

///|
fn frame_plan_rules() -> Unit raise {
  let app = @equal.gsym(@lists.thm("APPEND_ASSOC"))
  let out = "(out : \{bs})"
  let p = "APPEND(\{wire_bytes},flush_bytes(DIV(\{hand_count},8),\{hand_whole}))"
  let c = "(c : Num)"
  let r = "(r : Num)"
  let fixed = "(if \{fast_stop} && !(\{r} == 0) { APPEND(\{p},[word(\{c})]) } else { \{p} })"
  let _ = lemma("enc_plan_header",plan_args+"∀ head : \{bs}, \{framed_plan} → "+
    "(∃ out : \{bs}, next == APPEND(head,out) && \{fast_plan.replace_all(old=packet_next,new=out)})",
    @tactics.thenl(seq([gen(),@class.asm_cases_tac(tm(fast_choice)),arw([thm("enc_plan"),thm("enc_packet"),thm("enc_pending")]),
      @tactics.disch_then(t=>@tactics.strip_assume_tac(t))]),@list.List([
      seq([exs([fixed]),@tactics.thenl(@tactics.conj_tac,@list.List([
        seq([@class.asm_cases_tac(tm("\{fast_stop} && !(\{r} == 0)")),
          both([app]),arw([app])]),
        seq([@tactics.repeat_tac(@tactics.conj_tac),
          @tactics.first(@list.List([solve(use_hypotheses()),seq([exs([p,c,r]),arw([app])])]))]),
      ]))]),
      seq([exs([store_wire]),arw([@equal.gsym(thm("enc_pad_front")),app])]),
    ])))
  let _ = lemma("enc_stream_progress",fast_loop_vars+"\{fast_loop_pre} → "+
    "input == APPEND(lead,xs) && \{source_len} == \{start}+\{chunk} && (!(\{start} == 0) → 32768 <= \{start}) && "+
    "rembits < 8 && carry < EXP(2,rembits)",
    seq([rw([thm("enc_stream"),thm("enc_budget")]),strip(),arw([@lists.thm("LENGTH_APPEND")]),@int.asm_arith_tac]))
}

///|
let seed_len = "LENGTH(\{fast_seed_bytes})"

///|
let seed_mem = "pts(val(\{hp}),\{fast_seed_bytes})"

///|
let active_ptr : String = span_pointer(seed_len,start)

///|
let fast_unused = "enc_unused(\{hp},\{fast_seed_bytes},\{src},\{lead},\{xs})"

///|
let active_mem = "pts(val(\{active_ptr}),\{window_data})"

///|
let block_mem_span = "pts(val(\{here}),\{part})"

///|
let seed_ok = "\{seed_len} < 2147483648 && val(\{hp})+\{seed_len} <= 4294967296"

///|
let active_span_args : Array[String] = [hp,fast_seed_bytes,src,source,lead,xs]

///|
fn frame_span_rules() -> Unit raise {
  let rest_mem = "pts(val(\{here})+\{plen},\{rest})"
  let prior = "pts(val(\{src}),\{lead})"
  let keep = "(if \{start} == 0 { star(pts(val(\{hp}),take(\{seed_len}-32768,\{fast_seed_bytes})),\{prior}) } "+
    "else { star(\{seed_mem},pts(val(\{src}),take(\{start}-32768,\{lead}))) })"
  def("enc_unused","\{fast_unused} == star(\{keep},\{rest_mem})")
  let owned = "star(\{seed_mem},\{source_mem})"
  let _ = lemma("enc_active_span","∀ hp : Word[32], ∀ seed : \{bs}, ∀ src : Word[32], ∀ input : \{bs}, ∀ lead : \{bs}, ∀ xs : \{bs}, "+
    "\{seed_ok} && \{source_ok} && input == APPEND(lead,xs) → "+
    "val(\{active_ptr})+LENGTH(\{window_data}) <= 4294967296 && val(\{here})+\{plen} <= 4294967296 && "+
    "\{owned} == star(\{active_mem},star(\{block_mem_span},\{fast_unused}))",
    seq([gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),get_fact("enc_span",[src,source,lead,xs],tac=use_hypotheses()),
      have("val(\{src})+\{start} <= 4294967296",seq([have("\{source_len} == \{start}+\{chunk}",arw([@lists.thm("LENGTH_APPEND")])),@int.asm_arith_tac])),
      @class.asm_cases_tac(tm("\{start} == 0")),rw([thm("enc_unused"),thm("enc_window")]),
      @tactics.first(@list.List([
        solve(seq([get_fact("enc_window_slice",[hp,fast_seed_bytes]),arw(star_rules())])),
        seq([get_fact("enc_window_slice",[src,lead]),arw(star_rules())]),
      ]))]))
}
