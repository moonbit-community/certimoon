// The field loop starts after the shared three-bit header. Its target
// includes all complete bytes, with one slot reserved for BFINAL when
// the last byte is partial.

///|
let hand_count = "(\{wire_bits}+\{fast_rate})"

///|
let hand_fields = "APPEND(token_stream(\{fast_ts}),\{feed_end})"

///|
let hand_tag = "(\{store_bit}+2)"

///|
let hand_bits = "(\{wire_carry}+EXP(2,\{wire_bits})*\{hand_tag})"

///|
let hand_whole = "(\{wire_carry}+EXP(2,\{wire_bits})*FST(pack_fields(fixed_block_fields(\{fast_stop},\{fast_ts}))))"

///|
let hand_vars : String = "∀ hist : \{bs}, ∀ xs : \{bs}, ∀ wire : \{bs}, ∀ carry : Num, ∀ rembits : Num, "+
  "∀ stop : Bool, ∀ ts : \{token_list}, "

///|
let hand_args : Array[String] = [fast_hist,xs,wire_bytes,wire_carry,wire_bits,fast_stop,fast_ts]

///|
let hand_scan = "enc_scan(\{fast_hist},\{xs},\{chunk},\{fast_ts})"

///|
let hand_ready = "\{hand_scan} && \{chunk} <= 32768 && rembits < 8 && carry < EXP(2,rembits)"

///|
fn handoff_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let n = packet_n
  let x = packet_x
  let w = wire_bytes
  let r = wire_bits
  let c = wire_carry
  let last = fast_stop
  let b = "(space : Num)"
  let count = "DIV(\{n},8)"
  let bits = "MOD(\{n},8)"
  let base = "EXP(2,8*\{count})"
  let rem = "DIV(\{x},\{base})"
  let size = "(if \{last} { DIV(\{n}+7,8) } else { \{count} })"
  let div8 = (m : String)=>@tactics.mp_tac(@bool.ispecl(@list.List([tm(m),tm("8")]),a("DIVISION")))
  let _ = lemma("enc_drain_capacity","∀ wire : \{bs}, ∀ n : Num, ∀ x : Num, ∀ stop : Bool, ∀ space : Num, "+
    "x < EXP(2,n) && LENGTH(wire)+\{size} <= space → "+
    "(∃ p : \{bs}, ∃ y : Num, ∃ s : Num, enc_pending(wire,n,x,p,y,s) && s < 8 && y < EXP(2,s) && "+
    "LENGTH(p) <= space && (stop && !(s == 0) → LENGTH(p) < space))",
    seq([strip(),exs(["APPEND(\{w},flush_bytes(\{count},\{x}))",rem,bits]),
      rw([thm("enc_pending"),l("LENGTH_APPEND"),thm("flush_bytes_length")]),
      have("\{rem} < EXP(2,\{bits})",seq([asimp([a("RDIV_LT_EQ"),a("EXP_EQ_0"),arith("!(2 == 0)"),@equal.gsym(a("EXP_ADD"))]),
        have("\{bits}+8*\{count} == \{n} && 8*\{count}+\{bits} == \{n}",seq([div8(n),@int.arith_tac])),
        @logic.split_conjs(),arw([])])),
      @tactics.undisch_tac(tm("LENGTH(\{w})+\{size} <= \{b}")),@class.asm_cases_tac(tm(last)),div8(n),div8("\{n}+7"),arw([]),@int.asm_arith_tac]))
  let prev = feed_prev
  let p = "(p : \{bs})"
  let y = packet_y
  let s = packet_s
  let ready = "enc_backlog(\{w},\{r}+3,\{hand_bits},\{hand_fields},\{p},\{y},\{s})"
  let fs = "fixed_block_fields(\{last},\{fast_ts})"
  let packet = "enc_pending(\{w},\{hand_count},\{hand_whole},\{p},\{y},\{s})"
  let _ = lemma("enc_header_backlog","∀ wire : \{bs}, ∀ carry : Num, ∀ rembits : Num, ∀ stop : Bool, ∀ ts : \{token_list}, "+
    "∀ p : \{bs}, ∀ y : Num, ∀ s : Num, \{packet} == \{ready}",
    seq([gen(),@tactics.mp_tac(at("enc_fixed_width",[last,fast_ts])),
      @tactics.disch_then(t=>rw([@equal.gsym(t),@equal.gsym(thm("enc_backlog"))])),
      @class.asm_cases_tac(tm(last)),arw([thm("fixed_block_fields"),thm("enc_backlog_push")]),calc(),rw([])]))
  let bytes = "(if \{last} && !(\{s} == 0) { APPEND(\{p},[word(\{y})]) } else { \{p} })"
  let cy = "(if \{last} { 0 } else { \{y} })"
  let cr = "(if \{last} { 0 } else { \{s} })"
  let plan = "enc_plan(\{(hand_args+[bytes,cy,cr]).join(",")})"
  let _ = lemma("enc_writer_target",hand_vars+"∀ space : Num, ∀ prev : Word[32], \{hand_ready} && \{fast_choice} && "+
    "LENGTH(wire)+FST(\{fast_bill}) <= space → "+
    "enc_feed(enc_passes(ts),MAP(enc_token_word,ts),0,false,prev,\{hand_fields}) && "+
    "enc_passes(ts) <= 2*LENGTH(MAP(enc_token_word,ts))+1 && "+
    "(∃ p : \{bs}, ∃ y : Num, ∃ s : Num, \{ready} && LENGTH(p) <= space && "+
    "(stop && !(s == 0) → LENGTH(p) < space) && \{plan})",
    seq([gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      get_fact("enc_scan_finish",[fast_hist,xs,chunk,fast_ts,fast_hist,nil,nil],tac=arw([l("REVERSE"),l("APPEND"),l("APPEND_NIL"),a("LE_REFL")])),
      get_fact("fixed_block_legal",[fast_ts,fast_hist,nil,last],tac=arw([])),
      get_fact("pack_fields_bound",[fs],tac=arw([])),
      get_fact("enc_feed_tokens",[fast_ts,fast_hist,nil,"(NIL : \{word_list})",prev],tac=arw([])),
      @tactics.assume_tac(at("enc_passes_bound",[fast_ts])),
      both([thm("enc_fixed_width"),l("APPEND"),l("LENGTH"),l("LENGTH_MAP")]),
      get_fact("append_bits_bound",[r,fast_rate,c,"FST(pack_fields(\{fs}))"],tac=arw([])),
      get_fact("enc_drain_capacity",[w,hand_count,hand_whole,last,b],
        tac=seq([@class.asm_cases_tac(tm(last)),
          @tactics.undisch_tac(tm("LENGTH(\{w})+FST(\{fast_bill}) <= \{b}")),
          arw([thm("fast_cost"),@pair.thm("FST")])])),
      arw([]),exs([p,y,s]),arw([@equal.gsym(thm("enc_header_backlog")),thm("enc_plan"),thm("enc_packet")]),
      exs([p,y,s]),arw([])]),kind="theorem")
}
