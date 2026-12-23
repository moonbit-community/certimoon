// An entire packet can leave a carry between blocks. At BFINAL the
// extra zero padding affects the returned length but not the bit cursor.

///|
let packet_n = "(n : Num)"

///|
let packet_x = "(x : Num)"

///|
let packet_y = "(y : Num)"

///|
let packet_s = "(s : Num)"

///|
let packet_next = "(next : \{bs})"

///|
let packet_args = "∀ wire : \{bs}, ∀ n : Num, ∀ x : Num, ∀ stop : Bool, ∀ next : \{bs}, ∀ y : Num, ∀ s : Num, "

///|
let packet_result = "enc_packet(\{wire_bytes},\{packet_n},\{packet_x},\{fast_stop},\{packet_next},\{packet_y},\{packet_s})"

///|
fn packet_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let w = wire_bytes
  let n = packet_n
  let x = packet_x
  let p = "(p : \{bs})"
  let c = "(c : Num)"
  let r = "(r : Num)"
  let pending = "enc_pending(\{w},\{n},\{x},\{p},\{c},\{r})"
  let guard_ = "\{fast_stop} && !(r == 0)"
  def("enc_packet","\{packet_result} == (∃ p : \{bs}, ∃ c : Num, ∃ r : Num, \{pending} && r < 8 && c < EXP(2,r) && "+
    "next == (if \{guard_} { APPEND(p,[word(c)]) } else { p }) && "+
    "y == (if stop { 0 } else { c }) && s == (if stop { 0 } else { r }))")
  let div8 = (m : String)=>@tactics.mp_tac(@bool.ispecl(@list.List([tm(m),tm("8")]),a("DIVISION")))
  let _ = lemma("enc_packet_size",packet_args+"\{packet_result} → "+
    "LENGTH(next) == LENGTH(wire)+(if stop { DIV(n+7,8) } else { DIV(n,8) }) && "+
    "s == (if stop { 0 } else { MOD(n,8) }) && (stop → y == 0)",
    seq([gen(),rw([thm("enc_packet"),thm("enc_pending")]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      subst_vars(),@class.asm_cases_tac(tm(fast_stop)),@class.asm_cases_tac(tm("MOD(\{n},8) == 0")),
      arw([l("LENGTH_APPEND"),l("LENGTH"),thm("flush_bytes_length")]),div8(n),div8("\{n}+7"),@int.asm_arith_tac]))
  let given = "enc_seen(\{fast_ip},APPEND(\{wire_front},\{p}),\{c},\{r})"
  let app = @equal.gsym(l("APPEND_ASSOC"))
  let seen = "enc_seen(\{fast_ip},\{wire_pref},\{x},\{n})"
  let _ = lemma("enc_packet_read",packet_args+"∀ front : \{bs}, ∀ ip : \{bs}, "+
    "\{packet_result} && \{wire_after} → \{seen}",
    seq([gen(),rw([thm("enc_packet")]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      have(given,seq([@tactics.undisch_tac(tm(wire_after)),@class.asm_cases_tac(tm(fast_stop)),arw([]),
        @class.asm_cases_tac(tm("\{r} == 0")),arw([]),@tactics.disch_tac,
        @tactics.first(@list.List([
          solve(seq([have("\{c} == 0",seq([@tactics.undisch_tac(tm("\{c} < EXP(2,\{r})")),arw([]),calc(),@int.arith_tac])),arw([])])),
          seq([@tactics.mp_tac(at("enc_seen_flush",[fast_ip,"APPEND(\{wire_front},\{p})",c,r])),arw([app])]),
        ]))])),
      @tactics.mp_tac(at("enc_seen_pending",[fast_ip,wire_pref,n,x,"APPEND(\{wire_front},\{p})",c,r])),
      @tactics.thenl(@tactics.ants_tac,@list.List([seq([@tactics.conj_tac,@tactics.first(@list.List([
        @tactics.first_assum(t=>@tactics.accept_tac(t)),seq([both([thm("enc_pending")]),@logic.split_conjs(),arw([app])]),
      ]))]),rw([])]))]),kind="theorem")
}

///|
fn packet_fixed(standard~ : Bool = false) -> Unit raise {
  let enc = if standard {"enc_std_"} else {"enc_"}
  let l = @lists.thm
  let a = @arith.thm
  let w = wire_bytes
  let x = packet_x
  let n = packet_n
  let next = packet_next
  let y = packet_y
  let s = packet_s
  let q = "8*LENGTH(\{wire_pref})+\{n}"
  let last = "DIV(\{q}+7,8) == LENGTH(\{wire_front})+LENGTH(\{next})"
  let more = "\{q} == 8*LENGTH(APPEND(\{wire_front},\{next}))+\{s}"
  if !standard {
    let _ = lemma("enc_packet_cursor",packet_args+"∀ front : \{bs}, \{packet_result} → (if stop { \{last} } else { \{more} })",
      seq([strip(),get_fact("enc_packet_size",[w,n,x,fast_stop,next,y,s],tac=arw([])),
        @tactics.mp_tac(@bool.ispecl(@list.List([tm(n),tm("8")]),a("DIVISION"))),
        @class.asm_cases_tac(tm(fast_stop)),arw([l("LENGTH_APPEND"),@equal.gsym(a("ADD_ASSOC"))]),
        asimp([a("DIV_MULT_ADD"),arith("!(8 == 0)")]),@int.asm_arith_tac]))
  }
  let fs = "fixed_block_fields(\{fast_stop},\{fast_ts})"
  let b = "enc_price(\{fast_ts})"
  let count = "\{wire_bits}+\{b}"
  let bits = "\{wire_carry}+EXP(2,\{wire_bits})*FST(pack_fields(\{fs}))"
  let out = "enc_packet(\{w},\{count},\{bits},\{fast_stop},\{next},\{y},\{s})"
  let env = [w,count,bits,fast_stop,next,y,s,wire_front]
  let hyp = "enc_scan(hist,xs,LENGTH(xs),ts) && APPEND(seed,lead) == APPEND(past,hist) && "+
    "LENGTH(\{route_next}) <= \{source_len} && carry < EXP(2,rembits) && \{out}"
  let price = if standard { thm("enc_fixed_width") } else {lemma("enc_fixed_width","∀ stop : Bool, ∀ ts : \{token_list}, SND(pack_fields(\{fs})) == \{b}",
    seq([gen(),@tactics.mp_tac(at("enc_price_width",[fast_stop,fast_ts])),rw([thm("encode_fixed_block")]),strip(),arw([])]))}
  let wire_emit = wire_emit.replace_all(old="enc_emitted",new="\{enc}emitted")
  let _ = lemma("\{enc}emitted_fixed",wire_step_args+"∀ ts : \{token_list}, ∀ hist : \{bs}, ∀ past : \{bs}, "+
    "\{hyp} → \{wire_emit}",
    seq([rw([thm("\{enc}emitted")]),gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),gen(),@tactics.disch_tac,
      get_fact("enc_scan_finish",[fast_hist,xs,chunk,fast_ts,fast_seed_bytes,route_prior,scan_past],
        tac=arw([l("REVERSE_REVERSE"),a("LE_REFL")])),
      get_fact("fixed_block_legal",[fast_ts,fast_seed_bytes,route_prior,fast_stop],tac=arw([])),
      get_fact("enc_packet_read",env+[fast_ip],tac=arw([])),
      get_fact("enc_seen_fields",[fast_ip,wire_pref,wire_carry,wire_bits,fs],tac=arw([price])),
      @tactics.conj_tac,@tactics.first(@list.List([
        @tactics.first_assum(t=>@tactics.accept_tac(t)),
        seq([exs(["\{wire_cursor}+\{b}"]),@tactics.conj_tac]),
      ])),
      @tactics.first(@list.List([
        solve(seq([@tactics.mp_tac(at("\{enc}transition_fixed",[fast_ip,fast_seed_bytes,source,lead,wire_cursor,xs,fast_stop,fast_ts,fast_hist,scan_past])),arw([])])),
        seq([@tactics.mp_tac(at("enc_packet_cursor",env)),arw([a("ADD_ASSOC")])]),
      ]))]),kind="theorem",doc="A replayable token tape and the actual drained packet suffice to extend a mixed-block prefix at any carry.")
}
