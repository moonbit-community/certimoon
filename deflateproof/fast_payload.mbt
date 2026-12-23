// LEN and NLEN follow the *aligned* bit position. A non-zero carry
// can move that position by two bytes relative to the last full byte.

///|
let store_pair = "APPEND(store_le16(\{chunk}),store_le16(65535-\{chunk}))"

///|
let store_payload = "APPEND(\{store_pair},\{xs})"

///|
fn payload_rules() -> Unit raise {
  let l = @lists.thm
  let w = @words.thm
  let p = "(p : \{bs})"
  let z = "(z : \{bs})"
  let off = "8*LENGTH(\{p})"
  let hdr = "APPEND(\{p},\{store_pair})"
  let tail = "APPEND(\{xs},\{z})"
  let ip = "APPEND(\{p},APPEND(\{store_pair},\{tail}))"
  let app = @equal.gsym(l("APPEND_ASSOC"))
  let _ = lemma("enc_le16_field","∀ p : \{bs}, ∀ z : \{bs}, ∀ n : Num, n < 65536 → "+
    "le_bits(APPEND(p,APPEND(store_le16(n),z)),\{off},16) == n",
    seq([strip(),rw([thm("store_read16"),thm("store_le16"),thm("zbyte"),l("APPEND"),l("EL_APPEND"),
      arith("∀ i : Num, !(i < i) && !(i+1 < i) && i-i == 0 && i+1-i == 1"),l("EL_CONS"),l("LENGTH")]),
      calc(),rw([w("VAL_WORD"),w("DIMINDEX_8")]),calc(),asimp([thm("store_le16_read")])]))
  let _ = lemma("enc_store_payload","∀ p : \{bs}, ∀ xs : \{bs}, ∀ z : \{bs}, ∀ i : Num, "+
    "LENGTH(xs) <= 32768 && align_byte(i+3) == \{off} → fast_stored_fields(\{ip},i,xs)",
    seq([strip(),@tactics.mp_tac(at("enc_le16_field",[p,"APPEND(store_le16(65535-\{chunk}),\{tail})",chunk])),
      @tactics.mp_tac(at("enc_le16_field",["APPEND(\{p},store_le16(\{chunk}))",tail,"65535-\{chunk}"])),
      @tactics.mp_tac(@bool.conjunct2(at("store_slice",[hdr,tail]))),
      arw([thm("fast_stored_fields"),thm("in_bits"),l("LENGTH_APPEND"),app,thm("store_div8"),
        thm("enc_le16_length"),arith("∀ i : Num, 8*(i+2) == 8*i+16"),arith("2+2 == 4")]),
      @tactics.disch_tac,arw([thm("store_slice")]),@int.asm_arith_tac]))
  let _ = lemma("enc_seen_payload","∀ ip : \{bs}, ∀ p : \{bs}, ∀ xs : \{bs}, ∀ i : Num, "+
    "LENGTH(xs) <= 32768 && align_byte(i+3) == \{off} && enc_seen(ip,APPEND(p,\{store_payload}),0,0) → "+
    "enc_seen(ip,p,0,0) && fast_stored_fields(ip,i,xs)",
    seq([gen(),rw([thm("enc_seen"),thm("in_bits"),thm("le_bits"),app]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      subst_vars(),@tactics.mp_tac(at("enc_store_payload",[p,xs,z,scan_i])),arw([app]),@tactics.disch_tac,arw([l("LENGTH_APPEND")]),
      @tactics.conj_tac,@tactics.first(@list.List([@int.arith_tac,seq([exs(["APPEND(\{store_pair},\{tail})"]),rw([app])])]))]))
}

///|
fn align_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let p = "(p : \{bs})"
  let ip = fast_ip
  let r = "(r : Num)"
  let x = "(x : Num)"
  let spill = "5 < \{r}"
  let first = "APPEND(\{p},[(word(\{x}) : Word[8])])"
  let pad = "enc_padded(\{p},\{r},\{x})"
  let start = "8*LENGTH(\{p})+\{r}"
  let stop = "8*LENGTH(\{pad})"
  let vars = "∀ p : \{bs}, ∀ r : Num, ∀ x : Num, "
  def("enc_padded","\{pad} == (if \{spill} { APPEND(\{first},[word(0)]) } else { \{first} })")
  let _ = lemma("enc_pad_length",vars+"r < 8 → LENGTH(\{pad}) == LENGTH(p)+1+(if \{spill} { 1 } else { 0 }) && "+
    "align_byte(\{start}+3) == \{stop} && \{start} < \{stop}",
    seq([gen(),@tactics.disch_tac,@tactics.mp_tac(@bool.ispecl(@list.List([tm("\{start}+3+7"),tm("8")]),a("DIVISION"))),
      @class.asm_cases_tac(tm(spill)),arw([thm("align_byte"),thm("enc_padded"),l("LENGTH_APPEND"),l("LENGTH"),arith("∀ j : Num, ∀ k : Num, (8*j == 8*k) == (j == k)")]),@int.asm_arith_tac]))
  let _ = lemma("enc_pad_front","∀ front : \{bs}, "+vars+
    "APPEND(front,\{pad}) == enc_padded(APPEND(front,p),r,x)",
    seq([gen(),@class.asm_cases_tac(tm(spill)),arw([thm("enc_padded"),l("APPEND_ASSOC")])]))
  let _ = lemma("enc_pad_read","∀ ip : \{bs}, "+vars+"r < 8 && x < 256 && x < EXP(2,r+3) && "+
    "enc_seen(ip,\{pad},0,0) → enc_seen(ip,p,x,r+3)",
    seq([gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      @tactics.undisch_tac(tm("enc_seen(\{ip},\{pad},0,0)")),
      @class.asm_cases_tac(tm(spill)),arw([thm("enc_padded")]),@tactics.disch_tac,
      @tactics.first(@list.List([
        solve(seq([get_fact("enc_seen_drain",[ip,first,"0","0"],tac=seq([calc(),arw([])])),
          get_fact("enc_seen_drain",[ip,p,x,"8"],tac=seq([both([a("ADD_CLAUSES")]),asimp([a("DIV_LT")])])),
          @tactics.mp_tac(at("enc_seen_zeroes",[ip,p,x,"\{r}+3","8+8"])),
          @tactics.thenl(@tactics.ants_tac,@list.List([seq([arw([]),@int.asm_arith_tac]),rw([])]))])),
        seq([get_fact("enc_seen_drain",[ip,p,x,"0"],tac=asimp([a("DIV_LT")])),
          @tactics.mp_tac(at("enc_seen_zeroes",[ip,p,x,"\{r}+3","8+0"])),
          @tactics.thenl(@tactics.ants_tac,@list.List([seq([arw([]),@int.asm_arith_tac]),rw([])]))]),
      ]))]))
}

///|
let store_bit = "(if \{fast_stop} { 1 } else { 0 })"

///|
let store_joined = "\{wire_carry}+EXP(2,\{wire_bits})*\{store_bit}"

///|
let store_wire = "APPEND(enc_padded(\{wire_bytes},\{wire_bits},\{store_joined}),\{store_payload})"

///|
fn stored_fields_rules() -> Unit raise {
  let a = @arith.thm
  let l = @lists.thm
  let p = "(p : \{bs})"
  let r = "(r : Num)"
  let x = "(x : Num)"
  let n = "(n : Num)"
  let i = fast_cursor
  let ip = fast_ip
  let last = fast_stop
  let header = "\{x}+EXP(2,\{r})*\{store_bit}"
  let _ = lemma("enc_store_tag","∀ ip : \{bs}, ∀ p : Num, ∀ stop : Bool, fixed_field(ip,p,3,\{store_bit}) → "+
    "in_bits(ip,p,3) && ((stream_bit(ip,p) == 1) == stop) && le_bits(ip,p+1,2) == 0",
    seq([rw([thm("fixed_field")]),gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      @tactics.undisch_tac(tm("le_bits(\{ip},\{i},3) == \{store_bit}")),
      @tactics.mp_tac(at("stream_bit_bound",[ip,i])),@class.asm_cases_tac(tm(last)),
      arw([arith("3 == SUC(2)"),thm("le_bits")]),@tactics.disch_tac,@tactics.disch_tac,
      have("le_bits(\{ip},\{i}+1,2) == 0",@int.asm_arith_tac),@int.asm_arith_tac]))
  let _ = lemma("enc_store_header","∀ r : Num, ∀ x : Num, ∀ stop : Bool, r < 8 && x < EXP(2,r) → "+
    "\{header} < 256 && \{header} < EXP(2,r+3)",
    seq([gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      have("EXP(2,\{r}) <= 128",seq([@tactics.mp_tac(@bool.ispecl(@list.List([tm("2"),tm(r),tm("7")]),a("LE_EXP"))),calc(),@int.asm_arith_tac])),
      get_fact("append_bits_bound",[r,"3",x,store_bit],tac=seq([@class.asm_cases_tac(tm(last)),arw([]),calc(),rw([])])),
      @tactics.conj_tac,@tactics.first(@list.List([@tactics.first_assum(t=>@tactics.accept_tac(t)),
        seq([@class.asm_cases_tac(tm(last)),arw([a("MULT_CLAUSES")]),@int.asm_arith_tac])]))]))
  let off = "8*LENGTH(\{p})+\{r}"
  let out = "APPEND(enc_padded(\{p},\{r},\{x}),\{store_payload})"
  let end_ = "align_byte(\{off}+3)+32+8*\{chunk}"
  let _ = lemma("enc_store_end","∀ p : \{bs}, ∀ r : Num, ∀ x : Num, ∀ xs : \{bs}, r < 8 → "+
    "LENGTH(\{out}) == LENGTH(p)+fast_stored_size(r,\{chunk}) && \{off} < \{end_} && \{end_} == 8*LENGTH(\{out})",
    seq([strip(),get_fact("enc_pad_length",[p,r,x]),arw([l("LENGTH_APPEND"),thm("enc_le16_length"),thm("fast_stored_size")]),@int.asm_arith_tac]))
  let _ = lemma("enc_last_round","∀ n : Num, DIV(8*n+7,8) == n",
    seq([gen(),@tactics.mp_tac(@bool.ispecl(@list.List([tm("8*\{n}+7"),tm("8")]),a("DIVISION"))),@int.arith_tac]))
}

///|
fn stored_transition(standard~ : Bool = false) -> Unit raise {
  let enc = if standard {"enc_std_"} else {"enc_"}
  let l = @lists.thm
  let a = @arith.thm
  let ip = fast_ip
  let p = wire_pref
  let r = wire_bits
  let x = store_joined
  let i = wire_cursor
  let c = wire_carry
  let padded = "enc_padded(\{p},\{r},\{x})"
  let end_ = "align_byte(\{i}+3)+32+8*\{chunk}"
  let hyp = "LENGTH(\{route_next}) <= \{source_len} && \{chunk} <= 32768 && \{r} < 8 && \{c} < EXP(2,\{r})"
  let result = "\{enc}emitted(seed,input,lead,wire,carry,rembits,xs,\{store_wire},0,0,stop)"
  let _ = lemma("\{enc}emitted_stored",wire_params+"∀ xs : \{bs}, ∀ stop : Bool, \{hyp} → \{result}",
    seq([rw([thm("\{enc}emitted")]),gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),gen(),
      @tactics.disch_tac,get_fact("enc_store_header",[r,c,fast_stop],tac=arw([])),
      get_fact("enc_pad_length",[p,r,x],tac=arw([])),
      get_fact("enc_seen_payload",[ip,padded,xs,i],tac=seq([both([l("APPEND_ASSOC"),thm("enc_pad_front")]),arw([])])),
      get_fact("enc_pad_read",[ip,p,r,x],tac=arw([])),
      get_fact("enc_seen_field",[ip,p,c,r,store_bit,"3"],tac=arw([thm("append_bits"),@pair.thm("FST")])),
      get_fact("enc_store_tag",[ip,i,fast_stop],tac=arw([])),
      get_fact("enc_store_end",[p,r,x,xs],tac=arw([])),
      get_fact("\{enc}transition_stored",[ip,fast_seed_bytes,source,lead,i,xs,fast_stop],
        tac=seq([@tactics.repeat_tac(@tactics.conj_tac),@tactics.first_assum(t=>@tactics.accept_tac(t))])),
      @tactics.thenl(@tactics.conj_tac,@list.List([@tactics.first_assum(t=>@tactics.accept_tac(t)),
        seq([exs([end_]),@tactics.thenl(@tactics.conj_tac,@list.List([@tactics.first_assum(t=>@tactics.accept_tac(t)),
          seq([@tactics.undisch_then(tm("\{end_} == 8*LENGTH(APPEND(\{padded},\{store_payload}))"),t=>rw([t])),
            rw([thm("enc_last_round"),l("APPEND_ASSOC"),thm("enc_pad_front"),a("ADD_CLAUSES")]),
            rw([@equal.gsym(l("APPEND_ASSOC")),l("LENGTH_APPEND"),thm("enc_padded")]),
            @class.asm_cases_tac(tm("5 < \{r}")),arw([l("LENGTH_APPEND")]),@int.arith_tac]),
        ]))]),
      ]))]),kind="theorem")
}
