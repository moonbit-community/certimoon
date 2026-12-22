// The scanner certifies a prefix of the current block. The quantified
// older bytes let the next block change windows without losing replay.

///|
let scan_i = "(i : Num)"

///|
let scan_past = "(past : \{bs})"

///|
let scan_tail = "(tail : \{bs})"

///|
let scan_args : Array[String] = [fast_hist,xs,scan_i,fast_ts]

///|
let scan_vars = "∀ hist : \{bs}, ∀ xs : \{bs}, ∀ i : Num, ∀ ts : \{token_list}, "

///|
let scan = "enc_scan(\{scan_args.join(",")})"

///|
fn scan_rules() -> Unit raise {
  let l = @lists.thm
  let empty = "(NIL : \{token_list})"
  let prior = "token_replay(\{fast_ts},\{nil})"
  let seed = "APPEND(\{scan_past},\{fast_hist})"
  let ok = "∀ past : \{bs}, tokens_ok(ts,\{seed},NIL)"
  let app = @equal.gsym(l("APPEND_ASSOC"))
  let len = [l("LENGTH"),l("LENGTH_APPEND"),l("LENGTH_REVERSE")]
  let split = "xs == APPEND(lead,tail) && LENGTH(lead) == i && \{prior} == REVERSE(lead)"
  def("enc_scan","\{scan} == (LENGTH(ts) <= i && enc_price(ts) <= 10+32*LENGTH(ts) && "+
    "(\{ok}) && (∃ lead : \{bs}, ∃ tail : \{bs}, \{split}))")
  let _ = lemma("enc_scan_init","∀ hist : \{bs}, ∀ xs : \{bs}, enc_scan(hist,xs,0,\{empty})",
    seq([gen(),rw([thm("enc_scan"),thm("enc_price_nil"),thm("tokens_ok"),thm("token_replay"),l("LENGTH")]),
      calc(),rw([]),exs([nil,xs]),rw([l("APPEND"),l("LENGTH"),l("REVERSE")])]))
  let _ = lemma("enc_scan_size",scan_vars+"\{scan} && LENGTH(xs) <= 32768 → "+
    "i <= LENGTH(xs) && LENGTH(ts) <= i && enc_price(ts) <= 1048586",
    seq([rw([thm("enc_scan")]),strip(),have("\{chunk} == \{start}+LENGTH(\{scan_tail})",arw(len)),@int.asm_arith_tac]))
  let shift = lemma("enc_push_rebase","∀ u : FixedToken, ∀ seed : \{bs}, ∀ prior : \{bs}, ∀ h : \{bs}, "+
    "token_push(u,APPEND(h,prior)) == APPEND(token_push(u,h),prior) && "+
    "(token_ok(u,seed,APPEND(h,prior)) == token_ok(u,APPEND(seed,REVERSE(prior)),h))",
    seq([gen(),@tactics.struct_cases_tac(@bool.spec(tm(fast_u),@ind_types.cases("fixedToken"))),
      rw([thm("token_push"),thm("token_ok"),l("APPEND"),l("REVERSE_APPEND"),app])]))
  let _ = lemma("enc_rebase","∀ ts : \{token_list}, ∀ seed : \{bs}, ∀ prior : \{bs}, ∀ h : \{bs}, "+
    "token_replay(ts,APPEND(h,prior)) == APPEND(token_replay(ts,h),prior) && "+
    "(tokens_ok(ts,seed,APPEND(h,prior)) == tokens_ok(ts,APPEND(seed,REVERSE(prior)),h))",
    seq([@lists.list_induct_tac,arw([shift,thm("token_replay"),thm("tokens_ok")])]))
  let _ = lemma("enc_scan_finish",scan_vars+"∀ seed : \{bs}, ∀ prior : \{bs}, ∀ past : \{bs}, "+
    "\{scan} && LENGTH(xs) <= i && APPEND(seed,REVERSE(prior)) == APPEND(past,hist) → "+
    "tokens_ok(ts,seed,prior) && token_replay(ts,prior) == APPEND(REVERSE(xs),prior) && LENGTH(ts) <= LENGTH(xs)",
    seq([rw([thm("enc_scan")]),strip(),
      have("LENGTH(\{scan_tail}) == 0",seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([l("LENGTH_APPEND")]))),
        @tactics.undisch_then(tm("\{xs} == APPEND(\{lead},\{scan_tail})"),t=>@tactics.subst_all_tac(t)),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths(len))),@int.asm_arith_tac])),
      both([l("LENGTH_EQ_NIL")]),@tactics.mp_tac(at("enc_rebase",[fast_ts,fast_seed_bytes,fast_prior,nil])),
      arw([l("APPEND"),l("APPEND_NIL")]),strip(),arw([]),@int.asm_arith_tac]),kind="theorem")
  let inc = "LENGTH(piece)"
  let piece = "(piece : \{bs})"
  let cont = "enc_scan(hist,xs,i+\{inc},APPEND(ts,[u]))"
  let output = "token_push(u,REVERSE(lead)) == APPEND(REVERSE(piece),REVERSE(lead))"
  let legal = "∀ past : \{bs}, token_ok(u,\{seed},REVERSE(lead))"
  let _ = lemma("enc_scan_advance",scan_vars+"∀ lead : \{bs}, ∀ piece : \{bs}, ∀ tail : \{bs}, ∀ u : FixedToken, "+
    "\{scan} && xs == APPEND(lead,APPEND(piece,tail)) && LENGTH(lead) == i && \{prior} == REVERSE(lead) && "+
    "\{output} && (\{legal}) → 0 < \{inc} && i+\{inc} <= LENGTH(xs) && \{cont}",
    seq([gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      get_fact("enc_token_max",[fast_u,"APPEND(\{nil},\{fast_hist})","REVERSE(\{lead})"],tac=arw([])),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("enc_scan")]))),@logic.split_conjs(),
      have("0 < LENGTH(\{piece})",seq([@tactics.undisch_tac(tm("LENGTH(REVERSE(\{lead})) < LENGTH(token_push(\{fast_u},REVERSE(lead)))")),
        arw(len),@int.arith_tac])),
      arw([thm("enc_scan"),thm("enc_token_snoc"),thm("enc_price_snoc")]+len),
      @tactics.repeat_tac(@tactics.conj_tac),@tactics.first(@list.List([
        solve(@int.asm_arith_tac),solve(seq([gen(),arw([])])),
        seq([exs(["APPEND(\{lead},\{piece})",scan_tail]),arw([app,l("REVERSE_APPEND")]+len)]),
      ]))]))
  let _ = lemma("enc_scan_literal",scan_vars+"\{scan} && i < LENGTH(xs) → "+
    "enc_scan(hist,xs,i+1,APPEND(ts,[EmitByte(EL(i,xs))]))",
    seq([strip(),@tactics.undisch_then(tm(scan),t=>seq([@tactics.assume_tac(t),
      @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("enc_scan")]))(t))])),
      have("!(\{scan_tail} == NIL)",seq([@tactics.undisch_tac(tm("\{scan_i} < \{chunk}")),arw(len),@tactics.disch_tac,
        rw([@equal.gsym(l("LENGTH_EQ_NIL"))]),@int.asm_arith_tac])),
      get_fact("nonempty_cons",[scan_tail],tac=arw([l("LENGTH_EQ_NIL")])),
      @tactics.mp_tac(at("enc_scan_advance",scan_args+[lead,"[(u : Word[8])]","(U2 : \{bs})","EmitByte((u : Word[8]))"])),
      have("EL(\{scan_i},\{xs}) == (u : Word[8])",seq([@tactics.match_mp_tac(thm("el_at")),exs([lead,"(U2 : \{bs})"]),arw([])])),
      arw([thm("token_ok"),thm("token_push"),l("REVERSE"),l("APPEND"),l("LENGTH"),arith("SUC(0) == 1")]),strip(),arw([])]))
}

///|
fn match_rules() -> Unit raise {
  let l = @lists.thm
  let f = "(from : Num)"
  let n = "(n : Num)"
  let distance = "\{fast_hlen}+\{scan_i}-\{f}"
  let slice = "take(\{n},drop(\{scan_i},\{xs}))"
  let token = "EmitMatch(\{slice},\{distance})"
  let lo = "LENGTH(hist)+i"
  let hyp = "3 <= n && n <= 258 && i+n <= LENGTH(xs) && from < \{lo} && \{lo}-from <= 32768 && enc_matched(hist,xs,i,from,n)"
  let more = "APPEND(ts,[\{token}])"
  let _ = lemma("enc_scan_match",scan_vars+"∀ from : Num, ∀ n : Num, \{scan} && \{hyp} → "+
    "LENGTH(\{slice}) == n && 1 <= \{distance} && enc_scan(hist,xs,i+n,\{more})",
    seq([gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      get_fact("bulk_slice_length",[xs,scan_i,n]),
      @tactics.undisch_then(tm(scan),t=>seq([@tactics.assume_tac(t),
        @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("enc_scan")]))(t))])),
      have("drop(\{scan_i},\{xs}) == \{scan_tail}",seq([
        @tactics.undisch_then(tm("\{start} == \{scan_i}"),t=>rw([@equal.gsym(t)])),arw([thm("store_slice")])])),
      @tactics.pop_assum(t=>seq([both([t]),@tactics.assume_tac(t)])),
      matched_span_tac(),
      @tactics.mp_tac(at("enc_scan_advance",scan_args+[lead,slice,"drop(\{n},\{scan_tail})",token])),
      @tactics.undisch_then(tm("drop(\{scan_i},\{xs}) == \{scan_tail}"),t=>rw([t])),
      @tactics.thenl(@tactics.ants_tac,@list.List([
        seq([arw([thm("bulk_join"),thm("token_push"),thm("token_ok"),l("REVERSE_REVERSE"),
          @equal.gsym(l("APPEND_ASSOC"))]),@tactics.repeat_tac(@tactics.conj_tac),
          @tactics.first(@list.List([solve(seq([gen(),arw([])])),@int.asm_arith_tac]))]),
        seq([arw([]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),arw([]),@int.asm_arith_tac]),
      ]))]),kind="theorem")
}

///|
fn matched_span_tac() -> @tactics.Tactic raise {
  let n = "(n : Num)"
  let f = "(from : Num)"
  let part = "take(\{n},\{scan_tail})"
  let joined = "APPEND(\{scan_past},APPEND(\{fast_hist},\{lead}))"
  have("∀ past : \{bs}, match_span(\{joined},\{part},\{fast_hlen}+\{scan_i}-\{f})",
    seq([gen(),@tactics.mp_tac(at("enc_compare_span",[fast_hist,lead,part,"drop(\{n},\{scan_tail})",scan_past,f])),
      both([thm("enc_matched")]),arw([thm("bulk_join")]),
      @tactics.thenl(@tactics.ants_tac,@list.List([
        seq([strip(),@tactics.first_x_assum(t=>@tactics.mp_tac(@bool.spec(tm("(j : Num)"),t))),
          arw([]),@tactics.thenl(@tactics.ants_tac,@list.List([@int.asm_arith_tac,rw([])]))]),rw([]),
      ]))]))
}
