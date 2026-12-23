// Fold the token theorem over the scanner's list. The offset j counts
// words, while enc_dynamic_cost(j,...) counts the bits already priced.

///|
let payload_tape = "APPEND(\{supply_cmds},\{fast_pool})"

///|
let payload_tag = "enc_codes_body(\{fast_ts},\{alpha_ll},\{alpha_dl})"

///|
let payload_end = "APPEND(\{payload_tag},\{spell_eob})"

///|
let payload_vars : String = "∀ ts : \{token_list}, ∀ seed : \{bs}, ∀ prior : \{bs}, "+body_tables+
  "∀ pool : \{word_list}, ∀ front : \{word_list}, ∀ prev : Word[32], "

///|
let payload_eob = "enc_in_tree(\{alpha_ll},256)"

///|
let payload_cov = "enc_covered(LENGTH(\{supply_cmds}),\{payload_tape},\{alpha_ll},\{alpha_dl})"

///|
fn payload_bill(j : String) -> String {
  "enc_dynamic_cost(\{j},\{payload_tape},\{alpha_ll},\{alpha_dl})"
}

///|
fn std_payload_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let ll = alpha_ll
  let dl = alpha_dl
  let p = fast_cursor
  let ip = fast_ip
  let count = "LENGTH(\{supply_cmds})"
  let eob = [ll,"256","0","0","(false : Bool)"]
  let base = supply_globals+[count,feed_prev,"(NIL : \{fast_fields_ty})"]
  let _ = lemma("enc_send_eob",body_tables+"∀ prev : Word[32], enc_shape(ll,15,false) && \{payload_eob} → "+
    body_supply(spell_eob,count,"false",feed_prev),
    seq([strip(),@tactics.mp_tac(at("enc_send_symbol",base+["256","0","0","0"])),
      arw([l("APPEND_NIL"),thm("enc_plain_pack"),thm("enc_supply"),a("LE_REFL"),thm("enc_lbits")]),calc(),arw([])]))
  let _ = lemma("enc_end_fields","∀ ll : List[Num], enc_shape(ll,15,false) && \{payload_eob} → "+
    "LENGTH(\{spell_eob}) == 1 && packet_legal(\{spell_eob}) && (∀ p : Num, field_end(\{spell_eob},p) == p+EL(256,ll)) && "+
    "(∀ ip : \{bs}, ∀ p : Num, write_fields(\{spell_eob},ip,p) → dynamic_symbol(ip,p,ll,256))",
    seq([strip(),get_fact("enc_letter_ok",eob,tac=seq([arw([]),calc(),rw([])])),
      arw([a("ADD_CLAUSES")]),@tactics.repeat_tac(@tactics.conj_tac),strip(),
      @tactics.first(@list.List([solve(seq([rw([thm("enc_letter"),thm("enc_extra_fields"),l("LENGTH")]),calc(),rw([])])),
        seq([get_fact("enc_letter_read",eob+[ip,p],tac=seq([arw([]),calc(),rw([])])),arw([])])]))]))
  prim("enc_codes_body","enc_codes_body((NIL : \{token_list}),\{ll},\{dl}) == (NIL : \{fast_fields_ty}) && "+
    "enc_codes_body(CONS(u,ts),ll,dl) == APPEND(enc_codes(u,ll,dl),enc_codes_body(ts,ll,dl))",on="list")
  let front = feed_head
  let j = "LENGTH(\{front})"
  let tag = payload_tag
  let u = "(h : FixedToken)"
  let tail = "(t : \{token_list})"
  let bytes = "MAP(enc_token_word,\{tail})"
  let token = "enc_token_word(\{u})"
  let rest = tag.replace_all(old=fast_ts,new=tail)
  let req = "\{spell_trees} && \{payload_eob} && tokens_ok(ts,seed,prior) && \{payload_cov} && APPEND(front,MAP(enc_token_word,ts)) == cmds"
  let next = "APPEND(\{front},[\{token}])"
  let cost = "enc_dynamic_charge(\{ll},\{dl},\{token})"
  let enter = "APPEND(\{front},CONS(\{token},\{bytes})) == \{supply_cmds}"
  let fact = "∀ front : \{word_list}, ∀ h : FixedToken, ∀ t : \{token_list}, ∀ cmds : \{word_list}, ∀ pool : \{word_list}, ∀ ll : List[Num], ∀ dl : List[Num], "
  let _ = lemma("enc_payload_head",fact+"\{payload_cov} && \{enter} → \{j} < \{count} && EL(\{j},cmds) == \{token} && "+
    "enc_covers(ll,dl,\{token}) && \{payload_bill(j+"+1")} == \{payload_bill(j)}+\{cost}",
    seq([rw([thm("enc_covered")]),strip(),@logic.subst_only("cmds"),@tactics.assume_tac(at("enc_feed_read",[front,bytes,token])),
      have("\{j} < LENGTH(APPEND(\{front},CONS(\{token},\{bytes})))",@int.asm_arith_tac),
      @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.spec(tm(j),t))),
      arw([arith("∀ k : Num, k+1 == SUC(k)"),thm("enc_dynamic_cost"),l("EL_APPEND")]),strip(),arw([])]))
  let ih = [fast_seed_bytes,"token_push(\{u},\{fast_prior})"]+supply_globals+[fast_pool,next,token]
  let args = [front,u,tail,supply_cmds,fast_pool,ll,dl]
  let mid = "\{p}+\{cost}"
  let end_ = "field_end(\{tag},\{p})"
  let out = "LENGTH(\{tag}) <= 4*LENGTH(ts) && packet_legal(\{tag}) && "+
    "(∀ p : Num, \{end_}+\{payload_bill(j)} == p+\{payload_bill(count)}) && "+
    "(∀ ip : \{bs}, ∀ p : Num, write_fields(\{tag},ip,p) → dynamic_payload(ts,ip,p,ll,dl,\{end_})) && "+
    body_supply(payload_end,j,"false",feed_prev)
  let send = seq([@tactics.first_assum(t=>@tactics.match_mp_tac(specialize(t,supply_globals[:3].to_owned()+[j,feed_prev,"APPEND(\{rest},\{spell_eob})"]))),
    arw([])])
  let bill = seq([gen(),@tactics.undisch_then(tm("∀ p : Num, field_end(\{rest},p)+\{payload_bill(j+"+1")} == p+\{payload_bill(count)}"),
      t=>@tactics.mp_tac(@bool.spec(tm(mid),t))),
    arw([]),@int.asm_arith_tac])
  let decode = seq([gen(),@tactics.disch_then(@tactics.strip_assume_tac),rw([thm("dynamic_payload")]),exs([mid]),asimp([])])
  let _ = lemma("enc_codes_body_ok",payload_vars+"\{req} → \{out}",
    @tactics.thenl(@lists.list_induct_tac,@list.List([
      seq([rw([thm("enc_codes_body"),thm("dynamic_payload"),thm("write_fields"),thm("field_end"),thm("packet_legal"),
        l("LENGTH"),l("MAP"),l("APPEND"),l("APPEND_NIL"),a("MULT_CLAUSES"),a("LE_REFL")]),
        strip(),@logic.subst_only("front"),arw([]),@tactics.match_mp_tac(thm("enc_send_eob")),arw([])]),
      seq([gen(),rw([thm("tokens_ok"),thm("enc_codes_body"),l("MAP")]),@tactics.disch_then(@tactics.strip_assume_tac),
        get_fact("enc_payload_head",args,tac=arw([])),
        @tactics.first_x_assum(t=>@tactics.mp_tac(specialize(t,ih))),
        rw([@equal.gsym(l("APPEND_ASSOC")),l("LENGTH_APPEND"),l("LENGTH"),l("APPEND"),arith("SUC(0) == 1")]),
        @tactics.thenl(@tactics.ants_tac,@list.List([arw([]),@tactics.disch_then(@tactics.strip_assume_tac)])),
        get_fact("enc_spell_token",[u,ll,dl,fast_seed_bytes,fast_prior],tac=arw([])),
        arw([@equal.gsym(l("APPEND_ASSOC")),l("LENGTH_APPEND"),l("LENGTH"),thm("packet_append"),thm("field_end_append"),thm("write_fields_append")]),
        @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac),@list.List([@int.asm_arith_tac,bill,decode,send]))]),
    ])),kind="theorem")
}
