// A fixed block in Standard can be followed by a dynamic block. Lift
// the individual fixed commands before composing the continuation.

///|
fn std_fixed_inverse() -> Unit raise {
  let l = @lists.thm
  let ip = "(input : \{bs})"
  let p = "(p : Num)"
  let seed = fast_seed_bytes
  let prior = fast_prior
  let last = "(last : Bool)"
  let k = "(k : Num)"
  let q = "(q : Num)"
  let phase = "Tokens(last,fixed_litlen_lengths,fixed_dist_lengths)"
  let state = "ZState(p,prior,\{phase})"
  let args = "∀ input : \{bs}, ∀ p : Num, ∀ seed : \{bs}, ∀ prior : \{bs}, ∀ last : Bool, ∀ xs : \{bs}, ∀ k : Num, ∀ q : Num, "
  let lift = lemma("enc_std_range","∀ input : \{bs}, ∀ seed : \{bs}, ∀ xs : \{bs}, ∀ s : ZState, ∀ last : Bool, ∀ t : ZState, "+
    "fast_range(input,seed,xs,s,last,t) → standard_range(input,seed,xs,s,last,t)",
    seq([rw([thm("standard_range"),thm("standard_emit"),thm("fast_range")]),strip(),arw([])]))
  let next = "field_end(token_fields((h : FixedToken)),\{p})"
  let push = "token_push((h : FixedToken),\{prior})"
  let end_ = "field_end(token_stream(ts),p)"
  let out = "token_replay(ts,prior)"
  let _ = lemma("enc_std_fixed_tokens","∀ ts : \{token_list}, "+args+
    "tokens_ok(ts,seed,prior) && write_fields(token_stream(ts),input,p) && LENGTH(\{out}) <= LENGTH(xs) && "+
    "standard_path(k,input,seed,xs,ZState(\{end_},\{out},\{phase}),q) → "+
    "LENGTH(prior) <= LENGTH(xs) && standard_path(LENGTH(ts)+k,input,seed,xs,\{state},q)",
    @tactics.thenl(@lists.list_induct_tac,@list.List([
      rw([l("LENGTH"),@arith.thm("ADD_CLAUSES")]+["tokens_ok","token_stream","token_replay","write_fields","field_end"].map(thm)),
      seq([rw([l("LENGTH"),@arith.thm("ADD_CLAUSES")]+["tokens_ok","token_stream","token_replay","write_fields_append","field_end_append"].map(thm)),
        gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
        @tactics.first_x_assum(t=>@tactics.mp_tac(specialize(t,[ip,next,seed,push,last,xs,k,q]))),
        @tactics.thenl(@tactics.ants_tac,@list.List([arw([]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t))])),
        get_fact("fixed_token_range",[ip,p,seed,prior,last,xs,"(h : FixedToken)"],tac=arw([])),
        arw([thm("standard_path")]),exs(["ZState(\{next},\{push},Tokens(\{last},fixed_litlen_lengths,fixed_dist_lengths))"]),
        arw([]),@tactics.match_mp_tac(lift),arw([])]),
    ])))
  let pos = "field_end(token_stream(\{fast_ts}),\{p}+3)"
  let done = "token_replay(\{fast_ts},\{prior})"
  let _ = lemma("enc_std_fixed_inverse",args+"∀ ts : \{token_list}, "+
    "tokens_ok(ts,seed,prior) && write_fields(fixed_block_fields(last,ts),input,p) && LENGTH(\{done}) <= LENGTH(xs) && "+
    "standard_continue(k,input,seed,xs,last,\{pos}+7,\{done},q) → "+
    "standard_path(SUC(LENGTH(ts)+k),input,seed,xs,ZState(p,prior,Header),q)",
    seq([rw(["fixed_block_fields","write_fields","write_fields_append"].map(thm)+[@pair.thm("FST"),@pair.thm("SND")]),strip(),
      get_fact("fixed_eob_range",[ip,pos,seed,done,last,xs],tac=arw([])),
      get_fact("standard_continue_path",[k,ip,seed,xs,"ZState(\{pos},\{done},Tokens(\{last},fixed_litlen_lengths,fixed_dist_lengths))",last,"\{pos}+7",done,q],
        tac=seq([arw([]),@tactics.match_mp_tac(lift),arw([])])),
      get_fact("enc_std_fixed_tokens",[fast_ts,ip,"\{p}+3",seed,prior,last,xs,k,q],tac=arw([])),
      rw([thm("standard_path")]),exs(["ZState(\{p}+3,\{prior},Tokens(\{last},fixed_litlen_lengths,fixed_dist_lengths))"]),
      arw([]),@tactics.match_mp_tac(lift),@tactics.match_mp_tac(thm("fixed_header_range")),arw([])]),kind="theorem")
}

///|
fn standard_routes() -> Unit raise {
  std_fixed_inverse()
  route_rules(standard=true)
  transition_rules(standard=true)
  route_bound_rules(standard=true)
  prefix_rules(standard=true)
  packet_fixed(standard=true)
  stored_transition(standard=true)
}
