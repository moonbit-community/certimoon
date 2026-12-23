// A prefix is observed in an arbitrary future input. Only its complete
// bytes and the low pending bits of the next byte can be read so far.

///|
let wire_bytes = "(wire : \{bs})"

///|
let wire_front = "(front : \{bs})"

///|
let wire_carry = "(carry : Num)"

///|
let wire_bits = "(rembits : Num)"

///|
let wire_pref = "APPEND(\{wire_front},\{wire_bytes})"

///|
let wire_base = "8*LENGTH(\{wire_front})"

///|
let wire_cursor = "8*LENGTH(\{wire_pref})+\{wire_bits}"

///|
let wire_before = "enc_seen(\{fast_ip},\{wire_pref},\{wire_carry},\{wire_bits})"

///|
let wire_after = "enc_seen(\{fast_ip},APPEND(\{wire_front},(next : \{bs})),(y : Num),(s : Num))"

///|
fn wire_route(enc : String) -> String {
  "\{enc}route(\{fast_ip},\{fast_seed_bytes},\{source},\{wire_base},\{lead},\{wire_cursor})"
}

///|
let wire_open = "enc_prefix(\{fast_seed_bytes},\{source},\{lead},\{wire_bytes},\{wire_carry},\{wire_bits})"

///|
let wire_params = "∀ seed : \{bs}, ∀ input : \{bs}, ∀ lead : \{bs}, ∀ wire : \{bs}, ∀ carry : Num, ∀ rembits : Num, "

///|
let wire_step_args : String = wire_params+"∀ xs : \{bs}, ∀ next : \{bs}, ∀ y : Num, ∀ s : Num, ∀ stop : Bool, "

///|
let wire_emit = "enc_emitted(seed,input,lead,wire,carry,rembits,xs,next,y,s,stop)"

///|
fn prefix_rules(standard~ : Bool = false) -> Unit raise {
  let enc = if standard {"enc_std_"} else {"enc_"}
  let decoder = if standard {"standard_"} else {"fast_"}
  let wire_open = wire_open.replace_all(old="enc_prefix",new="\{enc}prefix")
  let wire_emit = wire_emit.replace_all(old="enc_emitted",new="\{enc}emitted")
  let l = @lists.thm
  let a = @arith.thm
  let end_ = "8*LENGTH(APPEND(\{wire_front},(next : \{bs})))+(s : Num)"
  let transition = "\{enc}transition(\{fast_ip},\{fast_seed_bytes},\{source},\{lead},\{wire_cursor},\{xs},\{fast_stop},q)"
  let final_ = "DIV(q+7,8) == LENGTH(front)+LENGTH(next)"
  let pending = "∃ q : Num, \{transition} && (if stop { \{final_} } else { q == \{end_} })"
  let incoming = "∀ front : \{bs}, ∀ ip : \{bs}, \{wire_before} → \{wire_route(enc)}"
  let step = "∀ front : \{bs}, ∀ ip : \{bs}, \{wire_after} → \{wire_before} && (\{pending})"
  if !standard {
    def("enc_seen","enc_seen(\{fast_ip},\{wire_bytes},carry,rembits) == ((∃ z : \{bs}, ip == APPEND(wire,z)) && "+
      "in_bits(ip,8*LENGTH(wire),rembits) && le_bits(ip,8*LENGTH(wire),rembits) == carry)")
  }
  def("\{enc}prefix","\{wire_open} == (\{incoming})")
  def("\{enc}emitted","\{wire_emit} == (\{step})")
  let _ = lemma("\{enc}prefix_empty","∀ seed : \{bs}, ∀ input : \{bs}, \{enc}prefix(seed,input,NIL,NIL,0,0)",
    seq([rw([thm("\{enc}prefix"),l("APPEND_NIL"),a("ADD_CLAUSES"),thm("\{enc}route_init")])]))
  if !standard {
    let _ = lemma("enc_seen_end","∀ front : \{bs}, ∀ wire : \{bs}, ∀ z : \{bs}, "+
      "enc_seen(APPEND(front,APPEND(wire,z)),APPEND(front,wire),0,0)",
      seq([gen(),rw([thm("enc_seen"),thm("in_bits"),thm("le_bits"),l("LENGTH_APPEND"),@equal.gsym(l("APPEND_ASSOC"))]),
        @tactics.conj_tac,@tactics.first(@list.List([@int.arith_tac,seq([exs(["(z : \{bs})"]),rw([])])]))]))
  }
  let specialize = (hyp : String,ip : String)=>@tactics.undisch_then(tm(hyp),
    t=>@tactics.mp_tac(@bool.ispecl(@list.List([tm(wire_front),tm(ip)]),t)))
  let env = [fast_ip,fast_seed_bytes,source,lead,wire_cursor,xs,fast_stop,wire_base]
  let _ = lemma("\{enc}prefix_next",wire_step_args+"\{wire_open} && \{wire_emit} && !stop → "+
    "\{enc}prefix(seed,input,\{route_next},next,y,s)",
    seq([rw([thm("\{enc}prefix"),thm("\{enc}emitted")]),strip(),
      specialize(step,fast_ip),arw([]),strip(),specialize(incoming,fast_ip),arw([]),@tactics.disch_tac,
      @tactics.undisch_then(tm("(q : Num) == \{end_}"),t=>@tactics.subst_all_tac(t)),
      @tactics.mp_tac(at("\{enc}route_next",env+[end_])),arw([])]),kind="theorem")
  let full = "APPEND(\{wire_front},APPEND((next : \{bs}),(z : \{bs})))"
  let _ = lemma("\{enc}prefix_close",wire_step_args+"\{wire_open} && \{wire_emit} && stop && "+
    "input == \{route_next} && y == 0 && s == 0 → \{decoder}wire(seed,input,next)",
    seq([gen(),rw([thm("\{enc}prefix"),thm("\{enc}emitted")]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      @tactics.match_mp_tac(thm("\{enc}path_wire")),@tactics.x_gen_tac(tm(wire_front)),@tactics.gen_tac,
      specialize(step,full),@tactics.thenl(@tactics.ants_tac,@list.List([arw([thm("enc_seen_end")]),@tactics.all_tac])),
      @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),specialize(incoming,full),
      @tactics.thenl(@tactics.ants_tac,@list.List([@tactics.first_assum(t=>@tactics.accept_tac(t)),@tactics.disch_tac])),
      get_fact("\{enc}route_final",[full]+env[1:].to_owned()+["(q : Num)"],tac=seq([@tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first_assum(t=>@tactics.accept_tac(t))])),
      exs(["(q : Num)","(j : Num)"]),@tactics.conj_tac,
      @tactics.first(@list.List([@tactics.first_assum(t=>@tactics.accept_tac(t)),
        seq([@tactics.undisch_tac(tm("if \{fast_stop} { DIV((q : Num)+7,8) == LENGTH(\{wire_front})+LENGTH((next : \{bs})) } else { q == \{end_} }")),arw([])])]))]),kind="theorem")
}
