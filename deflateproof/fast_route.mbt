// Fold verified blocks into a decoder path. The continuation starts at
// the exact bit cursor, so intervening fixed blocks need no byte padding.

///|
let fast_ip = "(ip : \{bs})"

///|
let fast_cursor = "(p : Num)"

///|
let fast_stop = "(stop : Bool)"

///|
let route_args = "∀ ip : \{bs}, ∀ seed : \{bs}, ∀ input : \{bs}, ∀ lead : \{bs}, ∀ p : Num, ∀ xs : \{bs}, ∀ stop : Bool, "

///|
let route_prior = "REVERSE(\{lead})"

///|
let route_history = "APPEND(REVERSE(\{xs}),\{route_prior})"

///|
let route_start = "ZState(\{fast_cursor},\{route_prior},Header)"

///|
let route_next = "APPEND(\{lead},\{xs})"

///|
fn route_rules(standard~ : Bool = false) -> Unit raise {
  let enc = if standard {"enc_std_"} else {"enc_"}
  let decoder = if standard {"standard_"} else {"fast_"}
  let route_one = "\{enc}transition(\{fast_ip},\{fast_seed_bytes},\{source},\{lead},\{fast_cursor},\{xs},\{fast_stop},"
  let l = @lists.thm
  let k = "(k : Num)"
  let q = "(q : Num)"
  let j = "(j : Num)"
  let t = "(t : Num)"
  let base = "(base : Num)"
  let vars = "∀ ip : \{bs}, ∀ seed : \{bs}, ∀ input : \{bs}, ∀ base : Num, "
  let route_path = "\{decoder}path(k,ip,seed,input,\{route_start},q)"
  let path = "\{decoder}path(j,ip,seed,input,initial_state(base),q)"
  let route = "\{enc}route(ip,seed,input,base,lead,p)"
  let next = "\{enc}route(ip,seed,input,base,\{route_next},t)"
  let tail = "\{decoder}continue(k,ip,seed,input,stop,t,\{route_history},q)"
  def("\{enc}transition","\{route_one}t) == (∀ k : Num, ∀ q : Num, \{tail} → (∃ j : Num, \{decoder}path(j,ip,seed,input,\{route_start},q)))")
  def("\{enc}route","\{route} == (∀ k : Num, ∀ q : Num, \{route_path} → (∃ j : Num, \{path}))")
  let _ = lemma("\{enc}route_init",vars+"\{enc}route(ip,seed,input,base,NIL,base)",
    seq([rw([thm("\{enc}route"),l("REVERSE"),thm("initial_state")]),strip(),exs([k]),arw([])]))
  let _ = lemma("\{enc}route_cons",route_args+"∀ base : Num, ∀ t : Num, ∀ k : Num, ∀ q : Num, "+
    "\{route} && \{route_one}t) && \{tail} → (∃ j : Num, \{path})",
    seq([rw([thm("\{enc}route"),thm("\{enc}transition")]),strip(),
      @tactics.undisch_then(tm("∀ k : Num, ∀ q : Num, \{tail} → (∃ j : Num, \{decoder}path(j,\{fast_ip},\{fast_seed_bytes},\{source},\{route_start},q))"),
        a=>@tactics.mp_tac(@bool.ispecl(@list.List([tm(k),tm(q)]),a))),
      arw([]),strip(),@tactics.first_x_assum(a=>@tactics.match_mp_tac(a)),exs([j]),arw([])]))
  let fixed = [fast_ip,fast_seed_bytes,source,lead,fast_cursor,xs]
  let _ = lemma("\{enc}route_next",route_args+"∀ base : Num, ∀ t : Num, "+
    "\{route} && \{route_one}t) && !stop → \{next}",
    seq([gen(),@tactics.disch_then(a=>@tactics.strip_assume_tac(a)),rw([thm("\{enc}route"),l("REVERSE_APPEND")]),strip(),
      @tactics.mp_tac(at("\{enc}route_cons",fixed+[fast_stop,base,t,"SUC(\{k})",q])),
      arw([thm("\{decoder}continue")]),@tactics.thenl(@tactics.ants_tac,@list.List([seq([exs([k]),arw([])]),rw([])]))]),kind="theorem")
  let _ = lemma("\{enc}route_final",route_args+"∀ base : Num, ∀ t : Num, "+
    "\{route} && \{route_one}t) && stop && input == \{route_next} → "+
    "(∃ j : Num, \{decoder}path(j,ip,seed,input,initial_state(base),t))",
    seq([strip(),@tactics.mp_tac(at("\{enc}route_cons",fixed+[fast_stop,base,t,"0",t])),
      @tactics.thenl(@tactics.ants_tac,@list.List([seq([@tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(@list.List([@tactics.first_assum(a=>@tactics.accept_tac(a)),arw([thm("\{decoder}continue"),l("REVERSE_APPEND")])]))]),rw([])]))]),kind="theorem")
}

///|
fn transition_rules(standard~ : Bool = false) -> Unit raise {
  let enc = if standard {"enc_std_"} else {"enc_"}
  let decoder = if standard {"standard_"} else {"fast_"}
  let route_one = "\{enc}transition(\{fast_ip},\{fast_seed_bytes},\{source},\{lead},\{fast_cursor},\{xs},\{fast_stop},"
  let l = @lists.thm
  let k = "(k : Num)"
  let q = "(q : Num)"
  let p = fast_cursor
  let prior = route_prior
  let out = route_history
  let packet = "fixed_block_fields(stop,ts)"
  let fixedend = "(\{p}+enc_price(\{fast_ts}))"
  let bound = "LENGTH(\{route_next}) <= \{source_len}"
  let lens = [l("LENGTH_APPEND"),l("LENGTH_REVERSE")]
  let params = [fast_ip,p,fast_seed_bytes,prior,fast_stop,source,k,q,fast_ts]
  let _ = lemma("\{enc}transition_fixed",route_args+"∀ ts : \{token_list}, ∀ hist : \{bs}, ∀ past : \{bs}, "+
    "enc_scan(hist,xs,LENGTH(xs),ts) && APPEND(seed,lead) == APPEND(past,hist) && \{bound} && "+
    "write_fields(\{packet},ip,p) → \{route_one}\{fixedend})",
    seq([rw([thm("\{enc}transition")]),strip(),
      get_fact("enc_scan_finish",[fast_hist,xs,chunk,fast_ts,fast_seed_bytes,prior,scan_past],
        tac=arw([l("REVERSE_REVERSE"),@arith.thm("LE_REFL")])),
      have("LENGTH(\{out}) <= \{source_len}",seq([both(lens),@int.asm_arith_tac])),
      have("field_end(token_stream(\{fast_ts}),\{p}+3)+7 == \{fixedend}",
        seq([rw([thm("field_end_width"),thm("enc_price")]),@int.arith_tac])),
      exs(["SUC(LENGTH(\{fast_ts})+\{k})"]),@tactics.mp_tac(at(if standard {"enc_std_fixed_inverse"} else {"fixed_block_inverse"},params)),arw([])]),kind="theorem")
  let end_ = "align_byte(\{p}+3)+32+8*\{chunk}"
  let tag = "in_bits(ip,p,3) && ((stream_bit(ip,p) == 1) == stop) && le_bits(ip,p+1,2) == 0"
  let _ = lemma("\{enc}transition_stored",route_args+"\{bound} && \{tag} && fast_stored_fields(ip,p,xs) && "+
    "p < \{end_} → \{route_one}\{end_})",
    seq([rw([thm("\{enc}transition")]),strip(),exs([k]),
      @tactics.mp_tac(at("\{decoder}continue_path",[k,fast_ip,fast_seed_bytes,source,route_start,fast_stop,end_,out,q])),
      @tactics.thenl(@tactics.ants_tac,@list.List([seq([arw([thm("\{decoder}range"),thm("cursor"),thm("history"),thm("produced")]),
        @tactics.thenl(@tactics.conj_tac,@list.List([
          seq([if standard {seq([rw([thm("standard_emit")]),@tactics.disj1_tac])} else {@tactics.all_tac},
            rw([thm("fast_emit")]),exs([p,prior,fast_stop]),@tactics.disj2_tac,@tactics.disj2_tac,
            @tactics.disj2_tac,@tactics.disj2_tac,exs([xs]),arw([])]),
          seq([both(lens+[thm("fast_stored_fields"),thm("in_bits")]),@logic.split_conjs(),@int.asm_arith_tac]),
        ]))]),rw([])]))]),kind="theorem")
}

///|
fn route_bound_rules(standard~ : Bool = false) -> Unit raise {
  let enc = if standard {"enc_std_"} else {"enc_"}
  let decoder = if standard {"standard_"} else {"fast_"}
  let q = "(q : Num)"
  let k = "(k : Num)"
  let p = "(p : \{bs})"
  let w = "(wire : \{bs})"
  let z = "(z : \{bs})"
  let ip = "APPEND(\{p},APPEND(\{w},\{z}))"
  let base = "8*LENGTH(\{p})"
  let s = "initial_state(\{base})"
  let path = "\{decoder}path(k,\{ip},seed,input,\{s},q)"
  let _ = lemma("\{enc}path_cursor","∀ k : Num, ∀ ip : \{bs}, ∀ seed : \{bs}, ∀ input : \{bs}, ∀ s : ZState, ∀ q : Num, "+
    "\{decoder}path(k,ip,seed,input,s,q) → cursor(s)+k < q",
    @tactics.thenl(seq([@nums.induct_tac,rw([thm("\{decoder}path"),thm("\{decoder}range"),thm("cursor")]),strip()]),
      @list.List([@int.asm_arith_tac,seq([@tactics.first_x_assum(a=>@tactics.mp_tac(@bool.ispecl(
        @list.List([fast_ip,fast_seed_bytes,source,"(t : ZState)",q].map(tm)),a))),arw([]),@int.asm_arith_tac])])))
  let _ = lemma("\{enc}path_wire","∀ seed : \{bs}, ∀ input : \{bs}, ∀ wire : \{bs}, "+
    "(∀ p : \{bs}, ∀ z : \{bs}, ∃ q : Num, ∃ k : Num, DIV(q+7,8) == LENGTH(p)+LENGTH(wire) && \{path}) → "+
    "\{decoder}wire(seed,input,wire)",
    seq([gen(),rw([thm("\{decoder}wire")]),@tactics.disch_tac,gen(),
      @tactics.first_x_assum(a=>@tactics.mp_tac(@bool.ispecl(@list.List([tm(p),tm(z)]),a))),
      strip(),exs([k,q]),arw([]),@tactics.mp_tac(at("\{enc}path_cursor",[k,ip,fast_seed_bytes,source,s,q])),
      arw([thm("initial_state"),thm("cursor")]),@tactics.mp_tac(@bool.ispecl(@list.List([tm("\{q}+7"),tm("8")]),@arith.thm("DIVISION"))),
      @int.asm_arith_tac]),kind="theorem")
}
