///|
fn stream_finish_rules() -> Unit raise {
  let f = "(f : Num)"
  let m = "(m : Num)"
  let d = "(d : Option[\{bs}])"
  let w = "(w : \{bs})"
  let cs = "(cs : \{chunks_ty})"
  let x = "stream_flat(\{cs})"
  let args = [f,m,d,x,w]
  let e = "stream_frame(\{f},\{d},\{x},\{w})"
  let space = "deflate_bound(LENGTH(\{x}),stream_overhead(\{f},\{d}))"
  let bound = "stream_call_bound(\{cs},stream_overhead(\{f},\{d}))"
  def("stream_call_bound","stream_call_bound(cs,h) == LENGTH(cs)+deflate_bound(LENGTH(stream_flat(cs)),h)+1")
  let drive = "stream_drive(\{bound},\{cs},\{e},caps,u,v,0)"
  let tail = "APPEND(\{e},z),limit)"
  let decode = "(if f == 0 {spec_flate_dict_into(fast_seed(d),\{tail}} else if f == 1 {"+
    "spec_zlib_dict_into(d,\{tail}} else {spec_gzip_member_into(\{tail}})"
  let finish = "LENGTH(\{e}) <= \{space} && "+
    "(∃ steps : Num, \{drive} == (\{x},\{e},steps) && 0 < steps && steps <= \{bound}) && "+
    "(∀ z : \{bs}, ∀ limit : Num, LENGTH(\{x}) <= limit → \{decode} == Ok(\{x},LENGTH(\{e})))"
  let vars = stream_format_vars+"∀ cs : \{chunks_ty}, ∀ caps : \{sched_ty}, ∀ u : \{sched_ty}, ∀ v : \{sched_ty}, "
  let ready = "f <= 2 && m <= 2 && (∀ j : Num, 0 < caps(j))"
  let ok = "stream_payload(m,stream_seed(f,d),\{x},w)"
  let proof = lemma("stream_chunks_inverse",vars+"∀ w : \{bs}, \{ready} && \{ok} → \{finish}",
    seq([gz_gen,@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      fixed_fact("stream_frame_bound",args,arw([])),
      @tactics.mp_tac(at("stream_frame_inverse",args)),arw([]),
      @tactics.disch_then(t=>rw([t])),
      @tactics.match_mp_tac(thm("stream_driver_termination")),arw([thm("stream_call_bound")]),
      @int.asm_arith_tac]),kind="theorem",
    doc="For every valid block witness and every schedule, all input chunks and all wire bytes are accounted for. Decoding stops at exactly the member boundary for any trailing bytes.")
  let schedule = ["caps","u","v"].map(k=>"(\{k} : \{sched_ty})")
  let stored = "spec_store_blocks(\{x})"
  let _ = lemma("stream_chunks_exist",vars+"\{ready} → (∃ w : \{bs}, \{ok} && \{finish})",
    seq([gz_gen,@tactics.disch_tac,@tactics.exists_tac(tm(stored)),
      @tactics.mp_tac(@bool.ispecl(@list.List(([f,m,d,cs]+schedule+[stored]).map(tm)),proof)),
      arw([thm("stream_payload")])]),kind="theorem",
    doc="The stored fallback is always a legal choice. The preceding universal result also covers mixed fixed and dynamic paths.")
}
