// A witness per block is sufficient. Neither the traversal nor the
// framing proof has to predict the contents of any hash bucket.

///|
let fast_wire_out = "(out : \{bs})"

///|
let fast_walk_start = "enc_walk(k,seed,NIL,input,NIL,0,0,out)"

///|
fn fast_walk_rules() -> Unit raise {
  let xs0 = "(out : \{bs})"
  let k = "(k : Num)"
  let step = fast_loop_args+[fast_ts,packet_next,packet_y,packet_s]
  let wire = "fast_wire(seed,input,out)"
  let len = "LENGTH(out) <= deflate_bound(LENGTH(input),0)"
  let extra = "store_extra(\{chunk})"
  let vars = "∀ out : \{bs}, "
  let us = "seed,lead,xs,wire,carry,rembits,out"
  let next = "seed,\{lnext},\{rest},next,y,s,out"
  let some = "(∃ ts : \{token_list}, ∃ next : \{bs}, ∃ y : Num, ∃ s : Num, \{fast_loop_step} && "
  prim("enc_walk","enc_walk(0,\{us}) == (\{is_end} && \{some}out == next)) && "+
    "enc_walk(SUC(k),\{us}) == (!(\{is_end}) && \{some}enc_walk(k,\{next})))")
  let _ = lemma("enc_partition_count","∀ xs : \{bs}, "+
    "(if \{is_end} { \{extra} == 0 } else { \{extra} == SUC(store_extra(LENGTH(\{rest}))) })",
    seq([gen(),@class.asm_cases_tac(tm("\{chunk} > 32768")),
      arw([thm("enc_part"),thm("enc_rest"),thm("length_drop")]),
      @tactics.first(@list.List([
        solve(seq([@tactics.match_mp_tac(thm("enc_short")),arw([])])),
        seq([have("32768 <= \{chunk}",@int.asm_arith_tac),have("!(32768 == \{chunk})",@int.asm_arith_tac),
          asimp([thm("length_take"),thm("enc_long")])]),
      ]))]))
  let _ = lemma("enc_walk_sound","∀ k : Num, "+fast_loop_vars+vars+
    "\{fast_loop_pre} && enc_walk(k,\{us}) → k == \{extra} && \{wire} && \{len}",
    @tactics.thenl(seq([@nums.induct_tac,gen(),rw([thm("enc_walk")]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t))]),
      @list.List([
        seq([get_fact("enc_stream_final",step,tac=use_hypotheses()),@tactics.mp_tac(at("enc_partition_count",[xs])),
          @tactics.undisch_then(tm(is_end),t=>rw([@bool.eqt_intro(t)])),@tactics.disch_tac,arw([])]),
        seq([get_fact("enc_stream_next",step,tac=use_hypotheses()),
          @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.ispecl(@list.List((fast_loop_more+[xs0]).map(tm)),t))),
          @tactics.thenl(@tactics.ants_tac,@list.List([use_hypotheses(),
            seq([@tactics.mp_tac(at("enc_partition_count",[xs])),arw([]),strip(),arw([])])]))]),
      ])),kind="theorem")
  let _ = lemma("enc_walk_complete","∀ k : Num, ∀ seed : \{bs}, ∀ input : \{bs}, "+vars+
    "\{fast_walk_start} → k == store_extra(LENGTH(input)) && \{wire} && \{len}",
    seq([gen(),@tactics.mp_tac(at("enc_walk_sound",[k,fast_seed_bytes,source,nil,source,nil,"0","0",xs0])),
      rw([thm("enc_stream_init")])]),kind="theorem")
}

///|
fn fast_member_rules() -> Unit raise {
  let l = @lists.thm
  let k = "(k : Num)"
  let d = "(d : Option[\{bs}])"
  let defs = ["fast_zlib","fast_gzip","store_zhead","store_ghead","store_gtail","store_be32","serialise_i32_length",
    "store_bound_extra"].map(thm)+[l("LENGTH"),l("LENGTH_APPEND"),@ind_types.thm("option_DISTINCT"),@equal.gsym(@ind_types.thm("option_DISTINCT"))]
  let params = "∀ k : Num, ∀ input : \{bs}, ∀ out : \{bs}, "
  for (tag,context,seed,encoded,decode,extra) in [
    ("raw","∀ seed : \{bs}, ",fast_seed_bytes,"out","spec_flate_dict_into(seed,","0"),
    ("zlib","∀ d : Option[\{bs}], ","fast_seed(\{d})","fast_zlib(d,input,out)","spec_zlib_dict_into(d,","(if d == NONE { 6 } else { 10 })"),
    ("gzip","",nil,"fast_gzip(input,out)","spec_gzip_member_into(","18"),
  ] {
    let walk = "enc_walk(k,\{seed},NIL,input,NIL,0,0,out)"
    let inverse = "∀ z : \{bs}, ∀ limit : Num, LENGTH(input) <= limit → "+
      "\{decode}APPEND(\{encoded},z),limit) == Ok(input,LENGTH(\{encoded}))"
    let cases = if tag=="zlib" {
      @tactics.struct_cases_tac(@bool.ispec(tm(d),@ind_types.cases("option")))
    } else { @tactics.all_tac }
    let _ = lemma("enc_walk_"+tag+"_inverse",params+context+"\{walk} → "+
      "LENGTH(\{encoded}) <= deflate_bound(LENGTH(input),\{extra}) && (\{inverse})",
      seq([gen(),@tactics.disch_tac,get_fact("enc_walk_complete",[k,seed,source,fast_wire_out],tac=use_hypotheses()),
        @tactics.thenl(@tactics.conj_tac,@list.List([
          seq([cases,both(defs),@int.asm_arith_tac]),
          seq([strip(),@tactics.match_mp_tac(thm("deflate_fast_"+tag+"_inverse")),use_hypotheses()]),
        ]))]),kind="theorem")
  }
}
