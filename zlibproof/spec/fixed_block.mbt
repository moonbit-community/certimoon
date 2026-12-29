///|
fn fixed_block_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let ip = "(input : \{bs})"
  let p = "(p : Num)"
  let seed = "(seed : \{bs})"
  let prior = "(prior : \{bs})"
  let xs = "(xs : \{bs})"
  let q = "(q : Num)"
  let k = "(k : Num)"
  let u = "(h : FixedToken)"
  let last = "(last : Bool)"
  let next = "field_end(token_fields(\{u}),\{p})"
  let push = "token_push(\{u},\{prior})"
  let env = gz_vars+"∀ seed : \{bs}, ∀ prior : \{bs}, ∀ last : Bool, ∀ xs : \{bs}, "
  let end_ = "field_end(token_stream(ts),p)"
  let output = "token_replay(ts,prior)"
  let _ = lemma("fixed_tokens_inverse","∀ ts : List[FixedToken], "+env+"∀ k : Num, ∀ q : Num, "+
    "tokens_ok(ts,seed,prior) && write_fields(token_stream(ts),input,p) && LENGTH(\{output}) <= LENGTH(xs) && "+
    "fast_path(k,input,seed,xs,ZState(\{end_},\{output},\{fixed_phase}),q) → "+
    "LENGTH(prior) <= LENGTH(xs) && fast_path(LENGTH(ts)+k,input,seed,xs,ZState(p,prior,\{fixed_phase}),q)",
    @tactics.thenl(@lists.list_induct_tac,@list.List([
      seq([rw([l("LENGTH"),a("ADD_CLAUSES")]+["tokens_ok","token_stream","token_replay","write_fields","field_end"].map(thm))]),
      seq([rw([l("LENGTH"),a("ADD_CLAUSES")]+["tokens_ok","token_stream","token_replay","write_fields_append","field_end_append"].map(thm)),
        gz_gen,@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
        @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.ispecl(@list.List([ip,next,seed,push,last,xs,k,q].map(tm)),t))),
        @tactics.thenl(@tactics.ants_tac,@list.List([arw([]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t))])),
        fixed_fact("fixed_token_range",[ip,p,seed,prior,last,xs,u],arw([])),
        arw([thm("fast_path")]),@tactics.exists_tac(tm("ZState(\{next},\{push},Tokens(\{last},fixed_litlen_lengths,fixed_dist_lengths))")),arw([])]),
    ])),kind="theorem")
  let con = ["fast_range","cursor","history","produced"].map(thm)
  let eof = "ZState(p,prior,\{fixed_phase})"
  let _ = lemma("fixed_eob_range",env+"fixed_field(input,p,7,0) && LENGTH(prior) <= LENGTH(xs) → "+
    "fast_range(input,seed,xs,\{eof},last,ZState(p+7,prior,Header))",
    seq([gz_strip,rw(con),@tactics.thenl(@tactics.conj_tac,@list.List([
      seq([rw([thm("fast_emit")]),@tactics.exists_tac(tm(p)),@tactics.exists_tac(tm(prior)),@tactics.exists_tac(tm(last)),
        @tactics.disj2_tac,@tactics.disj2_tac,@tactics.disj2_tac,@tactics.disj1_tac,
        rw(["fixed_symbol_field","fixed_litlen","fixed_code","fixed_width"].map(thm)),store_calc,rw([]),
        rw([arith("7 == SUC(SUC(SUC(SUC(SUC(SUC(SUC(0)))))))"),thm("reverse_bits")]),store_calc,arw([])]),
      seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("fixed_field"),thm("in_bits")]))),@int.asm_arith_tac]),
    ]))]))
  let _ = lemma("fixed_header_range",env+"fixed_field(input,p,3,if last { 3 } else { 2 }) && LENGTH(prior) <= LENGTH(xs) → "+
    "fast_range(input,seed,xs,ZState(p,prior,Header),false,ZState(p+3,prior,\{fixed_phase}))",
    seq([rw([thm("fixed_field")]),gz_strip,rw(con),@tactics.thenl(@tactics.conj_tac,@list.List([
      seq([rw([thm("fast_emit")]),@tactics.exists_tac(tm(p)),@tactics.exists_tac(tm(prior)),@tactics.exists_tac(tm(last)),
        @tactics.disj1_tac,arw([]),@tactics.mp_tac(at("stream_bit_bound",[ip,p])),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([arith("3 == SUC(2)"),thm("le_bits")]))),
        @tactics.disch_tac,@class.asm_cases_tac(tm(last)),@tactics.pop_assum(t=>seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([t]))),rw([t])])),
        have("le_bits(\{ip},\{p}+1,2) == 1",@int.asm_arith_tac),@int.asm_arith_tac]),
      seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("in_bits")]))),@int.asm_arith_tac]),
    ]))]))
}

///|
fn fixed_composition_rules() -> Unit raise {
  let ip = "(input : \{bs})"
  let p = "(p : Num)"
  let seed = "(seed : \{bs})"
  let prior = "(prior : \{bs})"
  let xs = "(xs : \{bs})"
  let q = "(q : Num)"
  let k = "(k : Num)"
  let ts = "(ts : List[FixedToken])"
  let last = "(last : Bool)"
  let vars = gz_vars+"∀ seed : \{bs}, ∀ prior : \{bs}, ∀ last : Bool, ∀ xs : \{bs}, ∀ k : Num, ∀ q : Num, "
  def("fast_continue","fast_continue(k,input,seed,xs,last,p,prior,q) == "+
    "(if last { k == 0 && p == q && prior == REVERSE(xs) } else { "+
    "∃ j : Num, k == SUC(j) && fast_path(j,input,seed,xs,ZState(p,prior,Header),q) })")
  let _ = lemma("fast_continue_path","∀ k : Num, ∀ input : \{bs}, ∀ seed : \{bs}, ∀ xs : \{bs}, ∀ s : ZState, "+
    "∀ last : Bool, ∀ p : Num, ∀ prior : \{bs}, ∀ q : Num, "+
    "fast_range(input,seed,xs,s,last,ZState(p,prior,Header)) && fast_continue(k,input,seed,xs,last,p,prior,q) → "+
    "fast_path(k,input,seed,xs,s,q)",
    seq([gz_gen,rw([thm("fast_continue")]),@class.cond_cases_tac,arw([]),gz_strip,@logic.subst_vars(),
      arw([thm("fast_path")]),@tactics.exists_tac(tm("ZState(\{p},\{prior},Header)")),arw([])]))
  let pos = "field_end(token_stream(\{ts}),\{p}+3)"
  let out = "token_replay(\{ts},\{prior})"
  let _ = lemma("fixed_block_inverse",vars+"∀ ts : List[FixedToken], "+
    "tokens_ok(ts,seed,prior) && write_fields(fixed_block_fields(last,ts),input,p) && LENGTH(\{out}) <= LENGTH(xs) && "+
    "fast_continue(k,input,seed,xs,last,\{pos}+7,\{out},q) → "+
    "fast_path(SUC(LENGTH(ts)+k),input,seed,xs,ZState(p,prior,Header),q)",
    seq([rw(["fixed_block_fields","write_fields","write_fields_append"].map(thm)+[@pair.thm("FST"),@pair.thm("SND")]),gz_strip,
      fixed_fact("fixed_eob_range",[ip,pos,seed,out,last,xs],arw([])),
      fixed_fact("fast_continue_path",[k,ip,seed,xs,"ZState(\{pos},\{out},Tokens(\{last},fixed_litlen_lengths,fixed_dist_lengths))",last,"\{pos}+7",out,q],arw([])),
      fixed_fact("fixed_tokens_inverse",[ts,ip,"\{p}+3",seed,prior,last,xs,k,q],arw([])),
      rw([thm("fast_path")]),@tactics.exists_tac(tm("ZState(\{p}+3,\{prior},Tokens(\{last},fixed_litlen_lengths,fixed_dist_lengths))")),
      arw([]),@tactics.match_mp_tac(thm("fixed_header_range")),arw([])]),kind="theorem",
    doc="The header, any sequence of validated literal or match tokens and the EOB compose at an arbitrary bit offset. A non-final EOB passes the unrounded bit cursor to the next block.")
  let _ = lemma("fixed_block_width","∀ last : Bool, ∀ ts : List[FixedToken], "+
    "SND(encode_fixed_block(last,ts)) == 3+SND(pack_fields(token_stream(ts)))+7",
    seq([gz_gen,@tactics.mp_tac(at("field_end_width",["fixed_block_fields(\{last},\{ts})","0"])),
      rw([thm("encode_fixed_block")]),@simp.once_rewrite_tac(ths([thm("fixed_block_fields")])),
      rw([thm("field_end"),thm("field_end_append"),@pair.thm("FST"),@arith.thm("ADD_CLAUSES")]),
      rw([thm("field_end_width")]),@int.arith_tac]),kind="theorem")
}
