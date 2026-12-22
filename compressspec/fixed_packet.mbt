// Tokens carry the actual source slice for a match. It supplies a witness
// for the greedy matcher's byte comparison. Only its length and distance
// appear on the wire. Fields are (width, low bits) in emission order.

///|
let fields = "List[(Num,Num)]"

///|
fn fixed_packet_rules() -> Unit raise {
  let l = @lists.thm
  let pair = [@pair.thm("FST"),@pair.thm("SND")]
  let ip = "(input : \{bs})"
  let p = "(p : Num)"
  let seed = "(seed : \{bs})"
  let h = "(h : \{bs})"
  let x = "(xs : \{bs})"
  let d = "(d : Num)"
  let b = "(b : Word[8])"

  let tokens = "(ts : List[FixedToken])"
  let u = "(u : FixedToken)"
  @logic.datatype("fixedToken",[("EmitByte",["Word[8]"]),("EmitMatch",[bs,"Num"])])
  prim("field_end","field_end((NIL : \{fields}),(p : Num)) == p && "+
    "field_end(CONS(f,fs),p) == field_end(fs,p+FST(f))",on="list")
  prim("write_fields","write_fields((NIL : \{fields}),\{ip},\{p}) == true && "+
    "write_fields(CONS(f,fs),input,p) == (fixed_field(input,p,FST(f),SND(f)) && write_fields(fs,input,p+FST(f)))",on="list")
  prim("pack_fields","pack_fields((NIL : \{fields})) == (0,0) && "+
    "pack_fields(CONS(f,fs)) == append_bits(SND(f),FST(f),FST(pack_fields(fs)),SND(pack_fields(fs)))",on="list")
  let li = "fixed_length_index(LENGTH(xs))"
  let di = "fixed_distance_index(d)"
  let sym = "257+\{li}"
  prim("token_fields","token_fields(EmitByte(b)) == [(fixed_width(val(b)),fixed_litlen(val(b)))] && "+
    "token_fields(EmitMatch(xs,d)) == [(fixed_width(\{sym}),fixed_litlen(\{sym})),"+
    "(EL(\{li},len_extra),LENGTH(xs)-EL(\{li},len_base)),(5,fixed_dist(\{di})),"+
    "(EL(\{di},dist_extra),d-EL(\{di},dist_base))]",on="fixedToken")
  prim("token_ok","token_ok(EmitByte(b),\{seed},\{h}) == true && "+
    "token_ok(EmitMatch(xs,d),seed,h) == (3 <= LENGTH(xs) && LENGTH(xs) <= 258 && "+
    "match_span(APPEND(seed,REVERSE(h)),xs,d))",on="fixedToken")
  prim("token_push","token_push(EmitByte(b),\{h}) == CONS(b,h) && "+
    "token_push(EmitMatch(xs,d),h) == APPEND(REVERSE(xs),h)",on="fixedToken")
  prim("token_stream","token_stream((NIL : List[FixedToken])) == (NIL : \{fields}) && "+
    "token_stream(CONS(u,ts)) == APPEND(token_fields(u),token_stream(ts))",on="list")
  prim("token_replay","token_replay((NIL : List[FixedToken]),\{h}) == h && "+
    "token_replay(CONS(u,ts),h) == token_replay(ts,token_push(u,h))",on="list")
  prim("tokens_ok","tokens_ok((NIL : List[FixedToken]),\{seed},\{h}) == true && "+
    "tokens_ok(CONS(u,ts),seed,h) == (token_ok(u,seed,h) && tokens_ok(ts,seed,token_push(u,h)))",on="list")
  def("fixed_block_fields","fixed_block_fields(last,\{tokens}) == "+
    "CONS((3,if last { 3 } else { 2 }),APPEND(token_stream(ts),[(7,0)]))")
  def("encode_fixed_block","encode_fixed_block(last,ts) == pack_fields(fixed_block_fields(last,ts))")
  let _ = lemma("field_end_append","∀ fs : \{fields}, ∀ gs : \{fields}, ∀ p : Num, "+
    "field_end(APPEND(fs,gs),p) == field_end(gs,field_end(fs,p))",
    seq([@lists.list_induct_tac,arw([thm("field_end"),l("APPEND")])]))
  let _ = lemma("write_fields_append","∀ fs : \{fields}, ∀ gs : \{fields}, "+gz_vars+
    "write_fields(APPEND(fs,gs),input,p) == (write_fields(fs,input,p) && write_fields(gs,input,field_end(fs,p)))",
    seq([@lists.list_induct_tac,arw([thm("write_fields"),thm("field_end"),l("APPEND"),@class.taut(tm("((a && b) && c) == (a && (b && c))"))])]))
  let _ = lemma("field_end_width","∀ fs : \{fields}, ∀ p : Num, field_end(fs,p) == p+SND(pack_fields(fs))",
    seq([@lists.list_induct_tac,arw(pair+[thm("pack_fields"),thm("field_end"),thm("append_bits"),
      @arith.thm("ADD_CLAUSES"),@arith.thm("ADD_ASSOC")])]))
  let build = (i : Int,extra : Array[String]) => {
    seq([rw([thm("fast_emit")]),@tactics.exists_tac(tm(p)),@tactics.exists_tac(tm(h)),@tactics.exists_tac(tm("(last : Bool)"))]+
      Array::make(i,@tactics.disj2_tac)+[@tactics.disj1_tac]+extra.map(s=>@tactics.exists_tac(tm(s)))+[arw([])])
  }
  let env = fixed_env+"∀ whole : \{bs}, "
  let state = "ZState(p,h,\{fixed_phase})"
  let cons = ["fast_range","cursor","history","produced"].map(thm)+[l("LENGTH"),l("LENGTH_APPEND"),l("LENGTH_REVERSE")]
  let _ = lemma("fixed_byte_range",env+"∀ b : Word[8], fixed_symbol_field(input,p,val(b)) && "+
    "LENGTH(CONS(b,h)) <= LENGTH(whole) → fast_range(input,seed,whole,\{state},false,"+
    "ZState(p+fixed_width(val(b)),CONS(b,h),\{fixed_phase}))",
    seq([gz_strip,rw(cons),@tactics.thenl(@tactics.conj_tac,@list.List([build(1,[b]),
      seq([@tactics.assume_tac(at("fixed_width_range",["val(\{b})"])),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("fixed_symbol_field"),thm("fixed_field"),thm("in_bits"),l("LENGTH")]))),
        @int.asm_arith_tac])]))]))
  let _ = lemma("fixed_copy_range",env+"∀ xs : \{bs}, ∀ d : Num, 3 <= LENGTH(xs) && LENGTH(xs) <= 258 && "+
    "match_span(APPEND(seed,REVERSE(h)),xs,d) && fixed_match_fields(input,p,LENGTH(xs),d) && "+
    "LENGTH(APPEND(REVERSE(xs),h)) <= LENGTH(whole) → fast_range(input,seed,whole,\{state},false,"+
    "ZState(fixed_match_end(p,LENGTH(xs),d),APPEND(REVERSE(xs),h),\{fixed_phase}))",
    seq([gz_strip,rw(cons),@tactics.thenl(@tactics.conj_tac,@list.List([build(2,[x,d]),
      seq([rw([thm("fixed_match_end")]),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("fixed_match_fields"),thm("fixed_field"),thm("in_bits"),
          l("LENGTH_APPEND"),l("LENGTH_REVERSE")]))),@int.asm_arith_tac])]))]))
  let _ = lemma("fixed_token_range",env+"∀ u : FixedToken, token_ok(u,seed,h) && write_fields(token_fields(u),input,p) && "+
    "LENGTH(token_push(u,h)) <= LENGTH(whole) → LENGTH(h) <= LENGTH(whole) && fast_range(input,seed,whole,\{state},false,"+
    "ZState(field_end(token_fields(u),p),token_push(u,h),\{fixed_phase}))",
    seq([gz_gen,@tactics.struct_cases_tac(@bool.spec(tm(u),@ind_types.cases("fixedToken"))),
      rw(["token_fields","field_end","token_ok","token_push","write_fields"].map(thm)+pair),gz_strip,
      @tactics.first(@list.List([@logic.solve(seq([
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([l("LENGTH"),l("LENGTH_APPEND"),l("LENGTH_REVERSE")]))),@int.asm_arith_tac])),
        seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([@equal.gsym(thm("fixed_symbol_field"))]))),store_simp([thm("fixed_byte_range")]),
          rw([@equal.gsym(thm("fixed_match_end"))]),@tactics.match_mp_tac(thm("fixed_copy_range")),
          arw([thm("fixed_match_fields")])])]))]))
}
