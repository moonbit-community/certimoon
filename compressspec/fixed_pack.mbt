///|
fn fixed_pack_rules() -> Unit raise {
  let a = @arith.thm
  let l = @lists.thm
  let pair = [@pair.thm("FST"),@pair.thm("SND")]
  let h = "(h : (Num,Num))"
  let t = "(t : \{fields})"
  let ip = "(input : \{bs})"
  let p = "(p : Num)"
  let width = "SND(pack_fields(\{t}))"
  let bits = "FST(pack_fields(\{t}))"
  let _ = lemma("append_bits_bound","∀ n : Num, ∀ k : Num, ∀ x : Num, ∀ y : Num, "+
    "x < EXP(2,n) && y < EXP(2,k) → x+EXP(2,n)*y < EXP(2,n+k)",
    seq([gz_strip,have("EXP(2,(n : Num))*SUC((y : Num)) <= EXP(2,n)*EXP(2,(k : Num))",
      seq([@tactics.match_mp_tac(a("LE_MULT2")),@int.asm_arith_tac])),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([a("MULT_CLAUSES")]))),rw([a("EXP_ADD")]),@int.asm_arith_tac]))
  prim("packet_legal","packet_legal((NIL : \{fields})) == true && packet_legal(CONS(f,fs)) == "+
    "(SND(f) < EXP(2,FST(f)) && packet_legal(fs))",on="list")
  let _ = lemma("packet_append","∀ fs : \{fields}, ∀ gs : \{fields}, "+
    "packet_legal(APPEND(fs,gs)) == (packet_legal(fs) && packet_legal(gs))",
    seq([@lists.list_induct_tac,arw([thm("packet_legal"),l("APPEND"),@class.taut(tm("((a && b) && c) == (a && (b && c))"))])]))
  let unfold = [thm("pack_fields"),thm("packet_legal"),thm("append_bits")]+pair
  let _ = lemma("pack_fields_bound","∀ fs : \{fields}, packet_legal(fs) → FST(pack_fields(fs)) < EXP(2,SND(pack_fields(fs)))",
    seq([@lists.list_induct_tac,rw(unfold),store_calc,rw([]),gz_strip,
      @tactics.match_mp_tac(thm("append_bits_bound")),store_simp([])]))
  let _ = lemma("pack_fields_inverse","∀ fs : \{fields}, "+gz_vars+"∀ k : Num, "+
    "packet_legal(fs) && in_bits(input,p,SND(pack_fields(fs))) && "+
    "le_bits(input,p,SND(pack_fields(fs))+k) == FST(pack_fields(fs)) → write_fields(fs,input,p)",
    @tactics.thenl(@lists.list_induct_tac,@list.List([
      rw([thm("write_fields")]),
      seq([rw(unfold+[thm("write_fields"),thm("in_bits"),@equal.gsym(a("ADD_ASSOC"))]),gz_strip,
        @tactics.mp_tac(at("append_bits_inverse",[ip,p,"FST(\{h})","\{width}+(k : Num)","SND(\{h})",bits])),
        arw([thm("append_bits"),@pair.thm("FST")]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
        arw([thm("fixed_field"),thm("in_bits")]),
        @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.ispecl(@list.List([ip,"\{p}+FST(\{h})","(k : Num)"].map(tm)),t))),
        arw([thm("in_bits")]),@tactics.thenl(@tactics.ants_tac,@list.List([@int.asm_arith_tac,seq([@tactics.disch_tac,arw([]),@int.asm_arith_tac])]))]),
    ])),kind="theorem")
  let _ = lemma("token_fields_legal","∀ u : FixedToken, ∀ seed : \{bs}, ∀ prior : \{bs}, "+
    "token_ok(u,seed,prior) → packet_legal(token_fields(u)) && 1 <= SND(pack_fields(token_fields(u)))",
    seq([gz_gen,@tactics.struct_cases_tac(@bool.spec(tm("(u : FixedToken)"),@ind_types.cases("fixedToken"))),
      rw(unfold+["token_fields","token_ok","fixed_litlen","fixed_dist","match_span"].map(thm)+[thm("reverse_bits_bound")]),
      gz_strip,store_simp([thm("fixed_length_index_correct"),thm("fixed_distance_index_correct")]),
      @tactics.first(@list.List([
        @logic.solve(seq([@tactics.mp_tac(at("fixed_width_range",["val((a : Word[8]))"])),@int.asm_arith_tac])),
        @logic.solve(@int.asm_arith_tac),
      ]))]))
  let _ = lemma("token_stream_legal","∀ ts : List[FixedToken], ∀ seed : \{bs}, ∀ prior : \{bs}, "+
    "tokens_ok(ts,seed,prior) → packet_legal(token_stream(ts)) && LENGTH(ts) <= SND(pack_fields(token_stream(ts)))",
    @tactics.thenl(@lists.list_induct_tac,@list.List([
      seq([rw(unfold+[thm("token_stream"),l("LENGTH")]),@int.arith_tac]),
      seq([rw([thm("token_stream"),thm("tokens_ok"),thm("packet_append"),l("LENGTH")]),gz_gen,
        @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
        fixed_fact("token_fields_legal",["(h : FixedToken)","(seed : \{bs})","(prior : \{bs})"],arw([])),
        @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.ispecl(@list.List([tm("(seed : \{bs})"),tm("token_push((h : FixedToken),(prior : \{bs}))")]),t))),
        arw([]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
        @tactics.mp_tac(at("field_end_append",["token_fields((h : FixedToken))","token_stream((t : List[FixedToken]))","0"])),
        arw([thm("field_end_width")]),@int.asm_arith_tac]),
    ])))
  let _ = lemma("fixed_block_legal","∀ ts : List[FixedToken], ∀ seed : \{bs}, ∀ prior : \{bs}, ∀ last : Bool, "+
    "tokens_ok(ts,seed,prior) → packet_legal(fixed_block_fields(last,ts)) && SUC(LENGTH(ts)) <= SND(encode_fixed_block(last,ts))",
    seq([gz_strip,fixed_fact("token_stream_legal",["(ts : List[FixedToken])","(seed : \{bs})","(prior : \{bs})"],arw([])),
      arw(pair+["fixed_block_width","fixed_block_fields","packet_legal","packet_append"].map(thm)),store_calc,
      gz_split([]),@int.asm_arith_tac]))
}
