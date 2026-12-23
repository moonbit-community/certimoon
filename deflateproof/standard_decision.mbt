// Link validate_runs and price_dynamic to the same tape, candidate and
// control words. Both early exits discard the scratch representation
// while retaining every byte of the frame and the caller's old cursor.

///|
fn quote_target(k : Int, scope : String) -> @kernel.Term raise {
  let f = std_try_spec()
  let rp = body_post("(\{f.post})")
  let vars = f.binders()+quote_names(k)
  tm(module_vars+vars.map(v=>"∀ \{v}, ").join("")+
    "sl_triple_g(\{scope}_spec(inst),fs,tabs,inst,\{rp},\{quote_state(k,false)},NIL,\{quote_state(k+1,true)},[\{rp}])")
}

///|
fn quote_args(k : Int) -> Array[String] {
  let mem = quote_arrays(if k==0 {check_initial} else {check_ws})
  let keep = (remove : Array[Int],skip : Array[Int])=>{
    let rest = []
    for i,t in quote_keep() {if !remove.contains(i) {rest.push(t)}}
    for i,t in mem {if !skip.contains(i) {rest.push(t)}}
    build_framed(quote_facts(k),rest)
  }
  if k==0 {
    [inst,std_tree_ptr,alpha_ll,alpha_dl,alpha_cl,check_nc,check_nr,check_proposed,check_initial,keep([],[2,4,6,7,8])]
  } else {
    [inst,wp,candidate_tape,alpha_ll,alpha_dl,quote_count,chunk,quote_bits,fast_stop,fast_rate,wire_bits,
      keep([3,9],[0,2,4])]
  }
}

///|
fn quote_restore() -> @tactics.Tactic raise {
  let l = @lists.thm
  let inputs = [wp,alpha_ll,alpha_dl,alpha_cl,quote_front,check_proposed,quote_end,fast_ts]+quote_gap+[check_ws]
  seq([get_fact("enc_dest",[wp,"64"]),get_fact("enc_dest",[wp,"327744"]),
    get_fact("enc_quote_layout",inputs,tac=arw([])),take_star(),
    arw([l("HD"),l("LENGTH_APPEND"),l("LENGTH_MAP"),@equal.gsym(@arith.thm("ADD_ASSOC"))]+star_rules()),calc(),arw(star_rules()),strip(),arw([]),@int.asm_arith_tac])
}

///|
fn quote_unfold() -> @tactics.Tactic raise {
  seq([both([thm("wasm_bool_zero")]),@tactics.first_x_assum(t=>{
    let (p,_) = @basics.dest_imp(@kernel.concl(t))
    if @basics.aconv(p,tm("!(\{as_word("rc")} == word(0))")) {
      seq([@tactics.mp_tac(t),@tactics.thenl(@tactics.ants_tac,@list.List([arw([]),@tactics.disch_then(@tactics.strip_assume_tac)]))])
    } else {@tactics.no_tac}
  })])
}

///|
fn quote_part(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm],k : Int) -> BoundBody raise {
  let a = @arith.thm
  let w = @words.thm
  let l = @lists.thm
  let name = if k==0 {"validate_runs"} else {"price_dynamic"}
  let target = pick(funcs,name)
  let args = quote_args(k)
  let body = quote_target(k,funcs[0].scope)
  let bounds = [120,129,146]
  let code = std_ops("try_dynamic")[bounds[k]:bounds[k+1]].to_owned()
  let base = get_fact("enc_dest",[wp,"327744"])
  let scan = get_fact("enc_scan_size",[fast_hist,xs,chunk,fast_ts],tac=arw([]))
  let norms = [@equal.gsym(a("ADD_ASSOC")),l("LENGTH_APPEND"),l("LENGTH_MAP"),
    @equal.gsym(w("WORD_MUL")),@equal.gsym(w("WORD_ADD")),a("MULT_SYM")]+star_rules()
  let close = seq([base,scan,take_star(),arw(norms),calc(),arw(star_rules()),strip(),arw([]),@int.asm_arith_tac])
  let reject = seq([exs(["(NIL : List[Value])",values([zero])]),rw([l("APPEND")]),exs([as_word(zero)]),rw([]),exs([fast_ts,fast_pool,fast_slots,quote_scratch(check_ws)]),quote_restore()])
  let remain = quote_names(k+1).filter(v=>v!="nr : Num").map(v=>"(\{v})")
  let accept = if k==0 {
    seq([quote_unfold(),get_fact("enc_quote_preserved",[alpha_ll,alpha_dl,alpha_cl,check_nc,check_ws,check_initial],tac=arw([])),
      exs(remain),close])
  } else {
    seq([quote_unfold(),get_fact("enc_quote_size",[fast_stop,wire_bits,chunk,quote_rate,fast_rate],tac=arw([])),exs(remain),close])
  }
  let parts = cuts(funcs,specs,body,"quote_\{k}",code,[(target.ordinal,args)],_=>quote_regs(k),_=>[],
    [[close],[reject,accept]],{},rules=build_call_rules())
  let proof : ArmPart = {body,steps:parts,hidden:[]}
  proof.priced(funcs,specs).hide(quote_names(k))
}

///|
fn quote_capacity(scope : String) -> Fragment raise {
  let rp = body_post("(\{std_try_spec().post})")
  let ctx = build_framed(quote_facts(2),quote_keep()+quote_arrays(check_ws))
  let regs = quote_regs(2)
  let check = checked_fragment("enc_std_preflight").subst(only_registers(regs)+[
    ("(avail : Num)",transaction_space),("(needed : Num)",quote_price),("(fp : \{rty})",ctx),
    ("(G : \{@logic.specs_ty})","\{scope}_spec((inst : Inst))"),(build_labels,"[\{rp}]")])
  let before = quote_state(2,false)
  let success = quote_state(3,true)
  let enter = seq([rw(build_call_rules()),gen(),@tactics.disch_then(@tactics.strip_assume_tac),arw([]),@int.asm_arith_tac])
  let ret = [quote_rate,candidate_tape,fast_slots,quote_scratch(check_ws),wire_bytes,"0","0",as_word(zero),as_word(zero)]
  let error = seq([rw(build_call_rules()),strip(),exs([as_word(full)]),arw([]),
    @tactics.conv_tac(@words.word_reduce_conv),rw([]),exs(ret),
    have("!(\{quote_room})",@int.asm_arith_tac),arw([]),quote_restore()])
  let ok = seq([rw(build_call_rules()),strip(),exs(quote_names(3).map(t=>"(\{t})")),arw([]),strip(),arw([]),@int.asm_arith_tac])
  check.returns(rp,error).post(success,ok).pre(tm(before),enter).subst([]).hide(quote_names(2))
}

///|
fn quote_link(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm],module_th : @kernel.Thm) -> Fragment raise {
  let joined = quote_part(funcs,specs,0).then_(quote_part(funcs,specs,1))
  let rule = @bool.spec_all(module_th)
  let table = @kernel.assume_rule(@basics.dest_imp(@kernel.concl(rule)).0)
  let ok = @bool.mp(rule,table)
  let capcheck = quote_capacity(funcs[0].scope)
  let raw : Fragment = {safe:joined.safe,term:(joined.bound)(table,ok)}
  let start = seq([gen(),@tactics.disch_tac,@tactics.match_mp_tac(@equal.conv_rule(beta(),thm("enc_quote_start"))),use_hypotheses()])
  let checked = raw.pre(tm(candidate_state()),start)
  let safe = compose(checked.safe,capcheck.safe)
  let term = @logic.term_seq(ok,checked.safe,checked.term,@bool.prove_hyp(ok,capcheck.term))
  let ops = std_ops("try_dynamic")
  let code = @lists.mk_list(@list.List(ops[120:150].to_owned()),@kernel.type_of(ops[0]))
  assert_true(@basics.aconv(code,@logic.triple_l_terms(@kernel.concl(safe)).1))
  @logic.record("enc_try_quote",@bool.gen_all(safe),kind="theorem")
  @logic.record("enc_try_quote_bound",@bool.gen_all(@bool.disch_all(term)),kind="theorem")
  {safe,term}
}

///|
fn quote_native(prefix : Fragment,suffix : Fragment,module_th : @kernel.Thm) -> Unit raise {
  let rule = @bool.spec_all(module_th)
  let table = @kernel.assume_rule(@basics.dest_imp(@kernel.concl(rule)).0)
  let safe = compose(prefix.safe,suffix.safe)
  let term = @logic.term_seq(@bool.mp(rule,table),prefix.safe,prefix.term,suffix.term)
  @logic.record("enc_try_priced",@bool.gen_all(safe),kind="theorem")
  @logic.record("enc_try_priced_bound",@bool.gen_all(@bool.disch_all(term)),kind="theorem")
}
