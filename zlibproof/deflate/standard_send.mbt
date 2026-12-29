// Instantiate the writer with the very same command tape and scratch
// layout used by the two successful pricing calls. The remaining memory
// includes the scanner's history and the untouched tails of both books.

///|
fn send_args() -> Array[String] {
  let keep = quote_keep()
  let rest = [keep[6],keep[7],keep[10]]
  for i,v in quote_arrays(check_ws) {if ![2,4,8].contains(i) {rest.push(v)}}
  let fr = build_framed(quote_facts(3)+" && "+target_plan,rest)
  [inst,wp,packet_commands,fast_pool,alpha_ll,alpha_dl,check_ws,preamble_count,target_prefix,packet_y,packet_s,dst,buf,
    as_word("word(\{chunk})"),as_word("word(\{quote_price})"),fast_stop,wire_bytes,wire_bits,wire_carry,target_stream,
    as_word("m0"),as_word("m1"),as_word("m4"),as_word("m5"),fr]
}

///|
fn send_part(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm]) -> BoundBody raise {
  let f = std_try_spec()
  let rp = body_post("(\{f.post})")
  let vars = (f.binders()+quote_names(3)+target_names).map(v=>"∀ \{v}, ").join("")
  let p = quote_state(3,false).replace_all(old=state_lambda,new=state_lambda+"(\{target_state}) && ")
  let body = tm(module_vars+vars+"sl_triple_g(\{funcs[0].scope}_spec(inst),fs,tabs,inst,\{rp},\{p},NIL,\{rp},[\{rp}])")
  let code = std_ops("try_dynamic")[150:].to_owned()
  let target = pick(funcs,"emit_dynamic_block")
  let l = @lists.thm
  let w = @words.thm
  let enter = seq([take_star(),arw([l("LENGTH_MAP"),@equal.gsym(w("WORD_ADD"))]+star_rules()),strip(),arw([]),
    @tactics.try_tac(solve(seq([@tactics.first_assum(@tactics.match_mp_tac),arw([])]))),@int.asm_arith_tac])
  let price = as_word("word(\{quote_price})")
  let count = as_word("word(\{quote_count})")
  let out = [quote_rate,candidate_tape,fast_slots,quote_scratch(check_ws),target_written,target_y,target_s,count,as_word("word(2)")]
  let okay = seq([have("!(\{price} == word(0))",seq([rw([@equal.gsym(w("VAL_EQ"))]),val_words_tac(),@int.asm_arith_tac])),
    arw([]),exs(out),arw([l("LENGTH_MAP")]),quote_restore()])
  let parts = cuts(funcs,specs,body,"send",code,[(target.ordinal,send_args())],_=>quote_regs(3),_=>[],[[enter],[okay]],{},rules=build_call_rules())
  let arm : ArmPart = {body,steps:parts,hidden:[]}
  arm.priced(funcs,specs).hide(target_names)
}

///|
fn send_link(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm],module_th : @kernel.Thm) -> Fragment raise {
  let part = send_part(funcs,specs)
  let rule = @bool.spec_all(module_th)
  let table = @kernel.assume_rule(@basics.dest_imp(@kernel.concl(rule)).0)
  let ok = @bool.mp(rule,table)
  let raw : Fragment = {safe:part.safe,term:(part.bound)(table,ok)}
  let start = seq([gen(),@tactics.disch_then(@tactics.strip_assume_tac),
    get_fact("enc_emission_target",packet_inputs+[buf],tac=seq([arw([]),@int.asm_arith_tac])),
    exs(target_vars),arw([])])
  let proof = raw.pre(tm(quote_state(3,false)),start).hide(quote_names(3))
  @logic.record("enc_try_send",@bool.gen_all(proof.safe),kind="theorem")
  @logic.record("enc_try_send_bound",@bool.gen_all(@bool.disch_all(proof.term)),kind="theorem")
  proof
}
