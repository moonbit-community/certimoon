// Each size returned by the proposal is checked before it participates
// in a scratch address. The comparisons in try_dynamic are signed.

///|
fn std_ranges() -> Unit raise {
  let ops = std_ops("try_dynamic")
  let w = @words.thm
  let ranges = "257 <= nl && nl <= 286 && 1 <= nd && nd <= 30"
  let vars = "∀ nl : Num, ∀ nd : Num, ∀ nc : Num, ∀ nr : Num, ∀ rp : \{sassn}, "
  let lc = Array::makei(18,i=>"v\{i}")
  lc[7]="word(nl)"
  lc[8]="word(nd)"
  let req = "nl < 2147483648 && nd < 2147483648"
  let join = (cond : String,b : String)=>join_state(lc,cond,frame).replace_all(old="vs == NIL",new="vs == \{values([b])}")
  let yes = (b : String)=>"wasm_bool(\{b})"
  let combine = lemma("enc_range_or","∀ p : Bool, ∀ q : Bool, word_or(wasm_bool(p),wasm_bool(q)) == wasm_bool(p || q)",
    seq([gen(),@class.bool_cases_tac(tm("(p : Bool)")),@class.bool_cases_tac(tm("(q : Bool)")),
      rw([@wasm.thm("wasm_bool")]),@tactics.conv_tac(@words.word_reduce_conv),rw([])]))
  let check = (ns : Array[String])=>seq(
    ns.map(n=>get_fact("enc_std_small",[n]))+
    [both([combine,thm("enc_or_zero"),thm("wasm_bool_zero"),w("WORD_ILT"),w("WORD_ILE"),w("WORD_IGT"),@equal.gsym(w("WORD_ADD"))]),
      @tactics.rule_assum_tac(t=>@equal.conv_rule(@words.word_reduce_conv,t)),@tactics.conv_tac(@words.word_reduce_conv),
      both([]),arw([@wasm.thm("wasm_bool")]),
      @tactics.repeat_tac(@class.cond_cases_tac),arw([]),@int.asm_arith_tac])
  let fail = (valid : String)=>state_lambda+"vs == \{values([zero])} && !(\{valid}) && \{frame}(h)"
  let nl = "(nl : Num)"
  let nd = "(nd : Num)"
  let one = check([nl,nd])
  let out = join(req,yes("!(\{ranges})"))
  let tree = fragment("std_sizes",vars+fast_regs(lc),fail(ranges),join_state(lc,req,frame),
    ops[55:60].to_owned(),join_state(lc,ranges,frame),"labs",[one,one,one,return_value()],
    afters=[out])
  std_record_bound("std_sizes",tree)
  for (name,reg,param,start,valid) in [
    ("std_ncl",9,"nc",81,"4 <= nc && nc <= 19"),
    ("std_nr",11,"nr",64,"1 <= nr && nr <= nl+nd"),
  ] {
    let extra = if reg==9 {"nc < 2147483648"} else {"nr < 2147483648 && "+ranges}
    let before = join(extra,"word(\{param})")
    let args = vars+fast_regs(lc)
    let vc = if reg==9 {check(["(nc : Num)"])} else {check(["(nr : Num)","\{nl}+\{nd}"])}
    let prev = lc[reg]
    lc[reg] = "word(\{param})"
    let after = join_state(lc,valid,frame)
    let gate = fragment(name,args,fail(valid),before,ops[start:start+5].to_owned(),after,
      "labs",[vc,vc,return_value()],afters=[join(extra,yes("!(\{valid})"))])
    std_record_bound(name,gate)
    lc[reg] = prev
  }
}
