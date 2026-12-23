// A failed trailer preflight leaves the committed raw stream in place.
// The two checksum calls use the original source and the same private
// frame as blocks. Their return values are used by the trailer contracts.

///|
fn member_rules() -> Array[@kernel.Thm] {
  [thm("enc_work"),thm("enc_star_emp"),thm("star_emp_l"),thm("pts_nil"),
    @lists.thm("APPEND_NIL"),@lists.thm("LENGTH"),@lists.thm("LENGTH_APPEND"),
    thm("enc_gsize"),thm("enc_hsize"),thm("store_bound_extra"),thm("store_be32_length"),
    thm("store_gtail_length"),@arith.thm("ADD_CLAUSES")]+star_rules()
}

///|
fn active_raw_return(f : Format) -> @tactics.Tactic raise {
  let out = f.fast_payload()
  let words = dirty[2:].to_owned().map(as_word)
  let cases = [@class.asm_cases_tac(tm("(ok : Bool)")),@class.asm_cases_tac(tm("\{has} == word(0)"))]
  let facts = member_rules()+[thm("enc_head"),@lists.thm("APPEND"),arith("!(0 == 10)"),arith("∀ n : Num, !(0 > n)")]
  seq([exs(["(ok : Bool)",out,idx,workspace_tape,fast_slots]+words+f.scratch_witness(false))]+cases+
    [@tactics.first_assum(t=>if @basics.aconv(@kernel.concl(t),tm("(ok : Bool)")) || @basics.aconv(@kernel.concl(t),tm("!(ok : Bool)")) {
      both([t]) } else {@tactics.no_tac}),@logic.split_conjs(),
      take_star(),arw(facts),both(facts),@tactics.disch_tac,@tactics.conj_tac,@tactics.try_tac(exs([fast_wire_out])),arw(facts),exs([fast_wire_out]),arw(facts),@tactics.undisch_then(tm("\{f.active_wire()}(\{f.fast_seed()},\{source},\{fast_wire_out})"),t=>seq([@tactics.mp_tac(t),arw([])]))])
}


///|
fn Format::trailer_vars(f : Format) -> Array[String] {
  ["out","tape","slots","tcount","btag"]+(if f.standard {["links","scratch"]} else {[]})
}

///|
fn Format::trailer_ready(f : Format) -> String {
  "\{f.active_guard()} && LENGTH(\{f.fast_payload()}) <= \{cap} && \{f.active_space()} && "+
    "\{f.active_wire()}(\{f.fast_seed()},\{source},\{fast_wire_out}) && LENGTH(\{fast_wire_out}) <= deflate_bound(\{source_len},0)"
}

///|
fn Format::trailer_ws(f : Format) -> Array[String] {
  ["word(\{source_len})","word(LENGTH(\{f.fast_payload()}))",zero,zero,"tcount","btag"]
}

///|
fn Format::trailer_start(f : Format,a : ActiveCuts,hide : Bool) -> String {
  let lc = a.locals.copy()
  lc[if f.gzip {9} else {12}] = "word(LENGTH(\{f.fast_payload()}))"
  let mem = stars([output(f.fast_payload())]+controls(f.trailer_ws())+
    f.active_private(false)+unchanged,frame)
  let exact = join_state(lc,f.trailer_ready(),mem)
  if hide {
    exact.replace_all(old=state_lambda,new=state_lambda+f.trailer_vars().map(v=>"∃ \{typed(v)}, ").join(""))
  } else {exact}
}

///|
fn Format::after_sections(f : Format,a : ActiveCuts) -> @kernel.Thm raise {
  let start = @logic.triple_l_terms(@kernel.concl(a.prefix_[a.prefix_.length()-1].safe)).2
  let dest = @basics.strip_comb(@basics.strip_forall(a.body).1).1.to_array()[7]
  let goal = if f.raw {dest} else {tm(f.trailer_start(a,true))}
  let code = if f.raw {[]} else {a.tail[:4].to_owned()}
  let conditions = if f.raw {[active_raw_return(f)]} else {f.active_block_vcs()}
  segment("enc_"+f.active_name()+"_test",a.body,start,code,goal,vcs=conditions,rws=call_rules())
}

///|
fn Format::active_block_vcs(f : Format) -> Array[@tactics.Tactic] raise {
  let p = f.fast_payload()
  let cap_ok = "(ok : Bool)"
  let sign = seq([get_fact("enc_sign",[cap_ok,"LENGTH(\{p})"]),@tactics.pop_assum(t=>both([t]))])
  let branch = (c : String)=>@tactics.undisch_then(tm(c),t=>seq([both([t]),@tactics.assume_tac(t),@logic.split_conjs()]))
  let frame = if f.gzip {@tactics.all_tac} else {@class.asm_cases_tac(tm("\{has} == word(0)"))}
  let fail = seq([sign,branch("!(ok : Bool)"),return_value(),exs([values([full])]),arw([]),
    exs(["false",p,idx,workspace_tape,fast_slots]+dirty[2:].to_owned().map(as_word)+f.scratch_witness(false)),
    frame,take_star(),arw(member_rules()),both(member_rules()+[thm("enc_zsize")]),arw([]),@tactics.disch_tac,arw([]),@int.asm_arith_tac])
  let pass = seq([sign,branch(cap_ok),exs([fast_wire_out,workspace_tape,fast_slots,as_word("m4"),as_word("m5")]+f.scratch_witness(false)),
    frame,take_star(),arw(member_rules()),rw(member_rules())])
  [fail,pass]
}

///|
fn Format::trailer_steps(
  f : Format,a : ActiveCuts,funcs : Array[FunctionSpec],specs : Array[@kernel.Thm],
) -> (@kernel.Term,Array[Cut]) raise {
  let lc = a.locals.copy()
  let p = f.fast_payload()
  let n = "LENGTH(\{p})"
  lc[if f.gzip {9} else {12}] = "word(\{n})"
  let args = f.trailer_vars().map(x=>tm("(\{typed(x)})"))
  let (vs,base) = @basics.strip_forall(a.body)
  let b = @basics.strip_comb(base).1.to_array()
  b[5] = tm(f.trailer_start(a,false))
  let body = @bool.list_mk_forall(@list.List(vs.to_array()+args),@basics.list_mk_icomb("sl_triple_g",@list.List(b)))
  let private_ = f.active_private(false)
  let words = controls(f.trailer_ws())
  let rest = [output(p)]+words+headers+private_+(if f.gzip {[]} else {[table_mem]})
  let write = region(stars([words[0]]+words[2:].to_owned()+private_+unchanged,frame))
  let sum = if f.gzip {[src,source,tptr,table_data]} else {[as_word("word(1)"),src,as_word(zero),src,source,source_len]}
  let value = if f.gzip {[as_word("crc32(\{source})"),as_word("word(\{source_len})")]} else {["adler32(\{source})"]}
  let check = f.trailer_ready()
  let calls = [(pick(funcs,if f.gzip {"crc"} else {"update"}).ordinal,[inst]+sum+[check,region(stars(rest,frame))]),
    (pick(funcs,if f.gzip {"gtail"} else {"ztail"}).ordinal,[inst,dst,buf,p,wp]+value+[check,write])]
  let stack = [dst,as_word("word(\{n})"),as_word("word(\{cap})")]
  let start = seq([asimp([]),@tactics.conv_tac(@words.word_reduce_conv),rw([]),@int.asm_arith_tac])
  let vc = if f.gzip {[]} else {[rw([thm("enc_seed"),thm("adler32_seed_one"),thm("store_adler_bound")])]}
  let steps = cuts(funcs,specs,body,f.active_name()+"_tail",a.tail[4:].to_owned(),calls,_=>lc,i=>if i==0 {stack} else {[]},
    [[start],vc,[f.finish_member()]],{})
  (body,steps)
}

///|
fn Format::finish_member(f : Format) -> @tactics.Tactic raise {
  let n = if f.gzip {8} else {4}
  let wrote = "APPEND(\{f.fast_payload()},\{f.tail})"
  let ok = "LENGTH(\{f.fast_payload()})+\{n} <= \{cap}"
  let extra = [as_word(zero),as_word(zero),as_word("tcount"),as_word("btag")]
  let final_ = (accepted : String,p : String)=>exs([accepted,p,source_len,workspace_tape,fast_slots]+extra+f.scratch_witness(false))
  let facts = member_rules()+[thm("store_gtail"),thm("serialise_i32_length"),@lists.thm("APPEND_ASSOC"),@arith.thm("ADD_ASSOC"),arith("∀ n : Num, (n+4)+4 == n+8")]
  let good = seq([final_("true",wrote),take_star(),arw([thm("enc_work"),thm("enc_star_emp")]+star_rules()),
    rw(facts),calc(),rw(facts),@tactics.try_tac(@tactics.disch_tac),
    @tactics.repeat_tac(@tactics.conj_tac),@tactics.first(@list.List([
      solve(seq([exs([fast_wire_out]),arw(facts+[@equal.gsym(@lists.thm("APPEND_ASSOC"))])])),
      seq([both(facts+[thm("enc_zsize")]),@tactics.try_tac(@class.cond_cases_tac),arw([]),@int.asm_arith_tac]),
    ]))])
  let bad = seq([final_("false",f.fast_payload()),take_star(),arw([thm("enc_work"),thm("enc_star_emp")]+star_rules()),
    @tactics.try_tac(@tactics.disch_tac),both(facts+[thm("enc_zsize")]),
    @tactics.try_tac(seq([@class.cond_cases_tac,@tactics.pop_assum(t=>seq([both([t]),@tactics.assume_tac(t)]))])),arw([]),@int.asm_arith_tac])
  @tactics.thenl(@class.asm_cases_tac(tm(ok)),@list.List([good,bad]))
}

///|
fn Format::active_dispatch(f : Format,funcs : Array[FunctionSpec],specs : Array[@kernel.Thm]) -> BoundBody raise {
  let a = f.active_calls(funcs,specs)
  let test_ = f.after_sections(a)
  let front = a.prefix_+[Cut::{safe:test_,call:None}]
  let guard_ = @bool.spec_all(chain(a.body,front))
  let name = "enc_"+a.entry.name+"_body"
  let finish = (proof : @kernel.Thm)=>lemma(name,a.entry.body(),
    seq([gen(),@simp.pure_rewrite_tac(ths([thm(a.entry.code())])),@logic.beta_goal(),
      @tactics.accept_tac(@equal.conv_rule(beta(),proof))]))
  if f.raw {
    return {safe:finish(guard_),bound:(table,ok)=>price(funcs,specs,a.body,front,table,ok)}
  }
  let (body,steps) = f.trailer_steps(a,funcs,specs)
  let last = chain(body,steps)
  let triple = @basics.strip_comb(@basics.strip_forall(@kernel.concl(last)).1).1.to_array()
  triple[5] = tm(f.trailer_start(a,true))
  let packed = @tactics.prove(@basics.list_mk_icomb("sl_triple_g",@list.List(triple)),
    seq(Array::make(f.trailer_vars().length(),@logic.intro_tac())+[@tactics.match_accept_tac(last)]))
  let safe = finish(compose(guard_,packed))
  let bound = (table : @kernel.Thm,ok : @kernel.Thm)=>{
    let suffix = hide_iteration(price(funcs,specs,body,steps,table,ok),f.trailer_vars().map(typed))
    price(funcs,specs,a.body,front,table,ok,rest=suffix)
  }
  {safe,bound}
}
