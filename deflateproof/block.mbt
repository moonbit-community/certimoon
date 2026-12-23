///|
let idx = "(idx : Num)"

///|
let chunk = "LENGTH(\{xs})"

///|
let flag = "(flag : Num)"

///|
let hp = "(hp : Word[32])"

///|
let hn = "(hlen : Num)"

///|
let hist_ok = "\{hn} < 2147483648 && val(\{hp})+\{hn} <= 4294967296"

///|
let block_req = "(zfact : Bool) && \{dest_bounds} && \{hn} <= 32768 && \{pos} <= \{cap} && val(\{src})+\{chunk} <= 4294967296 && \{chunk} <= 32768 && \{flag} <= 1"

///|
let block_params : Array[String] = [hp,"word(\{hn})",src,"word(\{chunk})","word_add(\{dst},word(\{pos}))","word(\{cap}-\{pos})",zero,"word(\{flag})","work"]

///|
let block_ok = "\{pos}+(\{chunk}+5) <= \{cap}"

///|
let written = "APPEND(\{prefix_bytes},store_block(\{flag},\{xs}))"

///|
fn block_mem(p : String,i : String,k : String) -> String {
  stars([output(p),"pts(val(\{src}),\{xs})",cell("work",0,"word(\{i})"),cell("work",4,"word(\{k})")],frame)
}

///|
fn block_spec(streaming~ : Bool = false) -> FunctionSpec {
  let count = if streaming { "(nw : Num)" } else { pos }
  let next = (a : String,b : String)=>"if \{block_ok} { \{a} } else { \{b} }"
  function_spec("encode_block",fvars+["hp","hlen","src","xs","idx","flag","zfact"]+(if streaming {["nw"]} else {[]}),
    block_params,28,block_mem(prefix_bytes,idx,count),next("word(\{chunk}+5)",full),
    block_mem(next(written,prefix_bytes),next("\{idx}+\{chunk}",idx),next("\{count}+(\{chunk}+5)",count)),
    requires=block_req,ensures="zfact")
}

///|
fn prove_block(f : FunctionSpec) -> BoundBody raise {
  let template = tm(f.body())
  let a = @basics.strip_comb(@basics.strip_forall(template).1).1.to_array()
  let ops = @basics.dest_list(@wasm.code_of_wat(role(f.name).wat)).to_array()
  let parts = @basics.strip_comb(ops[1]).1.to_array()
  let lc = block_params+Array::make(f.locals,zero)
  let regs = tm(values(lc))
  let count = if f.scope=="se_base" {"(nw : Num)"} else {pos}
  let state = tm("(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{block_req}) && \{block_mem(prefix_bytes,idx,count)}(h)")
  let stack = tm("(NIL : List[Value])")
  let guard_args = [stack,regs,state,tm(as_word(zero))]+parts
  let before = tm("st(NIL,\{values(lc)},(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{block_req}) && \{block_mem(prefix_bytes,idx,count)}(h))")
  let conditional = @bool.ispecl(@list.List(a[:5].to_owned()+guard_args+[before,a[8]]),thm("sl_if_st_g"))
  let simpl = @simp.rewrite_rule(ths([@lists.thm("APPEND")]))
  let nop = @basics.list_mk_icomb("Block",@list.List([parts[0],parts[2]]))
  let empty = segment("enc_store_arm",template,before,[nop],before)
  let rule = simpl(conditional)
  let branch = @bool.mp(rule,@equal.conv_rule(beta(),empty))
  let pre = @logic.triple_l_terms(@kernel.concl(branch)).0
  let first = segment("enc_block_mode",template,a[5],[ops[0]],pre)
  lc[16] = "word(\{chunk}+5)"
  let ready = join_state(lc,block_req+" && "+block_ok,block_mem(prefix_bytes,idx,count))
  let join = join_state(lc,block_req+" && "+block_ok,block_mem(written,idx,count))
  let rest = segment("enc_store_write",template,before,ops[2:].to_owned(),a[7],vcs=block_vcs(),afters=[ready,join])
  let safe = link_body(f,compose(@equal.conv_rule(beta(),first),compose(branch,@equal.conv_rule(beta(),rest))))
  let bound = (_table : @kernel.Thm,ok : @kernel.Thm) => {
    let rule = @bool.ispecl(@list.List(a[1:4].to_owned()+guard_args+[tm("0"),tm("0")]),thm("sl_term_if"))
    let small = @equal.conv_rule(@calc_num.num_reduce_conv,simpl(rule))
    let test_ = @bool.mp(small,@logic.term_of_bound(ok,empty))
    prepend_bounds(ok,[(first,@logic.term_of_bound(ok,first)),(branch,test_)],@logic.term_of_bound(ok,rest))
  }
  {safe,bound}
}

///|
fn block_vcs() -> Array[@tactics.Tactic] raise {
  let add = @equal.gsym(@words.thm("WORD_ADD"))
  let eq = @equal.gsym(@words.thm("VAL_EQ"))
  let begin = seq([both([thm("val_ugt"),add]),val_words_tac()])
  let short = seq([return_value(),begin,have("!(\{block_ok})",@int.asm_arith_tac),arw([]),@int.arith_tac])
  let enough = arw([])
  let write = seq([enough,get_fact("enc_dest",[dst,pos]),
    arw([@lists.thm("LENGTH_APPEND"),@lists.thm("LENGTH")]),@int.asm_arith_tac])
  let nz = seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([eq]))),val_words_tac()])
  let copy = seq([enough,nz,get_fact("enc_dest",[dst,pos]),
    get_fact("enc_dest",["word_add(\{dst},word(\{pos}))","5"]),
    arw([@lists.thm("LENGTH_APPEND"),@lists.thm("LENGTH")]),@int.asm_arith_tac])
  let join = seq([get_fact("enc_sub",["65535",chunk]),take_star(),
    arw(bytes_rules()+[thm("store_block"),thm("store_header"),thm("store_le16")]),val_words_tac(),calc(),rw(star_rules())])
  let empty = seq([enough,nz,
    @tactics.subgoal_then(tm("\{xs} == NIL"),t=>@tactics.subst_all_tac(t)),
    @tactics.first(@list.List([solve(seq([rw([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))]),@int.asm_arith_tac])),
      seq([take_star(),rw(bytes_rules()+[@bool.mp(at("enc_sub",["65535","0"]),arith("0 <= 65535"))]+[thm("store_block"),thm("store_header"),thm("store_le16")]),val_words_tac(),calc(),both([@lists.thm("LENGTH"),@arith.thm("ADD_CLAUSES")]+star_rules()),@tactics.disch_tac,@tactics.conj_tac,@tactics.first(@list.List([@tactics.first_assum(t=>@tactics.match_accept_tac(t)),@int.asm_arith_tac]))])]))])
  [short,seq([begin,arw([]),@int.asm_arith_tac])]+Array::make(5,write)+[copy,seq([enough,join]),empty,
    seq([take_star(),arw([add]+star_rules())])]
}
