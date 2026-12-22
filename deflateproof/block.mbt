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
let block_req = "(zfact : Bool) && \{dest_bounds} && \{hist_ok} && \{pos} <= \{cap} && val(\{src})+\{chunk} <= 4294967296 && \{chunk} <= 32768 && \{flag} <= 1"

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
fn block_spec() -> FunctionSpec {
  let next = (a : String,b : String)=>"if \{block_ok} { \{a} } else { \{b} }"
  function_spec("encode_block",fvars+["hp","hlen","src","xs","idx","flag","zfact"],
    block_params,1,block_mem(prefix_bytes,idx,pos),next("word(\{chunk}+5)",full),
    block_mem(next(written,prefix_bytes),next("\{idx}+\{chunk}",idx),next("\{pos}+(\{chunk}+5)",pos)),
    requires=block_req,ensures="zfact")
}

///|
fn prove_block(f : FunctionSpec) -> @kernel.Thm raise {
  let join = state_lambda+
    "vs == NIL && lc == \{values(block_params+["word(\{chunk}+5)"])} && (\{block_req} && \{block_ok}) && "+
    block_mem(written,idx,pos)+"(h)"
  sym_prove(f.code()+"_body",f.body(),[],block_vcs(),afters=[join],rules=store_rules,kind="lemma")
}

///|
fn block_vcs() -> Array[@tactics.Tactic] raise {
  let add = @equal.gsym(@words.thm("WORD_ADD"))
  let eq = @equal.gsym(@words.thm("VAL_EQ"))
  let history = seq([@tactics.first_x_assum(t=>if @basics.is_neg(@kernel.concl(t)) { @tactics.mp_tac(t) } else { @tactics.no_tac }),@class.asm_cases_tac(tm("\{hn} == 0")),
    @tactics.try_tac(solve(seq([arw([]),@tactics.try_tac(@class.cond_cases_tac),rw([]),@int.asm_arith_tac]))),
    @tactics.try_tac(seq([get_fact("enc_sub",[hn,"1"]),get_fact("enc_dest",[hp,"\{hn}-1"]),
    have("!(val(\{hp})+(\{hn}-1) < val(\{hp}))",@int.asm_arith_tac),
    arw([thm("val_ult")])]))])
  let begin = seq([both([thm("val_ugt"),add]),val_words_tac()])
  let short = seq([return_value(),begin,have("!(\{block_ok})",@int.asm_arith_tac),arw([]),@int.arith_tac])
  let enough = seq([begin,have(block_ok,@int.asm_arith_tac)])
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
  [history,short]+Array::make(5,write)+[copy,seq([enough,join]),empty,
    seq([take_star(),arw([add]+star_rules())])]
}
