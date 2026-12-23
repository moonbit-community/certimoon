///|
let inst = "(inst : Inst)"

///|
let source_mem = "pts(val(\{src}),\{source})"

///|
let source_ok = "\{source_len} < 2147483648 && val(\{src})+\{source_len} <= 4294967296"

///|
let loop_req = "(zfact : Bool) && \{dest_bounds} && \{hist_ok} && \{source_ok} && \{origin} <= \{cap}"

///|
let params : Array[String] = [src,"word(\{source_len})",dst,"word(\{cap})","word(\{origin})",hp,"word(\{hn})",zero,"work"]

///|
fn run_mem(i : String,p : String) -> String {
  stars([output(p),source_mem,cell("work",0,"word(\{i})"),cursor(p)],frame)
}

///|
let run_out = "SND(\{target})"

///|
let run_ret = "if \{fits} { word(LENGTH(\{all_blocks})) } else { \{full} }"

///|
let run_ok = "zfact && LENGTH(\{run_out}) <= \{cap} && (\{fits} → \{target} == (\{source_len},\{all_blocks}))"

///|
fn blocks_spec() -> FunctionSpec {
  function_spec("blocks",["src","input","dst","buf","head","hp","hlen","work","zfact"],
    params,5,run_mem("0",head),run_ret,run_mem("FST(\{target})",run_out),
    requires=loop_req,ensures=run_ok)
}

///|
fn pointer_spec() -> FunctionSpec {
  function_spec("pointer",["p","zfact"],["p"],0,frame,"p",frame,requires="zfact",ensures="zfact")
}

///|
fn size_spec() -> FunctionSpec {
  function_spec("size",["xs","zfact"],["word(\{chunk})"],0,frame,"word(\{plen})",frame,
    requires="(zfact : Bool) && \{chunk} < 2147483648",ensures="zfact")
}

///|
let rank = "(r : Num)"

///|
let scratch_regs : Array[String] = ["a0","a1","a2"]

///|
let iter_vars : Array[String] = ["lead : \{bs}","xs : \{bs}","prefix : \{bs}"]+scratch_regs.map(typed)

///|
let iter_fields : Array[String] = [lead,xs,prefix_bytes]+scratch_regs.map(as_word)

///|
let regs : Array[String] = params+["word(\{start})","word(\{pos})"]+scratch_regs

///|
let iter_req = "(\{loop_req}) && \{path} && \{chunk} == \{rank}"

///|
let current_mem : String = run_mem(start,prefix_bytes)

///|
let exact_loop : String = state_lambda+"vs == NIL && lc == \{values(regs)} && (\{iter_req}) && \{current_mem}(h)"

///|
fn loop_state(condition : String) -> String {
  let fact = iter_req.replace_all(old="== \{rank}",new=condition)
  state_lambda+iter_vars.map(v=>"∃ \{v}, ").join("")+
    "vs == NIL && lc == \{values(regs)} && (\{fact}) && \{current_mem}(h)"
}

///|
let init_state : String = loop_state("< \{source_len}+1")

///|
let final_regs : Array[String] = params+["word(\{source_len})","word(LENGTH(\{all_blocks}))"]+scratch_regs

///|
let end_state : String = state_lambda+"vs == NIL && (∃ a0 : Word[32], ∃ a1 : Word[32], ∃ a2 : Word[32], "+
  "lc == \{values(final_regs)} && (\{run_ok}) && (\{fits}) && \{run_mem("FST(\{target})",run_out)}(h))"

///|
let here = "word_add(\{src},word(\{start}))"

///|
let saved = "star(pts(val(\{src}),\{lead}),pts(val(\{here})+\{plen},\{rest}))"

///|
let next_regs : Array[String] = params+["word(\{start})","word(\{pos})","word(\{plen})","word(\{unit_len})","word(\{chunk})"]

///|
let after_block : String = state_lambda+"vs == NIL && lc == \{values(next_regs)} && (\{iter_req}) && (\{ready}) && \{run_mem("\{start}+\{plen}",pnext)}(h)"

///|
fn iter_calls(funcs : Array[FunctionSpec]) -> Array[(Int,Array[String])] raise {
  let fp = region(current_mem)
  let p = (x : String)=>(pick(funcs,"pointer").ordinal,[inst,x,iter_req,fp])
  [(pick(funcs,"size").ordinal,[inst,xs,iter_req,fp]),
    (pick(funcs,"history_ptr").ordinal,[inst,hp,hn,src,start,iter_req,fp]),
    (pick(funcs,"history_size").ordinal,[inst,hn,start,iter_req,fp]),p(src),p(dst),
    (pick(funcs,"encode_block").ordinal,[inst,dst,buf,prefix_bytes,as_word("work"),window_ptr,window_len,here,part,start,last,iter_req,
      region("star(\{saved},\{frame})")])]
}

///|
fn walk_registers(k : Int) -> Array[String] {
  let locs = regs.copy()
  locs[13] = "word(\{chunk})"
  if k>0 { locs[11] = "word(\{plen})" }
  locs
}

///|
fn held(k : Int) -> Array[String] {
  let args = [window_ptr,"word(\{window_len})",here,"word(\{plen})"]
  match k {
    2 => [window_ptr]
    3 => args[:2].to_owned()
    4 => args
    _ => []
  }
}

///|
fn loop_step(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm]) -> (@kernel.Thm,Array[Cut]) raise {
  let f = pick(funcs,"blocks")
  let (_,ops,_) = split_loop(@wasm.code_of_wat(role("blocks").wat))
  let q = body_post("(\{f.post})")
  let dec = loop_state("< \{rank}")
  let vars = (f.binders()+iter_vars+["r : Num"]).map(v=>"∀ \{v}, ").join("")
  let t = tm(module_vars+vars+
    "sl_triple_g(enc_spec(inst),fs,tabs,inst,\{q},\{exact_loop},(ops : List[B_e]),\{end_state},[\{dec},\{q}])")
  let body = @kernel.vsubst(@list.List([(ops,tm("(ops : List[B_e])"))]),t)
  let steps = cuts(funcs,specs,body,"walk",@basics.dest_list(ops).to_array(),iter_calls(funcs),
    walk_registers,held,[[walk_open()],[history_entry()],[history_entry()],[],[],[enter_block()],walk_close()],{6:[after_block]})
  (chain(body,steps),steps)
}

///|
fn walk_open() -> @tactics.Tactic raise {
  seq([get_fact("enc_progress",path_args,tac=arw([])),
    get_fact("enc_sub",[source_len,start]),@tactics.pop_assum(t=>rw([t])),
    have("\{source_len}-\{start} == \{rank}",@int.asm_arith_tac),
    @tactics.pop_assum(t=>rw([t])),@int.asm_arith_tac])
}

///|
fn unpack_path() -> @tactics.Tactic raise {
  seq([get_fact("enc_progress",path_args,tac=arw([])),
    get_fact("enc_span",[src,source,lead,xs],tac=arw([])),
    @tactics.undisch_then(tm("\{source} == APPEND(\{lead},\{xs})"),_=>@tactics.all_tac)])
}

///|
fn enter_block() -> @tactics.Tactic raise {
  let parts = @bool.conjuncts_rule(at("enc_partition",[xs])).to_array()
  seq([rw([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))]),unpack_path(),get_fact("enc_sub",[cap,pos]),have("\{window_len} <= 32768",seq([@class.cond_cases_tac,@int.asm_arith_tac])),
    @tactics.assume_tac(parts[1]),@tactics.assume_tac(parts[2]),
    take_star(),arw(star_rules()),rw([@equal.gsym(@words.thm("VAL_EQ")),parts[4],@wasm.thm("wasm_bool")]),
    val_words_tac(),arw([]),@class.cond_cases_tac,rw([]),val_words_tac(),rw(star_rules())])
}

///|
fn walk_close() -> Array[@tactics.Tactic] raise {
  let lens = [@lists.thm("LENGTH_APPEND"),thm("store_block_length")]
  let sum = @equal.gsym(@words.thm("WORD_ADD"))
  let both_pairs = [@pair.thm("FST"),@pair.thm("SND")]
  let sign = seq([get_fact("enc_sign",[ready,unit_len]),@tactics.pop_assum(t=>both([t])),unpack_path()])
  let error = seq([return_value(),sign,get_fact("enc_fail",path_args,tac=arw([])),
    take_star(),arw(both_pairs+star_rules()),calc(),rw(star_rules())])
  let ok = seq([sign,take_star(),arw(star_rules()+lens)])
  let advance = seq([@tactics.assume_tac(@bool.conjuncts_rule(at("enc_partition",[xs])).to_array()[1]),
    get_fact("enc_progress",path_args,tac=arw([])),
    @tactics.undisch_then(tm("\{source} == APPEND(\{lead},\{xs})"),_=>@tactics.all_tac),
    get_fact("enc_test",[source_len,"\{start}+\{plen}"]),@tactics.pop_assum(t=>both([sum,t]))])
  let again = seq([advance,have("!(\{is_end})",@int.asm_arith_tac),
    get_fact("enc_continue",path_args,tac=arw([])),
    exs(["(NIL : List[Value])","(NIL : List[Value])"]),rw([@lists.thm("APPEND")]),
    exs([lnext,rest,pnext]),have("LENGTH(\{rest}) < \{rank}",@int.asm_arith_tac),take_star(),arw(lens+star_rules()),@int.asm_arith_tac])
  let done = seq([advance,have(is_end,@int.asm_arith_tac),
    get_fact("enc_complete",path_args,tac=arw([])),
    @logic.use_eqs(t=>@logic.eq_of(t,"store_add") || @logic.eq_of(t,"APPEND")),
    take_star(),arw(both_pairs+lens+star_rules()),@int.asm_arith_tac])
  [error,ok,again,done]
}
