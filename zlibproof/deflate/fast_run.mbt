// The loop owns the complete source and dictionary. Only the current
// window and payload are loaned to encode_block. In particular the
// history need not be adjacent to the current block on iteration zero.

///|
let fast_run_vars : Array[String] = ["src","input","dst","buf","head","hp","seed","work","tape0","heads0","zfact"]

///|
let fast_params : Array[String] = [src,"word(\{source_len})",dst,"word(\{cap})","word(\{origin})",hp,"word(\{seed_len})","word(1)",wp]

///|
let fast_run_req = "(zfact : Bool) && \{dest_bounds} && \{seed_ok} && \{source_ok} && val(\{wp})+196672 <= 4294967296 && \{origin} <= \{cap}"

///|
let fast_pair = "star(\{seed_mem},\{source_mem})"

///|
fn fast_run_mem(p : String,words : Array[String],tape : String,slots : String) -> String {
  stars([fast_pair,output(p)]+controls(words)+fast_private(tape,slots),frame)
}

///|
let before_tape = "(before_tape : \{word_list})"

///|
let before_heads = "(before_heads : \{word_list})"

///|
let fast_loop_words : Array[String] = ["word(\{start})","word(LENGTH(\{framed_wire}))","word(\{wire_carry})","word(\{wire_bits})","old4","old5"]

///|
let fast_loop_position = "LENGTH(\{framed_wire})"

///|
let fast_step_vars : Array[String] = ["lead","xs","wire","carry","rembits","before_tape","before_heads","old4","old5"]+scratch_regs

///|
let fast_run_out = "APPEND(\{head},\{fast_wire_out})"

///|
let fast_run_size = "LENGTH(\{fast_run_out})"

///|
let fast_run_ret = "(if (ok : Bool) { word(\{fast_run_size}) } else { \{full} })"

///|
let fast_run_limit = "deflate_bound(\{source_len},\{origin})"

///|
let fast_run_ok : String = "(zfact : Bool) && \{fast_run_size} <= \{cap} && \{fast_space(workspace_tape,fast_slots)} && "+
  "(if (ok : Bool) { \{idx} == \{source_len} && m2 == word(0) && m3 == word(0) && "+
  "fast_wire(\{fast_seed_bytes},\{source},\{fast_wire_out}) && LENGTH(\{fast_wire_out}) <= deflate_bound(\{source_len},0) } "+
  "else { !(\{fast_run_limit} <= \{cap}) })"

///|
let fast_run_words : Array[String] = ["word(\{idx})","word(\{fast_run_size})","m2","m3","m4","m5"]

///|
let fast_run_exists : String = "∃ ok : Bool, ∃ out : \{bs}, ∃ idx : Num, ∃ tape : \{word_list}, ∃ slots : \{word_list}, "+
  "∃ m2 : Word[32], ∃ m3 : Word[32], ∃ m4 : Word[32], ∃ m5 : Word[32], "

///|
/// Mode-specific witnesses and the common source rank for the same
/// extracted blocks loop. Standard owns both its link array and scratch.
priv struct BlockLoop {
  standard : Bool
  stream : BlockStream
  name : String
  vars : Array[String]
  regs : Array[String]
  mem : String
  req : String
  step : String
  init : String
  exit : String
  spec : FunctionSpec
}

///|
fn BlockLoop::state(m : BlockLoop,cond : String) -> String {
  state_lambda+m.vars.map(v=>"∃ \{typed(v)}, ").join("")+
    "vs == NIL && lc == \{values(m.regs)} && (\{m.req} && \{chunk} \{cond}) && \{m.mem}(h)"
}

///|
fn block_loop(standard : Bool) -> BlockLoop {
  let stream = block_stream(standard)
  let name = if standard {"std_"} else {"fast_"}
  let space = (t : String,h : String,l : String,s : String)=>if standard {std_space(t,h,l,s)} else {fast_space(t,h)}
  let own = (p : String,ws : Array[String],t : String,h : String,l : String,s : String)=>{
    if standard {stars([fast_pair,output(p)]+controls(ws)+std_private(t,h,l,s),frame)}
    else {fast_run_mem(p,ws,t,h)}
  }
  let params = fast_params.copy()
  if standard {params[7]="word(2)"}
  let initial = own(head,committed("0",origin),fast_tape0,fast_heads0,std_links0,std_scratch0)
  let mem = own(framed_wire,fast_loop_words,before_tape,before_heads,before_links,before_scratch)
  let after = own(fast_run_out,fast_run_words,workspace_tape,fast_slots,std_links,std_scratch)
  let args = if standard {fast_run_vars[:10].to_owned()+["links0","scratch0","zfact"]} else {fast_run_vars}
  let valid = if standard {fast_run_req.replace_all(old="196672",new="360512")} else {fast_run_req}
  let req = "\{valid} && \{stream.pre} && \{fast_loop_position} <= \{cap} && \{space(before_tape,before_heads,before_links,before_scratch)}"
  let f = function_spec(name+"blocks",args,params,5,initial,zero,frame,
    requires="\{valid} && \{space(fast_tape0,fast_heads0,std_links0,std_scratch0)}")
  let ok = if standard {
    "LENGTH(\{std_links}) == 32768 && LENGTH(\{std_scratch}) == 8192 && "+fast_run_ok.replace_all(old="fast_wire(",new="standard_wire(")
  } else {fast_run_ok}
  let witnesses = fast_run_exists+(if standard {"∃ links : \{word_list}, ∃ scratch : \{word_list}, "} else {""})
  let post = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    witnesses+"args == \{values([fast_run_ret])} && (\{ok}) && \{after}(h)"
  let exit = state_lambda+"vs == NIL && ("+witnesses+scratch_regs.map(v=>"∃ \{typed(v)}, ").join("")+
    "lc == \{values(params+["word(\{source_len})",fast_run_ret]+scratch_regs)} && (\{ok}) && \{after}(h))"
  let vars = if standard {fast_step_vars[:7].to_owned()+["before_links","before_scratch"]+fast_step_vars[7:].to_owned()} else {fast_step_vars}
  let regs = params+["word(\{start})","word(\{fast_loop_position})"]+scratch_regs
  let m : BlockLoop = {standard,stream,name,vars,regs,mem,req,step:"\{req} && \{chunk} == \{rank}",init:"",exit,spec:{..f,post}}
  {..m,init:m.state("< \{source_len}+1")}
}

///|
fn fast_blocks_spec() -> FunctionSpec {
  block_loop(false).spec
}

///|
fn prove_fast_blocks(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm],standard~ : Bool = false) -> BoundBody raise {
  let m = block_loop(standard)
  let f = pick(funcs,m.name+"blocks")
  let (step,steps) = fast_iteration(funcs,specs,m)
  let iter = rank_body(step,active=m)
  let (before,_,tail) = split_loop(@wasm.code_of_wat(role("blocks").wat))
  let body = tm(f.body())
  let a = @basics.strip_comb(@basics.strip_forall(body).1).1.to_array()
  let init = seq([exs([nil,source,nil,"0","0",fast_tape0,fast_heads0]+(if standard {[std_links0,std_scratch0]} else {[]})+[as_word(zero),as_word(zero)]),
    arw([thm(m.stream.tag+"stream_init"),@lists.thm("APPEND_NIL"),@lists.thm("LENGTH")]),@int.asm_arith_tac])
  let begin = segment("enc_"+f.name+"_enter",body,a[5],before,tm(m.init),vcs=[init])
  let fields = ["(ok : Bool)",fast_wire_out,idx,workspace_tape,fast_slots]+dirty[2:].to_owned().map(as_word)
  let end = segment("enc_"+f.name+"_exit",body,tm(m.exit),tail,a[7],
    vcs=[seq([exs(fields+(if standard {[std_links,std_scratch]} else {[]})),arw([])])])
  let proof = compose(@equal.conv_rule(beta(),begin),compose(iter.safe,@equal.conv_rule(beta(),end)))
  let safe = link_body(f,proof)
  let bound = (table : @kernel.Thm,ok : @kernel.Thm) => {
    let one = price(funcs,specs,@kernel.concl(step),steps,table,ok)
    let walk = loop_cost(iter,one,ok,active=m)
    prepend_bounds(ok,[(begin,@logic.term_of_bound(ok,begin)),(iter.safe,walk)],@logic.term_of_bound(ok,end))
  }
  {safe,bound}
}
