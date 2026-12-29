// Prefix of try_dynamic up to the first validator. The tape can have
// arbitrary contents. A rejection returns zero, and a surviving proposal
// exports only the checked sizes, permutation and unchanged fixed price.

///|
let offer_tape = "arr(val(\{block_tape_ptr}),\{workspace_tape})"

///|
let offer_room = "val(\{wp})+360512 <= 4294967296 && LENGTH(\{workspace_tape}) == 32768 && \{leaf_n} <= 32768"

///|
let offer_scratch = "LENGTH(\{std_scratch0}) == 8192 && HD(scratch0) == (saved : Word[32])"

///|
let offer_size : Array[(Int,Int,String,String)] = [
  (4,7,"nl","257 <= (nl : Num) && nl <= 286"),
  (5,8,"nd","1 <= (nd : Num) && nd <= 30"),
  (6,11,"nr","1 <= (nr : Num) && nr <= nl+nd"),
  (8,9,"nc","4 <= (nc : Num) && nc <= 19"),
]

///|
fn offer_ptr(n : Int) -> String {
  "word_add(\{std_tree_ptr},word(\{n}))"
}

///|
fn offer_regs(k : Int) -> Array[String] {
  let regs = [wp,"word(\{leaf_n})",as_word("v2"),as_word("v3"),as_word("v4"),as_word("v5")]+Array::make(12,zero)
  for (cut,slot,off) in [(1,6,0),(1,10,8192),(2,12,1536),(3,13,2688),(4,14,2816)] {
    if k >= cut {regs[slot] = if off==0 {std_tree_ptr} else {offer_ptr(off)}}
  }
  for (cut,slot,name,_) in offer_size {
    if k >= cut {regs[slot]="word((\{name} : Num))"}
  }
  regs
}

///|
fn offer_names(k : Int) -> Array[String] {
  ["scratch0 : \{word_list}"]+offer_size.filter(b=>k>=b.0).map(b=>b.2+" : Num")
}

///|
fn offer_facts(k : Int) -> String {
  ([offer_room,offer_scratch]+offer_size.filter(b=>k>=b.0).map(b=>b.3)+
    (if k==8 {["enc_cl_ordered(scratch0)"]} else {[]})).join(" && ")
}

///|
fn offer_mem(ws : String) -> String {
  stars(["arr(val(\{std_tree_ptr}),\{ws})",offer_tape],frame)
}

///|
fn offer_state(k : Int,hidden : Bool) -> String {
  let p = join_state(offer_regs(k),offer_facts(k),offer_mem(std_scratch0))
  if !hidden {return p}
  p.replace_all(old=state_lambda,new=state_lambda+offer_names(k).map(v=>"∃ \{v}, ").join(""))
}

///|
let offer_rejected : String = state_lambda+"vs == \{values([zero])} && (∃ scratch : \{word_list}, LENGTH(scratch) == 8192 && "+
  "HD(scratch) == (saved : Word[32]) && \{offer_mem(std_scratch)}(h))"

///|
fn offer_template(k : Int, scope : String) -> @kernel.Term raise {
  let vars = ["work","size","v2","v3","v4","v5","tape","saved"].map(typed)+offer_names(k)+["fp : \{rty}","labs : List[\{sassn}]"]
  tm(module_vars+vars.map(v=>"∀ \{v}, ").join("")+
    "sl_triple_g(\{scope}_spec(inst),fs,tabs,inst,\{offer_rejected},\{offer_state(k,false)},NIL,\{offer_state(k+1,true)},labs)")
}

///|
fn offer_call(s : ScratchLayout,k : Int) -> (String,Array[String]) {
  let base = std_tree_ptr
  let parts = s.arrays
  let keep = (borrowed : Array[Int])=>build_framed(offer_facts(k),
    (if k==0 {[]} else {[offer_tape]})+s.parts("val(\{base})",borrowed))
  match k {
    0 => ("count_symbols",[inst,block_tape_ptr,leaf_n,base,workspace_tape]+parts+[keep([0,1,2])])
    1 | 2 | 6 => ("build_huffman_lengths",[inst,offer_ptr(4*s.offsets[1]),offer_ptr(4*s.offsets[3]),
      s.size(1).to_string(),as_word(if k==6 {"word(7)"} else {"word(15)"}),offer_ptr(8192),parts[1],parts[3],parts[5],keep([1,3,5])])
    3 | 4 => ("trim_lengths",[inst,offer_ptr(4*s.offsets[1]),parts[1],if k==3 {"257"} else {"1"},keep([1])])
    5 => ("rle_encode_lengths",[inst,base,"(nl : Num)","(nd : Num)",std_scratch0,keep([0])])
    _ => ("cl_order_size",[inst,base,std_scratch0,keep([0])])
  }
}

///|
fn offer_bounds(s : ScratchLayout,k : Int) -> @tactics.Tactic raise {
  let steps = [get_fact("enc_dest",[wp,"327744"])]
  if k==0 {steps.push(get_fact("enc_dest",[wp,"64"]))}
  if s.arrays.length()>1 {
    steps.push(get_fact("enc_scratch_"+s.key,["val(\{std_tree_ptr})",std_scratch0],tac=arw([])))
    for j in (if k==0 {[]} else if k==3 || k==4 {[1]} else {[1,3,5]}) {
      steps.push(get_fact("enc_dest",[std_tree_ptr,(4*s.offsets[j]).to_string()]))
    }
  }
  seq(steps)
}

///|
fn offer_result(s : ScratchLayout,k : Int) -> String {
  match k {
    1 | 2 | 6 => s.join({1:build_w,3:build_l,5:fast_heads0})
    3 | 4 => std_scratch0
    _ => std_scratch
  }
}

///|
fn offer_proof(s : ScratchLayout,k : Int) -> (@tactics.Tactic,@tactics.Tactic,@tactics.Tactic) raise {
  let norms = [thm("enc_scratch_add_64"),thm("enc_scratch_add_8192")]+star_rules()
  let bounds = offer_bounds(s,k)
  let fit = seq([bounds,take_star(),rw([thm("enc_build_join")]),arw(norms),strip(),arw([]),@int.asm_arith_tac])
  let ws = offer_result(s,k)
  let facts = if k==1 || k==2 || k==6 {
    seq([bounds,get_fact("enc_take_hd",[s.size(0).to_string(),std_scratch0,
      s.join({1:build_w,3:build_l,5:fast_heads0},start=1)])])
  } else {bounds}
  let assemble = seq([facts,take_star(),arw(norms+[thm("arr_split"),@lists.thm("LENGTH_APPEND"),@equal.gsym(@arith.thm("ADD_ASSOC"))]),
    calc(),arw(star_rules()),strip(),arw([]),@int.asm_arith_tac])
  let reject = seq([return_value(),exs([ws]),assemble])
  let fields = offer_size.filter(b=>k+1>=b.0).map(b=>if k+1==b.0 {if k==5 {"(n : Num)"} else {leaf_i}} else {"(\{b.2} : Num)"})
  let accept = seq([exs([ws]+fields),assemble])
  (fit,reject,accept)
}

///|
fn offer_part(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm],ops : Array[@kernel.Term],s : ScratchLayout,k : Int) -> ArmPart raise {
  let (name,args) = offer_call(s,k)
  let callee = pick(funcs,name)
  let bounds = [0,15,28,41,50,60,69,79,86]
  let code = ops[bounds[k]:bounds[k+1]].to_owned()
  let body = offer_template(k,funcs[0].scope)
  let lc = offer_regs(k)
  for j in [6,10,12,13,14] {lc[j] = offer_regs(k+1)[j]}
  let (fit,reject,accept) = offer_proof(s,k)
  let afters : Map[Int,Array[String]] = Map([])
  let checks = if k==4 || k==5 || k==7 {
    let n = if k==5 {"(n : Num)"} else {leaf_i}
    let ws = offer_result(s,k)
    let fresh = if k==4 {"nd"} else if k==5 {"nr"} else {"nc"}
    let test_ = if k==5 {"wasm_bool((nr : Num) == 0)"} else {zero}
    let joined = offer_state(k+1,false).replace_all(old="vs == NIL",new="vs == "+values([test_]))
      .replace_all(old="1 <= (nr : Num)",new=if k==5 {"0 <= (nr : Num)"} else {"1 <= (nr : Num)"})
      .replace_all(old="(\{fresh} : Num)",new=n)
      .replace_all(old="\{fresh} <=",new=if k==5 {"n <="} else {"i <="})
      .replace_all(old="scratch0",new=if k==4 {"scratch0"} else {"scratch"})
    afters[1]=[joined]
    let w = @words.thm
    let extra = if k==4 {["(nl : Num)"]} else if k==5 {["(nl : Num)+(nd : Num)"]} else {[]}
    let check = seq([offer_bounds(s,k),both([@equal.gsym(w("WORD_ADD"))])]+
      ([n]+extra).map(u=>get_fact("enc_std_small",[u]))+[
      both([thm("enc_range_or"),thm("enc_or_zero"),thm("wasm_bool_zero"),w("WORD_ILT"),w("WORD_ILE"),w("WORD_IGT")]),
      @tactics.rule_assum_tac(t=>@equal.conv_rule(@words.word_reduce_conv,t)),@tactics.conv_tac(@words.word_reduce_conv),
      both([]),take_star(),arw(star_rules()+[@wasm.thm("wasm_bool")]),strip(),
      @tactics.repeat_tac(@class.cond_cases_tac),arw([]),@int.asm_arith_tac])
    let clear = @tactics.try_tac(@tactics.first_x_assum(t=>{
      if @basics.aconv(@kernel.concl(t),tm("HD(\{std_scratch}) == HD(\{std_scratch0})")) {@tactics.all_tac} else {@tactics.no_tac}
    }))
    let out = seq([return_value(),exs([ws]),clear,arw([])])
    let fields = offer_size.filter(b=>k+1>=b.0).map(b=>if k+1==b.0 {n} else {"(\{b.2} : Num)"})
    let good = seq([exs([ws]+fields),clear,both([thm("wasm_bool_zero")]),arw([]),@int.asm_arith_tac])
    Array::make(if k==4 {3} else {2},check)+(if k==5 {[out,good]} else {[good]})
  } else if k==3 {[accept]} else {[reject,accept]}
  let steps = cuts(funcs,specs,body,"offer_"+s.key,code,[(callee.ordinal,args)],_=>lc,_=>[],[[fit],checks],afters,
    rules=build_call_rules()+[thm("enc_scratch_add_64"),thm("enc_scratch_add_8192")])
  {body,steps,hidden:[]}
}

///|
fn prove_proposal(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm],module_th : @kernel.Thm) -> Unit raise {
  scratch_splits()
  let ops = std_ops("try_dynamic")
  let parts = proposal_layouts().mapi((k,s)=>{
    if s.arrays.length()>1 {s.rule()}
    let part = offer_part(funcs,specs,ops,s,k).priced(funcs,specs)
    if k==0 {part} else {part.hide(offer_names(k))}
  })
  let mut prefix = parts[0]
  for k=1;k<parts.length();k=k+1 {
    prefix = prefix.then_(parts[k]) catch {e=>raise Failure("proposal step \{k}: "+e.to_string())}
  }
  let code = @logic.triple_l_terms(@kernel.concl(prefix.safe)).1
  let slice = @lists.mk_list(@list.List(ops[:86].to_owned()),@kernel.type_of(ops[0]))
  assert_true(@basics.aconv(code,slice))
  let ok = @bool.spec_all(module_th)
  let table = @kernel.assume_rule(@basics.dest_imp(@kernel.concl(ok)).0)
  let term = (prefix.bound)(table,@bool.mp(ok,table))
  @logic.record("enc_try_proposal",@bool.gen_all(prefix.safe),kind="theorem")
  @logic.record("enc_try_proposal_bound",@bool.gen_all(@bool.disch(@kernel.concl(table),term)),kind="theorem")
}
