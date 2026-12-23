// The retry loop is independent of the chosen weights. Each call owns
// only its arrays and must return them at the original sizes.

///|
let build_w = "(weights0 : \{word_list})"

///|
let build_l = "(bins : \{word_list})"

///|
let build_f = "arr(val(\{leaf_freq}),\{build_w})"

///|
let build_q = "arr(val(\{merge_base}),\{fast_heads0})"

///|
let build_a = "arr(val(\{merge_lens}),\{build_l})"

///|
fn build_pad_spec() -> FunctionSpec {
  let before = stars([build_q,build_f],frame)
  let enough = "LENGTH(\{fast_heads0}) == 1152 && val(\{leaf_queue})+4608 <= 4294967296 && "+
    "2 <= LENGTH(\{build_w}) && val(\{leaf_freq})+4*LENGTH(weights0) <= 4294967296"
  let f = function_spec("std_add_cl_leaf",["queue","freq","heads0","weights0"],["queue","freq"],0,before,zero,frame,requires=enough)
  let next = stars([build_q,"arr(val(\{leaf_freq}),\{leaf_weights})"],frame)
  let post = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    "∃ weights : \{word_list}, args == \{values(["word(1)"])} && LENGTH(weights) == LENGTH(\{build_w}) && \{next}(h)"
  {..f,post}
}

///|
fn prove_build_pad(f : FunctionSpec) -> @kernel.Thm raise {
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let keep = region(stars([build_f],frame))
  let mem = region(stars([build_q,build_f],frame))
  let load = at("enc_node_load_0",[v,lc,leaf_queue,fast_heads0,keep,"0"])
  let _ = lemma("enc_build_first","∀ v : List[Value], ∀ l : List[Value], ∀ queue : Word[32], ∀ heads0 : \{word_list}, "+
    "∀ freq : Word[32], ∀ weights0 : \{word_list}, ∀ fp : \{rty}, "+
    "val(queue)+4608 <= 4294967296 && LENGTH(heads0) == 1152 → "+
    "sl_triple(st(APPEND(v,\{values(["queue"])}),l,\{mem}),[Load(T_i32,NONE,0,0)],"+
    "st(APPEND(v,\{values(["EL(0,heads0)"])}),l,\{mem}))",
    seq([strip(),@tactics.mp_tac(load),arw([@words.thm("WORD_ADD_0"),arith("0 < 576"),@arith.thm("MULT_CLAUSES")])]))
  let cond = pad_zero.replace_all(old="(leaf : Word[32])",new="EL(0,\{fast_heads0})")
  let fill = "list_update(\{build_w},val((wasm_bool(\{cond}) : Word[32])),word(1))"
  let inside = seq([@class.asm_cases_tac(tm(cond)),arw([@wasm.thm("wasm_bool")]),val_words_tac(),@int.asm_arith_tac])
  sym_prove("enc_std_add_cl_leaf_body",f.body(),[],
    [inside,seq([exs([fill]),arw([thm("enc_update_length")])])],
    rules=["enc_build_first","enc_node_width"]+@logic.step_rules,kind="lemma")
}

///|
fn build_split() -> Unit raise {
  let _ = lemma("enc_build_join","∀ n : Num, ∀ slots : \{word_list}, APPEND(take(n,slots),drop(n,slots)) == slots",
    seq([@nums.induct_tac,@lists.list_induct_tac,arw([@wasm.thm("take"),@wasm.thm("drop"),@lists.thm("APPEND")])]))
  let _ = lemma("enc_build_split","∀ queue : Word[32], ∀ heads0 : \{word_list}, LENGTH(heads0) == 1152 → "+
    "LENGTH(take(286,heads0)) == 286 && LENGTH(drop(286,heads0)) == 866 && "+
    "arr(val(queue),heads0) == star(arr(val(queue),take(286,heads0)),arr(val(queue)+1144,drop(286,heads0)))",
    seq([strip(),@tactics.mp_tac(at("arr_split",["val(\{leaf_queue})","take(286,\{fast_heads0})","drop(286,\{fast_heads0})"])),
      have("286 <= LENGTH(\{fast_heads0})",@int.asm_arith_tac),
      asimp([thm("length_take"),thm("length_drop"),thm("enc_build_join")]),calc(),arw([])]))
}

///|
let build_req : String = "2 <= \{leaf_n} && size <= 286 && val(\{leaf_freq})+4*size <= 4294967296 && "+
  "val(\{merge_lens})+4*size <= 4294967296 && val(\{leaf_queue})+4608 <= 4294967296"

///|
let build_sizes = "LENGTH(\{build_w}) == \{leaf_n} && LENGTH(\{build_l}) == size && LENGTH(\{fast_heads0}) == 1152"

///|
let build_words : Array[String] = ["weights0","bins","heads0"]

///|
let build_mem : String = stars([build_f,build_a,build_q],frame)

///|
let build_vals : Array[String] = [build_w,build_l,fast_heads0]

///|
let build_params : Array[String] = [leaf_freq,merge_lens,"word(\{leaf_n})",as_word("depth"),leaf_queue]

///|
let build_regs : Array[String] = build_params+["word(\{leaf_i})",as_word("v6")]

///|
let build_tick = "\{leaf_i} < 17 && 17-i == \{rank}"

///|
let build_req_iter = "\{build_req} && \{build_tick} && \{build_sizes}"

///|
let build_sort_regs : Array[String] = build_params+["word(\{leaf_i})","word(4*\{merge_n})"]

///|
let build_test = "word_and(wasm_bool((word(4*\{merge_n}) : Word[32]) == word(4)),wasm_bool(\{as_word("depth")} == word(7)))"

///|
fn build_spec() -> FunctionSpec {
  let vars = ["freq","lens","size","depth","queue"]+build_words
  let f = function_spec("build_huffman_lengths",vars,build_params,2,build_mem,zero,frame,requires=build_req+" && "+build_sizes)
  let q = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    "∃ outw : Word[32], ∃ weights0 : \{word_list}, ∃ bins : \{word_list}, ∃ heads0 : \{word_list}, "+
    "args == \{values(["outw"])} && \{build_sizes} && \{build_mem}(h)"
  {..f,post:q}
}

///|
fn build_framed(fact : String,parts : Array[String]) -> String {
  region("(h : \{heap}) => (\{fact}) && \{stars(parts,frame)}(h)")
}

///|
fn build_hidden(p : String,vars : Array[String]) -> String {
  p.replace_all(old=state_lambda,new=state_lambda+vars.map(v=>"∃ \{typed(v)}, ").join(""))
}

///|
fn build_body(f : FunctionSpec,p : String,q : String,ls : String) -> @kernel.Term raise {
  let (vars,body) = @basics.strip_forall(tm(f.body()))
  let a = @basics.strip_comb(body).1.to_array()
  a[5] = tm(p)
  a[7] = tm(q)
  a[8] = tm(ls)
  let more = [tm(rank),tm(leaf_i),tm(merge_n),tm(as_word("v6")),tm("(labs : List[\{sassn}])")]
  @bool.list_mk_forall(@list.List(vars.to_array()+more),@basics.list_mk_icomb("sl_triple_g",@list.List(a)))
}

///|
let build_labels = "(labs : List[\{sassn}])"

///|
let build_chosen = "st(NIL,\{values(build_sort_regs)},\{build_framed(build_req_iter+" && 1 <= "+merge_n+" && leaves <= size",[build_f,build_a,build_q])})"

///|
fn build_call_rules() -> Array[@kernel.Thm] raise {
  [@equal.gsym(thm("star_assoc")),thm("star_pure_r"),@class.thm("ETA_AX"),@lists.thm("APPEND")]
}

///|
fn build_sort(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm],f : FunctionSpec,ops : Array[@kernel.Term]) -> ArmPart raise {
  let start = join_state(build_regs,build_req_iter,build_mem)
  let then_ = build_chosen.replace_all(old="st(NIL,",new="st(APPEND(NIL,\{values([build_test])}),")
  let queue = "APPEND(\{fast_slots},drop(286,\{fast_heads0}))"
  let end_ = state_lambda+"∃ leaves : Num, ∃ weights0 : \{word_list}, ∃ heads0 : \{word_list}, (\{then_})(vs,lc,gs,ms,h)"
  let body = build_body(f,start,end_,build_labels)
  let sort = pick(funcs,"sort_leaves")
  let keep = build_framed(build_req_iter,[build_a,"arr(val(\{leaf_queue})+1144,drop(286,\{fast_heads0}))"])
  let args = [inst,leaf_freq,leaf_n,leaf_queue,as_word("word(\{leaf_i})"),build_w,"take(286,\{fast_heads0})",keep]
  let split = get_fact("enc_build_split",[leaf_queue,fast_heads0],tac=arw([]))
  let enter = seq([split,take_star(),arw(star_rules()),strip(),arw([]),@int.asm_arith_tac])
  let assemble = seq([take_star(),arw([thm("arr_split"),@lists.thm("LENGTH_APPEND")]+star_rules()),calc(),arw(star_rules()),strip(),arw([]),@int.asm_arith_tac])
  let sorted = join_state(build_params+["word(\{leaf_i})","word(4*\{leaf_e})"],
    build_req_iter+" && e <= size && LENGTH(\{leaf_weights}) == size && LENGTH(\{fast_slots}) == 286",
    stars(["arr(val(\{leaf_freq}),\{leaf_weights})","arr(val(\{leaf_queue}),\{fast_slots})",build_a,
      "arr(val(\{leaf_queue})+1144,drop(286,\{fast_heads0}))"],frame)).replace_all(old="vs == NIL",new="vs == \{values(["wasm_bool("+leaf_e+" == 0)"])}")
  let valid = sorted.replace_all(old="vs == "+values(["wasm_bool("+leaf_e+" == 0)"]),new="vs == NIL && 1 <= "+leaf_e)
  let good = seq([both([thm("wasm_bool_zero")]),take_star(),arw(star_rules()),strip(),arw([]),@int.asm_arith_tac])
  let check = seq([get_fact("enc_std_small",["4*\{leaf_e}"]),get_fact("enc_std_small",["4*\{leaf_n}"]),
    get_fact("enc_shl",["2",leaf_n]),both([thm("wasm_bool_zero"),@words.thm("WORD_ILT")]),
    @tactics.rule_assum_tac(t=>@equal.conv_rule(@words.word_reduce_conv,t)),@tactics.conv_tac(@words.word_reduce_conv),
    both([]),arw([@wasm.thm("wasm_bool")]),@tactics.repeat_tac(@class.cond_cases_tac),arw(star_rules()),@int.asm_arith_tac])
  let bail = seq([return_value(),exs([values([zero])]),rw([]),exs([as_word(zero),leaf_weights,build_l,queue]),split,assemble])
  let finish = seq([both([thm("wasm_bool_zero")]),exs([leaf_e,leaf_weights,queue]),rw([thm("st")]),split,assemble])
  let steps = cuts(funcs,specs,body,"build_sort",ops,[(sort.ordinal,args)],_=>build_regs,_=>[],
    [[enter],[check,check,bail,good,finish]],{1:[sorted,valid]},rules=build_call_rules())
  {body,steps,hidden:[]}
}

///|
let build_retry : String = build_hidden(join_state(build_regs,build_req_iter,build_mem),build_words+["v6"])

///|
fn build_arm(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm],f : FunctionSpec,ops : Array[@kernel.Term],pad : Bool) -> ArmPart raise {
  let body = build_body(f,build_chosen,build_retry,build_labels)
  let target = pick(funcs,if pad {"std_add_cl_leaf"} else {"merge_queues"})
  let keep = build_framed(build_req_iter,[if pad {build_a} else {build_f}])
  let args = if pad {[inst,leaf_queue,leaf_freq,fast_heads0,build_w,keep]} else {
    [inst,leaf_queue,merge_n,merge_lens,leaf_n,fast_heads0,build_l,keep]
  }
  let result = if pad {as_word(zero)} else {as_word("word(1)")}
  let data = if pad {[leaf_weights,build_l,fast_heads0]} else {[build_w,leaf_weights,fast_slots]}
  let fit = seq([take_star(),arw(star_rules()),strip(),arw([]),@int.asm_arith_tac])
  let ret = seq([return_value(),exs([values([result])]),rw([]),exs([result]+data),fit])
  let again = seq([exs(data),fit])
  let steps = cuts(funcs,specs,body,"build_"+target.name,ops,[(target.ordinal,args)],_=>build_sort_regs,_=>[],
    [[fit],[ret,again]],{},rules=build_call_rules())
  {body,steps,hidden:[]}
}

///|
fn ArmPart::priced(self : ArmPart,funcs : Array[FunctionSpec],specs : Array[@kernel.Thm]) -> BoundBody raise {
  let safe = @equal.conv_rule(beta(),self.safety())
  let bound = (table : @kernel.Thm,ok : @kernel.Thm)=>hide_iteration(
    @equal.conv_rule(beta(),price(funcs,specs,self.body,self.steps,table,ok)),self.hidden.map(typed))
  {safe,bound}
}

///|
fn BoundBody::then_(a : BoundBody,b : BoundBody) -> BoundBody raise {
  let bound = (table : @kernel.Thm,ok : @kernel.Thm)=>@logic.term_seq(ok,a.safe,(a.bound)(table,ok),(b.bound)(table,ok))
  {safe:compose(a.safe,b.safe),bound}
}

///|
fn BoundBody::hide(b : BoundBody,vs : Array[String]) -> BoundBody raise {
  let mut safe = b.safe
  for v in vs.rev() {
    let x = tm("(\{v})")
    let a = @basics.strip_comb(@kernel.concl(safe)).1.to_array()
    a[5] = @kernel.mk_abs(x,a[5])
    let rule = @bool.ispecl(@list.List(a),thm("sl_ex_g"))
    safe = @bool.mp(@equal.beta_rule(rule),@bool.gen(x,safe))
  }
  {safe,bound:(table,ok)=>hide_iteration((b.bound)(table,ok),vs)}
}

///|
/// Both continuations are safe for every surviving leaf count. The
/// condition only determines which native contract pays for this step.
fn build_choice(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm],f : FunctionSpec,op : @kernel.Term) -> BoundBody raise {
  let parts = @basics.strip_comb(op).1.to_array()
  let norm = @simp.pure_rewrite_rule(ths([@lists.thm("APPEND")]))
  let wrap = (pad : Bool)=>{
    let code = @basics.dest_list(parts[if pad {1} else {2}]).to_array()
    let arm = build_arm(funcs,specs,f,code,pad).priced(funcs,specs)
    let a = @basics.strip_comb(@kernel.concl(arm.safe)).1.to_array()
    let stack = @basics.strip_comb(a[5]).1.to_array()
    let rule = norm(@equal.conv_rule(beta(),@bool.ispecl(@list.List(a[:5].to_owned()+stack+[@kernel.rand(parts[0]),a[6],a[7],a[8]]),thm("sl_block_st_g"))))
    let labs = @kernel.rand(@basics.dest_imp(@kernel.concl(rule)).0)
    let safe = @bool.mp(rule,norm(@kernel.inst_rule(@list.List([(labs,a[8])]),arm.safe)))
    let bound = (table : @kernel.Thm,ok : @kernel.Thm)=>@logic.block_term(ok,@logic.total_g(arm.safe,(arm.bound)(table,ok)),stack[0],@kernel.rand(parts[0]))
    BoundBody::{safe,bound}
  }
  let yes = wrap(true)
  let no = wrap(false)
  let a = @basics.strip_comb(@kernel.concl(yes.safe)).1.to_array()
  let test_ = tm(as_word(build_test))
  let stack = @basics.strip_comb(a[5]).1.to_array()
  let rule = @bool.ispecl(@list.List(a[:5].to_owned()+stack+[test_]+parts+a[7:].to_owned()),thm("sl_if_st_g"))
  let pos = tm("!(\{as_word(build_test)} == word(0))")
  let neg = tm("\{as_word(build_test)} == word(0)")
  let safe = @bool.mp(rule,@bool.conj(@bool.disch(pos,yes.safe),@bool.disch(neg,no.safe)))
  let bound = (table : @kernel.Thm,ok : @kernel.Thm)=>@logic.if_term(
    @bool.disch(pos,(yes.bound)(table,ok)),@bool.disch(neg,(no.bound)(table,ok)))
  BoundBody::{safe,bound}.hide(["leaves","weights0","heads0"].map(typed))
}

///|
fn build_state(c : String) -> String {
  build_hidden(join_state(build_regs,"\{build_req} && \{leaf_i} < 17 && \{c} && \{build_sizes}",build_mem),
    build_words+["v6"]).replace_all(old=state_lambda,new=state_lambda+"∃ i : Num, ")
}

///|
fn build_step(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm],f : FunctionSpec) -> BoundBody raise {
  let ops = @basics.dest_list(@kernel.rand(std_ops(f.name)[0])).to_array()
  let branch = build_choice(funcs,specs,f,ops[17])
  let first = build_sort(funcs,specs,f,ops[:17].to_owned()).priced(funcs,specs)
  let mid = first.then_(branch) catch {e=>raise Failure("joining sorted leaves: "+e.to_string())}
  let rp = body_post("(\{f.post})")
  let ls = "CONS(\{build_state("17-i < "+rank)},[\{rp}])"
  let last = build_body(f,build_retry,rp,ls)
  let next = seq([exs(Array::make(2,"(NIL : List[Value])")),rw([@lists.thm("APPEND")]),both([thm("wasm_bool_zero"),@equal.gsym(@words.thm("WORD_ADD")),@equal.gsym(@words.thm("VAL_EQ"))]),
    val_words_tac(),exs(["\{leaf_i}+1"]+build_vals),val_words_tac(),arw([]),@int.asm_arith_tac])
  let stop = seq([exs(build_vals),arw([])])
  let cuts_ = cuts(funcs,specs,last,"build_retry",ops[18:].to_owned(),[],_=>[],_=>[],[[next,stop]],{})
  let suffix = ArmPart::{body:last,steps:cuts_,hidden:[]}.priced(funcs,specs)
  let inst_ = (t : @kernel.Thm)=>@equal.conv_rule(beta(),@kernel.inst_rule(@list.List([(tm(ls),tm(build_labels))]),t))
  let prefix : BoundBody = {safe:inst_(mid.safe),bound:(table,ok)=>(mid.bound)(table,ok)}
  prefix.then_(suffix).hide(["i : Num"]+(build_words+["v6"]).map(typed))
}

///|
fn prove_builder(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm]) -> BoundBody raise {
  let f = pick(funcs,"build_huffman_lengths")
  build_split()
  let iteration = build_step(funcs,specs,f)
  let dec = seq([strip(),arw([]),exs(["17-\{leaf_i}"]),@tactics.thenl(@tactics.conj_tac,@list.List([
    @int.asm_arith_tac,seq([exs([leaf_i]+build_vals+[as_word("v6")]),arw([])])]))])
  let init = seq([strip(),arw([@lists.thm("APPEND")]),exs(["17"]),
    @tactics.thenl(@tactics.conj_tac,@list.List([@int.arith_tac,seq([exs(["0"]+build_vals),
      @tactics.try_tac(exs([as_word(zero)])),arw([]),calc(),arw([])])]))])
  let p = body_pre("(\{f.pre})","(args : List[Value])",f.zeros())
  let proof = iteration.ranked("build_retry_loop","r","17",p,dec,init,result=true)
  {..proof,safe:link_body(f,proof.safe)}
}
