// At the boundary between the two passes, the count, fixed price and
// serialized commands all come from one and the same scan witness.

///|
let std_count = "(ncmd : Word[32])"

///|
let std_ready = "(zfact : Bool) && \{block_stable} && \{fast_bounds} && val(\{wp})+360512 <= 4294967296"

///|
let std_tail_mem = "arr(val(\{std_tree_ptr})+4,TL(\{std_scratch0}))"

///|
fn std_input_mem() -> String {
  let tape = tape_mem(fast_ts,fast_pool).replace_all(old=fast_tp,new=block_tape_ptr)
  let mem = stars(controls(block_old)+fast_spans+[output(wire_bytes),tape,
    "arr(val(\{block_heads_ptr}),\{fast_slots})",cell("work",327744,"word(enc_price(ts))"),
    "arr(val(\{std_tree_ptr})+4,\{std_scratch})"],frame)
  "(h : \{heap}) => ∃ ts : \{token_list}, ∃ pool : \{word_list}, ∃ slots : \{word_list}, ∃ scratch : \{word_list}, "+
    "\{std_count} == word(LENGTH(ts)) && \{hand_scan} && LENGTH(ts)+LENGTH(pool) == 32768 && "+
    "LENGTH(slots) == 16384 && LENGTH(scratch) == 8191 && \{mem}(h)"
}

///|
fn std_retry(t : String,s : String,a : String) -> String {
  stars(controls(block_old)+fast_spans+[output(wire_bytes)]+std_private(t,s,a),frame)
}

///|
fn std_try_spec() -> FunctionSpec {
  let args = fast_args.filter(x=>x!="tape0" && x!="heads0")+["ncmd"]
  let regs = [wp,std_count,"word(\{chunk})",block_target,"word(\{transaction_space})","wasm_bool(\{fast_stop})"]
  let f = function_spec("std_try_dynamic",args,regs,12,"("+std_input_mem()+")",zero,frame,requires=std_ready)
  let unchanged = std_retry(workspace_tape,fast_slots,std_scratch)
  let retry = "∃ tape : \{word_list}, ∃ slots : \{word_list}, ∃ scratch : \{word_list}, "+
    "\{std_ready} && \{std_space(workspace_tape,fast_slots,std_scratch)} && \{unchanged}(h)"
  let post = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    "∃ rc : Word[32], args == \{values(["rc"])} && (if rc == word(0) { \{retry} } else { (\{std_block_spec().post})(args,gs,ms,h) })"
  {..f,post}
}

///|
fn std_scratch_head() -> Unit raise {
  let l = @lists.thm
  let _ = lemma("enc_std_scratch_head","∀ work : Word[32], ∀ scratch0 : \{word_list}, "+
    "val(work)+360512 <= 4294967296 && LENGTH(scratch0) == 8192 → LENGTH(TL(scratch0)) == 8191 && "+
    "arr(val(\{std_tree_ptr}),scratch0) == star(\{cell("work",327744,"HD(scratch0)")},\{std_tail_mem})",
    seq([strip(),get_fact("enc_dest",[wp,"327744"]),get_fact("nonempty_cons",[std_scratch0],tac=@int.asm_arith_tac),
      subst_vars(),both([l("HD"),l("TL"),l("LENGTH"),thm("arr_cons")]),arw([]),@int.asm_arith_tac]))
}

///|
priv struct ArmPart {
  body : @kernel.Term
  steps : Array[Cut]
  hidden : Array[String]
}

///|
fn ArmPart::safety(self : ArmPart) -> @kernel.Thm raise {
  let safe = chain(self.body,self.steps)
  let a = @basics.strip_comb(@basics.strip_forall(@kernel.concl(safe)).1).1.to_array()
  for v in self.hidden.rev() {
    let (args,t) = @basics.strip_abs(a[5])
    let goal = @bool.mk_exists(tm("(\{typed(v)})"),t)
    a[5] = args.to_array().rev_fold(init=goal,(q,x)=>@kernel.mk_abs(x,q))
  }
  @tactics.prove(@basics.list_mk_icomb("sl_triple_g",@list.List(a)),
    seq(Array::make(self.hidden.length(),@logic.intro_tac())+[@tactics.match_accept_tac(safe)]))
}

///|
fn prove_std_arm(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm]) -> Array[ArmPart] raise {
  std_scratch_head()
  let f = pick(funcs,"std_encode_block")
  let part = @basics.strip_comb(std_ops("encode_block")[3]).1.to_array()
  let arm = @basics.dest_list(part[1]).to_array()
  let (vars,triple) = @basics.strip_forall(tm(f.body()))
  let a = @basics.strip_comb(triple).1.to_array()
  let labels = tm("(labs : List[\{sassn}])")
  let body = (p : String,q : String,hidden : Array[String])=>{
    let cs = a.copy()
    cs[5] = tm(p)
    cs[7] = tm(q)
    cs[8] = labels
    let vs = vars.to_array()+[labels]+hidden.map(v=>tm("(\{typed(v)})"))
    @bool.list_mk_forall(@list.List(vs),@basics.list_mk_icomb("sl_triple_g",@list.List(cs)))
  }
  let start = f.params+[zero,zero]
  let pre = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{f.pre})(\{values(f.params)},gs,ms,h)"
  let initial = "st(NIL,\{values(start)},\{pre})"
  let locals = f.params+[std_count,zero]
  let ready = join_state(locals,std_ready,"("+std_input_mem()+")")
  let retry = join_state(locals,std_ready+" && "+std_space(before_tape,before_heads,before_scratch),std_retry(before_tape,before_heads,before_scratch))
  let hide = (p : String,vs : Array[String])=>p.replace_all(old=state_lambda,new=state_lambda+vs.map(v=>"∃ \{typed(v)}, ").join(""))
  let saved = ["ncmd"]
  let all = saved+["before_tape","before_heads","before_scratch"]
  let b = body(initial,hide(ready,saved),[])
  let scan_ = pick(funcs,"std_basic_block")
  let params = [inst]+fast_args.map(v=>if v=="zfact" {std_ready+" && LENGTH(TL(\{std_scratch0})) == 8191"} else {"(\{typed(v)})"})+
    ["HD(\{std_scratch0})",region(stars([std_tail_mem],frame))]
  let split = seq([get_fact("enc_std_scratch_head",[wp,std_scratch0],tac=use_hypotheses()),take_star(),both(star_rules()),arw(star_rules())])
  let scanned = seq([exs([fast_ts,fast_pool,fast_slots,"TL(\{std_scratch0})"]),take_star(),arw(star_rules())])
  let begin = cuts(funcs,specs,b,"std_propose",arm[:11].to_owned(),[(scan_.ordinal,params)],_=>start,_=>[],[[split],[scanned]],{})
  let first : ArmPart = {body:b,steps:begin,hidden:[]}
  let enter = body(ready,hide(retry,all),saved)
  let test_ = pick(funcs,"std_try_dynamic")
  let ptr = (pick(funcs,"pointer").ordinal,[inst,wp,std_ready,region("("+std_input_mem()+")")])
  let trial = (test_.ordinal,[inst]+test_.terms())
  let forward = seq([exs([fast_ts,fast_pool,fast_slots,std_scratch]),arw([])])
  let check = (cond : String)=>seq([@tactics.undisch_then(tm(cond),t=>seq([both([t]),@tactics.assume_tac(t)])),@tactics.first_x_assum(t=>if @basics.is_exists(@kernel.concl(t)) {@tactics.strip_assume_tac(t)} else {@tactics.no_tac}),@logic.split_conjs()])
  let rc = "(rc : Word[32]) == word(0)"
  let ret = seq([return_value(),check("!(\{rc})"),exs([values(["rc"])]),arw([]),
    exs([std_rate,workspace_tape,fast_slots,std_scratch,packet_next,packet_y,packet_s,as_word("tcount"),as_word("btag")]),arw([])])
  let again = seq([check(rc),exs([workspace_tape,fast_slots,std_scratch]),arw([])])
  let try_ = cuts(funcs,specs,enter,"std_offer",arm[11:21].to_owned(),[ptr,trial],_=>locals,_=>[],[[forward],[forward],[ret,again]],{})
  let middle : ArmPart = {body:enter,steps:try_,hidden:saved}
  let last = body(retry,state_lambda+"false",all)
  let fallback = pick(funcs,"fast_basic_block")
  let extra = region(stars(["arr(val(\{std_tree_ptr}),\{before_scratch})"],frame))
  let args = [inst]+fast_args.map(v=>match v {
    "tape0"=>before_tape
    "heads0"=>before_heads
    "zfact"=>"(zfact : Bool) && LENGTH(\{before_scratch}) == 8192"
    _=>"(\{typed(v)})"
  })+[extra]
  let fit = seq([take_star(),arw(star_rules()),@int.asm_arith_tac])
  let finish = seq([return_value(),exs([values([fast_block_result])]),arw([]),
    exs([fast_rate,workspace_tape,fast_slots,before_scratch,packet_next,packet_y,packet_s,
      as_word("word(LENGTH(\{fast_ts}))"),as_word("wasm_bool(\{fast_choice})")]),arw([]),
    @class.asm_cases_tac(tm(block_room)),@tactics.pop_assum(t=>both([t])),@logic.split_conjs(),
    get_fact("enc_std_fallback",plan_values,tac=use_hypotheses()) |> @tactics.try_tac, both(star_rules()),arw([]),@logic.show_goal("retry")])
  let run = cuts(funcs,specs,last,"std_retry",arm[21:].to_owned(),[(fallback.ordinal,args)],_=>locals,_=>[],[[fit],[finish]],{})
  let end_ : ArmPart = {body:last,steps:run,hidden:all}
  [first,middle,end_]
}

///|
/// Only the mode-2 arm is reachable. Its two Return instructions
/// discharge the native result directly. The suffix has no incoming
/// states, even though the extracted suffix itself contains a Call.
fn prove_std_encode(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm]) -> BoundBody raise {
  let f = pick(funcs,"std_encode_block")
  let slices = prove_std_arm(funcs,specs)
  let safe = slices.map(s=>@equal.conv_rule(beta(),s.safety()))
  let arm = compose(safe[0],compose(safe[1],safe[2]))
  let ops = std_ops("encode_block")
  let parts = @basics.strip_comb(ops[3]).1.to_array()
  let ty = @kernel.rand(parts[0])
  let body = tm(f.body())
  let a = @basics.strip_comb(@basics.strip_forall(body).1).1.to_array()
  let u = @basics.strip_comb(@kernel.concl(arm)).1.to_array()
  let stack = @basics.strip_comb(u[5]).1.to_array()
  let env = u[:5].to_owned()
  let norm = @simp.pure_rewrite_rule(ths([@lists.thm("APPEND")]))
  let block = norm(@equal.conv_rule(beta(),@bool.ispecl(
    @list.List(env+stack+[ty,u[6],u[7],a[8]]),thm("sl_block_st_g"))))
  let labels = @kernel.rand(@basics.dest_imp(@kernel.concl(block)).0)
  let blocked = @bool.mp(block,norm(@kernel.inst_rule(@list.List([(labels,u[8])]),arm)))
  let test_ = stack+[tm(as_word("word(1)"))]+parts
  let nz = @tactics.prove(tm("!((word(1) : Word[32]) == word(0))"),@tactics.conv_tac(@words.word_reduce_conv))
  let reduce = @simp.rewrite_rule(ths([nz,@lists.thm("APPEND"),@arith.thm("MAX")]))
  let if_ = @bool.ispecl(@list.List(env+test_+[u[7],a[8]]),thm("sl_if_st_g"))
  let branch = @bool.mp(reduce(if_),reduce(blocked))
  let mode = @logic.triple_l_terms(@kernel.concl(branch)).0
  let init = segment("enc_std_mode",body,a[5],ops[:3].to_owned(),mode,
    vcs=[seq([rw([@wasm.thm("wasm_bool")]),@tactics.conv_tac(@words.word_reduce_conv),arw([])])])
  let rest = @lists.mk_list(@list.List(ops[4:].to_owned()),@kernel.type_of(ops[0]))
  let last = @bool.ispecl(@list.List(env+[rest,u[4],a[8]]),thm("sl_false_g"))
  let clean = (t : @kernel.Thm)=>@equal.conv_rule(beta(),t)
  let result = link_body(f,compose(clean(init),compose(clean(branch),clean(last))))
  let bound = (table : @kernel.Thm,ok : @kernel.Thm)=>{
    let run = slices.map(p=>hide_iteration(@equal.conv_rule(beta(),price(funcs,specs,p.body,p.steps,table,ok)),p.hidden.map(typed)))
    let cost = prepend_bounds(ok,[(safe[0],run[0]),(safe[1],run[1])],run[2])
    let wrap = @logic.block_term(ok,@logic.total_g(arm,cost),stack[0],ty)
    let inner = @kernel.rand(@kernel.rand(@kernel.concl(wrap)))
    let rule = @bool.ispecl(@list.List(u[1:4].to_owned()+test_+[inner,tm("0")]),thm("sl_term_if"))
    let chosen = @bool.mp(reduce(rule),reduce(wrap))
    let empty = @basics.list_mk_icomb("sl_term",@list.List(u[1:4].to_owned()+[u[7],rest,tm("0")]))
    let vacuous = @tactics.prove(empty,rw(["sl_term","keep","lift","star"].map(thm)))
    let suffix = @logic.term_seq(ok,branch,chosen,vacuous)
    let total = @logic.term_seq(ok,@equal.conv_rule(beta(),init),@equal.conv_rule(beta(),@logic.term_of_bound(ok,init)),suffix)
    let args = @basics.strip_comb(@kernel.concl(total)).1.to_array()
    args[3] = a[5]
    let exact = @basics.list_mk_icomb("sl_term",@list.List(args))
    let raw = @kernel.eq_mp(@equal.sym(beta()(exact)),@equal.conv_rule(beta(),total))
    // The surrounding loop hides the current spans. Bound the two
    // scanner calls before quantifying over their lengths.
    let mono = @bool.ispecl(@list.List(args+[tm("1800000000000")]),thm("enc_uniform_cost"))
    let limit = @tactics.prove(@basics.dest_imp(@kernel.concl(mono)).0,
      seq([@logic.beta_goal(),strip(),@tactics.repeat_tac(@class.cond_cases_tac),@int.asm_arith_tac]))
    @bool.mp(@bool.mp(mono,limit),raw)
  }
  {safe:result,bound}
}
