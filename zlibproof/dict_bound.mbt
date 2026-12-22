// Only the FDICT arm reads a dictionary header. Inside that arm the
// caller's presence flag controls the second (whole-dictionary) SIMD
// call. Bound both conditional calls under the same facts as safety.

///|
fn branch_cost(
  ok : @kernel.Thm,
  op : @kernel.Term,
  zero : @kernel.Term,
  prefix : Array[String],
  yes : @kernel.Thm,
  no : @kernel.Thm,
) -> @kernel.Thm raise {
  let ot = @kernel.rand(@basics.strip_comb(op).1.to_array()[0])
  let stack = tm("(\{values(prefix)} : List[Value])")
  let a = @logic.block_term(ok,yes,stack,ot)
  let b = @logic.block_term(ok,no,stack,ot)
  let both = @logic.if_term(@bool.disch(@bool.mk_neg(zero),a),@bool.disch(zero,b))
  @simp.pure_rewrite_rule(ths([@lists.thm("APPEND")]))(both)
}

///|
fn dict_bound(
  funcs : Array[FunctionSpec],
  body : @kernel.Thm,
  code : @kernel.Term,
  specs : Array[@kernel.Thm],
  ok : @kernel.Thm,
  apply_call : ((Int,Array[String]),Array[String],Array[String]) -> (@kernel.Thm,@kernel.Thm) raise,
) -> @kernel.Thm raise {
  let calls = dict_calls(funcs)
  let joins = dict_joins()
  let vc = dict_conditions()
  let rules = call_rules()
  let label = "zlib_dict_cut_"
  let (pre,_,post,_) = @logic.triple_l_terms(@kernel.concl(@bool.spec_all(body)))
  let ops = @basics.dest_list(code).to_array()
  let if_at = ops.search_by(op => @logic.head_name(op) == "If").unwrap()
  let outer = @basics.strip_comb(ops[if_at]).1.to_array()
  let arm = @basics.dest_list(outer[1]).to_array()
  let skip = @basics.dest_list(outer[2]).to_array()
  let inner_at = arm.length()-2
  let inner = @basics.strip_comb(arm[inner_at]).1.to_array()
  let hash = @basics.dest_list(inner[1]).to_array()
  let absent = @basics.dest_list(inner[2]).to_array()
  let truth = tm(state_lambda+"true")
  let context = (stage : Int, facts : String) => {
    let mem = region("(h : \{heap}) => (\{facts}) && \{dict_before}(h)")
    tm("st(NIL,\{values(dispatch_locals(stage))},\{mem})")
  }
  let scalar = (safe : @kernel.Thm) => @logic.total_g(safe,@logic.term_of_bound(ok,safe))
  let call = (i : Int) => {
    let stage = [0,1,2,3,5,6,6,8,9,10][i]
    apply_call(calls[i],dispatch_locals(stage),if i == 2 {["src",reg_vars[1]]} else {[]})
  }
  let entry = (term : @kernel.Thm) => @basics.strip_comb(@kernel.concl(term)).1.to_array()[3]
  // Three operands of check_dict are held below the nested if.
  let present_pre = context(6,validated)
  let missing = tm("\{has} == word(0)")
  let (update,update_term) = call(5)
  let args = @bool.undisch(segment(label+"hash",body,present_pre,
    hash[:hash.length()-1].to_owned(),@logic.triple_l_terms(@kernel.concl(update)).0,
    condition=Some(@bool.mk_neg(missing)),vcs=[vc[2]],rws=rules))
  let digest = @logic.total_seq(ok,scalar(args),@logic.total_g(update,update_term))
  let zero = scalar(segment(label+"absent",body,present_pre,absent,truth))
  let nested = branch_cost(ok,arm[inner_at],missing,["src","work","has"],digest,zero)
  let fdict = tm("wasm_bool(\{head_result} == word(4294967293)) == word(0)")
  let branch_pre = context(4,dict_limits)
  let (length,len_term) = call(4)
  let (lp,_,lq,_) = @logic.triple_l_terms(@kernel.concl(length))
  let at = arm.search_by(op => @logic.head_name(op) == "Call").unwrap()
  let before = @bool.undisch(segment(label+"fdict",body,branch_pre,arm[:at].to_owned(),lp,
    condition=Some(@bool.mk_neg(fdict)),vcs=vc[:2].to_owned(),afters=[joins[1]],rws=rules))
  let flag = segment(label+"flag",body,lq,arm[at+1:inner_at].to_owned(),entry(nested),rws=rules)
  let (id,id_term) = call(6)
  let check = segment(label+"digest",body,entry(nested),[arm[inner_at]],
    tm(joins[2]),specs~,calls=[calls[5]],vcs=vc[2:4].to_owned(),rws=rules)
  let slot = segment(label+"slot",body,tm(joins[2]),[],
    @logic.triple_l_terms(@kernel.concl(id)).0,vcs=[vc[4]],rws=rules)
  let bound = prepend_bounds(ok,[
    (before,@logic.term_of_bound(ok,before)),(length,len_term),
    (flag,@logic.term_of_bound(ok,flag)),(check,nested),(slot,@logic.term_of_bound(ok,slot)),
  ],id_term)
  let safe = @bool.undisch(segment(label+"validated",body,branch_pre,arm,truth,
    condition=Some(@bool.mk_neg(fdict)),specs~,calls=calls[4:7].to_owned(),
    vcs=vc[:5].to_owned(),afters=joins[1:3].to_owned(),rws=rules))
  let plain = scalar(segment(label+"plain",body,branch_pre,skip,truth))
  let gate_term = branch_cost(ok,ops[if_at],fdict,[],@logic.total_g(safe,bound),plain)
  // The remaining early returns contain no calls. Only the normal exit
  // of each span passes its proved postcondition to the next callee.
  let steps = []
  let mut p = pre
  let mut k = 0
  let mut start = 0
  for i,op in ops {
    if i == if_at {
      let args = segment(label+"head",body,p,ops[start:i].to_owned(),entry(gate_term),rws=rules)
      steps.push((args,@logic.term_of_bound(ok,args)))
      p = tm(joins[0])
      let gate_safe = segment(label+"gate",body,entry(gate_term),[op],p,specs~,
        calls=calls[4:7].to_owned(),vcs=vc[:7].to_owned(),afters=joins[1:3].to_owned(),rws=rules)
      steps.push((gate_safe,gate_term))
      start = i+1
      k = 7
    } else if @logic.head_name(op) == "Call" {
      let (safe,cost) = call(k)
      let (a,_,b,_) = @logic.triple_l_terms(@kernel.concl(safe))
      let j = 7+3*(k-7)
      let span = segment(label+"args_\{k}",body,p,ops[start:i].to_owned(),a,
        vcs=if k < 7 { [] } else { vc[j:j+3].to_owned() },
        afters=if k < 7 { [] } else { [joins[k-4]] },rws=rules)
      steps.push((span,@logic.term_of_bound(ok,span)))
      steps.push((safe,cost))
      p = b
      start = i+1
      k += 1
    }
  }
  let tail = segment(label+"status",body,p,ops[start:].to_owned(),post,vcs=vc[16:].to_owned(),rws=rules)
  prepend_bounds(ok,steps,@logic.term_of_bound(ok,tail))
}
