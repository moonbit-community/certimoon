///|
/// A cut in the extracted body. Keep the same module, return assertion
/// and labels as its safety proof, including the early error returns.
pub fn segment(
  name : String,
  body : @kernel.Thm,
  p : @kernel.Term,
  ops : Array[@kernel.Term],
  q : @kernel.Term,
  specs~ : Array[@kernel.Thm] = [],
  calls~ : Array[(Int,Array[String])] = [],
  vcs~ : Array[@tactics.Tactic] = [],
  rws~ : Array[@kernel.Thm] = [],
  condition~ : @kernel.Term? = None,
  afters~ : Array[String] = [],
) -> @kernel.Thm raise {
  let (vars, triple) = @basics.strip_forall(@kernel.concl(body))
  let a = @basics.strip_comb(triple).1.to_array()
  let bs = @lists.mk_list(@list.List(ops), @kernel.type_of(tm("Drop")))
  let goal = @basics.list_mk_icomb(
    "sl_triple_g",
    @list.List(a[:5].to_owned() + [p, bs, q, a[8]]),
  )
  let goal = match condition {
    Some(t) => @bool.mk_imp(t, goal)
    None => goal
  }
  @bool.spec_all(
    @logic.sym_prove_term(
      name,
      @bool.list_mk_forall(vars, goal),
      [],
      vcs,
      rules=["zselect"]+@logic.step_rules, specs~, calls~,afters~,
      rws~,
      kind="lemma",
    ),
  )
}

///|
/// At each cut only normal completion reaches the remainder. For a
/// return the safety proof for the prefix already handles the exit.
pub fn prepend_bounds(
  ok : @kernel.Thm,
  steps : Array[(@kernel.Thm, @kernel.Thm)],
  tail : @kernel.Thm,
) -> @kernel.Thm raise {
  let mut result = tail
  for i = steps.length() - 1; i >= 0; i = i - 1 {
    result = @logic.term_seq(ok, steps[i].0, steps[i].1, result)
  }
  result
}

///|
/// Prove termination bottom up. The hypothesis discharged at each call
/// is the same native equations used to establish module safety.
pub fn module_bounds(
  funcs : Array[FunctionSpec],
  bodies : Array[@kernel.Term],
  safety : Array[@kernel.Thm],
  specs : Array[@kernel.Thm],
  module_th : @kernel.Thm,
  order : Array[Int],
  loops : Map[String,Fragment],
  dispatch : Dispatch,
  other~ : Map[String,Dispatch] = {},
  custom~ : Map[String,(@kernel.Thm,@kernel.Thm) -> @kernel.Thm raise] = {},
) -> Unit raise {
  let mod_th = @bool.spec_all(module_th)
  let table = @kernel.assume_rule(@basics.dest_imp(@kernel.concl(mod_th)).0)
  let ok = @bool.mp(mod_th, table)
  let ns = @bool.conjuncts_rule(table).to_array()
  let vs = tm("(vs0 : List[Value])")
  let lc = tm("(lc0 : List[Value])")
  for i in order {
    let f = funcs[i]
    let safe = @bool.spec_all(safety[i])
    let term = if !loops.contains(f.name) && f.name != "dispatch" && f.name != "inflate" && f.name != "inflate_dict" && !other.contains(f.name) && !custom.contains(f.name) {
      @logic.term_of_bound(ok, safe)
    } else {
      let raw = if loops.get(f.name) is Some(proof) {
        @bool.prove_hyp(ok, proof.term)
      } else if custom.get(f.name) is Some(build) {
        build(table,ok)
      } else {
        caller_bound(funcs, table, ok, safety[i], bodies[i], specs, f, other.get(f.name).unwrap_or(dispatch))
      }
      // sl_term has the body as its penultimate argument. Fold just
      // that occurrence, avoiding a rewrite net over the full Wasm AST.
      let code = @equal.sym(thm(f.code()))
      @equal.conv_rule(@equal.rator_conv(@equal.rand_conv(_ => code)), raw)
    }
    let total = @bool.gen(
      tm("(args : List[Value])"),
      @logic.total_g(safe, term),
    )
    let call = @logic.call_term(
      ok,
      @bool.spec_all(specs[i]),
      ns[i],
      total,
      vs,
      lc,
      tm("(\{f.zeros()} : List[Value])"),
      zeros_tac(),
      arity_tac(),
    )
    let vars = @basics.strip_forall(@kernel.concl(safety[i])).0.to_array()
    let closed = @bool.genl(
      @list.List(vars[:vars.length() - 1].to_owned() + [vs, lc]),
      @bool.disch(@kernel.concl(table), call),
    )
    @logic.record(f.scope + "_" + f.name + "_call_term", closed)
  }
}

///|
/// The optimizer keeps the earlier arguments on the stack during length calls.
pub fn bounded_call(
  funcs : Array[FunctionSpec],
  table : @kernel.Thm,
  body : @kernel.Thm,
  specs : Array[@kernel.Thm],
  call : (Int32, Array[String]),
  locals : Array[String],
  prefix~ : Array[String] = [],
) -> (@kernel.Thm, @kernel.Thm) raise {
  let a = @basics.strip_comb(@kernel.concl(@bool.spec_all(body))).1.to_array()
  let (j, args) = call
  let spec = specialize(specs[j], args)
  let pq = @basics.strip_comb(@kernel.concl(spec)).1.to_array()
  let stack = tm("(\{values(prefix)} : List[Value])")
  let lc = tm(values(locals))
  let inst = a[1:4].to_owned() + args[1:].to_owned().map(tm) + [stack, lc]
  let term = @bool.mp(
    @bool.ispecl(
      @list.List(inst),
      thm(funcs[j].scope + "_" + funcs[j].name + "_call_term"),
    ),
    table,
  )
  let rule = @bool.ispecl(
    @list.List(
      a[:5].to_owned() + [tm(funcs[j].index.to_string()), pq[2], pq[3], stack, lc, a[8]],
    ),
    thm("sl_call_g"),
  )
  (@bool.mp(rule, spec), term)
}

///|
/// A signed outcome checked at one of the dispatcher's nested ifs.
/// The negative arm returns this word. The other arm calls the next leaf.
pub(all) struct Arm {
  slot : Int
  value : String
  facts : String
  memory : String
  prepare : @tactics.Tactic
}

///|
pub(all) struct Dispatch {
  calls : Array[(Int,Array[String])]
  arms : Array[Arm]
  // Live operands below each of the three length calls, and the
  // local that receives the length (-1 if kept on the operand stack).
  lengths : Array[(Array[String],Int)]
}

///|
fn dispatch_if(
  funcs : Array[FunctionSpec],
  table : @kernel.Thm,
  ok : @kernel.Thm,
  body : @kernel.Thm,
  op : @kernel.Term,
  specs : Array[@kernel.Thm],
  plan : Dispatch,
  depth : Int,
  locals : Array[String],
) -> @kernel.Thm raise {
  let arm = plan.arms[depth]
  let label = funcs[0].scope + "_"+plan.lengths.length().to_string()+"_branch_\{depth}_"
  let ins = @basics.strip_comb(op).1.to_array()
  let ot = @kernel.rand(ins[0])
  let nil = tm("(NIL : List[Value])")
  let locals = locals.copy()
  locals[arm.slot] = arm.value
  let lc = values(locals)
  let mem = region("(h : \{heap}) => (\{arm.facts}) && \{arm.memory}(h)")
  let p = tm("st(NIL,\{lc},\{mem})")
  let cond = tm("wasm_bool(word_ilt(\{arm.value},word(0))) == word(0)")
  let yes = segment(
    label+"error",body,p,@basics.dest_list(ins[1]).to_array(),
    tm("st(\{values([arm.value])},\{lc},\{mem})"),
  )
  let yes = @logic.block_term(ok,@logic.total_g(yes,@logic.term_of_bound(ok,yes)),nil,ot)
  let k = depth + plan.lengths.length()+1
  let (safe,term) = bounded_call(funcs,table,body,specs,plan.calls[k],locals)
  let ops = @basics.dest_list(ins[2]).to_array()
  let (pre,_,post,_) = @logic.triple_l_terms(@kernel.concl(safe))
  let mut at = 0
  while at < ops.length() && @logic.head_name(ops[at]) != "Call" { at += 1 }
  guard at < ops.length() else { raise Failure("expected conditional call") }
  let no = @bool.undisch(segment(
    label+"args",body,p,ops[:at].to_owned(),pre,
    condition=Some(cond),vcs=[arm.prepare],rws=call_rules(),
  ))
  let start = @logic.total_seq(
    ok,@logic.total_g(no,@logic.term_of_bound(ok,no)),@logic.total_g(safe,term),
  )
  let total = if at+1 == ops.length() {
    start
  } else {
    let last = ops.length()-1
    let tail = dispatch_if(funcs,table,ok,body,ops[last],specs,plan,depth+1,locals)
    let entry = @basics.strip_comb(@kernel.concl(tail)).1.to_array()[3]
    let sign = segment(label+"sign",body,post,ops[at+1:last].to_owned(),entry,rws=call_rules())
    let term = prepend_bounds(ok,[(no,@logic.term_of_bound(ok,no)),(safe,term),
      (sign,@logic.term_of_bound(ok,sign))],tail)
    // Re-use the symbolic safety rules for the nested conditional. Only
    // termination is needed at the enclosing block's normal exit.
    let tail_safe = @bool.undisch(segment(
      label+"continuation",body,p,ops,tm(state_lambda+"true"),
      condition=Some(cond),specs~,calls=plan.calls[k:].to_owned(),
      vcs=plan.arms[depth:].to_owned().map(a=>a.prepare),rws=call_rules(),
    ))
    @logic.total_g(tail_safe,term)
  }
  let no = @logic.block_term(ok,total,nil,ot)
  let bound = @logic.if_term(@bool.disch(@bool.mk_neg(cond),yes),@bool.disch(cond,no))
  @simp.pure_rewrite_rule(ths([@lists.thm("APPEND")]))(bound)
}

///|
fn caller_bound(
  funcs : Array[FunctionSpec],
  table : @kernel.Thm,
  ok : @kernel.Thm,
  body : @kernel.Thm,
  code : @kernel.Term,
  specs : Array[@kernel.Thm],
  f : FunctionSpec,
  plan : Dispatch,
) -> @kernel.Thm raise {
  let dispatch = f.name == "dispatch" || f.name == "dispatch_dict"
  let linear = f.name == "finish" || f.name == "adler32_update"
  let calls = if dispatch || linear { plan.calls } else {
    [(pick(funcs,if f.name == "inflate_dict" { "dispatch_dict" } else { "dispatch" }).ordinal,["(inst : Inst)"] + f.terms())]
  }
  let locals = f.params + Array::make(f.locals,zero)
  let ops = @basics.dest_list(code).to_array()
  let mut pre = @logic.triple_l_terms(@kernel.concl(@bool.spec_all(body))).0
  let steps = []
  let mut start = 0
  let mut k = 0
  for i, op in ops {
    if @logic.head_name(op) != "Call" { continue }
    let prefix = if (dispatch || linear) && k < plan.lengths.length() { plan.lengths[k].0 } else { [] }
    if dispatch && k > 0 && plan.lengths[k-1].1 >= 0 {
      locals[plan.lengths[k-1].1] = reg_vars[2*k-1]
    }
    let (safe,term) = bounded_call(funcs,table,body,specs,calls[k],locals,prefix~)
    let (entry,_,exit,_) = @logic.triple_l_terms(@kernel.concl(safe))
    let args = segment(
      f.scope+"_"+f.name+"_args_\{k}",body,pre,ops[start:i].to_owned(),entry,
      rws=call_rules(),
    )
    steps.push((args,@logic.term_of_bound(ok,args)))
    steps.push((safe,term))
    pre = exit
    start = i+1
    k += 1
  }
  let tail = if dispatch {
    let at = ops.length()-1
    let arm = dispatch_if(funcs,table,ok,body,ops[at],specs,plan,0,locals)
    let entry = @basics.strip_comb(@kernel.concl(arm)).1.to_array()[3]
    let sign = segment(f.scope+"_"+f.name+"_sign",body,pre,ops[start:at].to_owned(),entry,rws=call_rules())
    steps.push((sign,@logic.term_of_bound(ok,sign)))
    arm
  } else if start < ops.length() {
    let post = @logic.triple_l_terms(@kernel.concl(@bool.spec_all(body))).2
    let suffix = segment(f.scope+"_"+f.name+"_result",body,pre,ops[start:].to_owned(),post,
      vcs=plan.arms.map(a=>a.prepare),rws=call_rules())
    @logic.term_of_bound(ok,suffix)
  } else { steps.pop().unwrap().1 }
  prepend_bounds(ok,steps,tail)
}

///|
pub fn call_rules() -> Array[@kernel.Thm] raise {
  borrow_rules()+star_rules()+[
    thm("pts_nil"),thm("star_emp_l"),@lists.thm("LENGTH"),
    thm("zempty_address"),arith("0 < 2147483648"),@words.thm("WORD_ADD_0"),
  ]
}
