///|
/// A cut in the extracted body. Keep the same module, return assertion
/// and labels as its safety proof, including the early error returns.
fn segment(
  name : String,
  body : @kernel.Term,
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
  let (vars, triple) = @basics.strip_forall(body)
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
      rules=store_rules, specs~, calls~,afters~,
      rws~,
      kind="lemma",
    ),
  )
}

///|
/// At each cut only normal completion reaches the remainder. For a
/// return the safety proof for the prefix already handles the exit.
fn prepend_bounds(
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
fn module_bounds(
  funcs : Array[FunctionSpec],
  safety : Array[@kernel.Thm],
  specs : Array[@kernel.Thm],
  module_th : @kernel.Thm,
  order : Array[Int],
  loops : Map[String,Fragment],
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
    let term = if !loops.contains(f.name) && !custom.contains(f.name) {
      @logic.term_of_bound(ok, safe)
    } else {
      let raw = if loops.get(f.name) is Some(proof) {
        @bool.prove_hyp(ok, proof.term)
      } else {
        custom[f.name](table,ok) catch {
          e => raise Failure("bounding "+f.name+": "+e.to_string())
        }
      }
      // sl_term has the body as its penultimate argument. Fold just
      // that occurrence, avoiding a rewrite net over the full Wasm AST.
      let code = @equal.sym(thm(f.code()))
      @equal.conv_rule(@equal.rator_conv(@equal.rand_conv(_ => code)), raw)
    }
    let total = @bool.gen(
      tm("(args : List[Value])"),
      @logic.total_g(safe, term) catch { e => raise Failure("totality of "+f.name+": "+e.to_string()) },
    )
    let call = @logic.call_term(
      ok,
      @bool.spec_all(specs[i]),
      ns[role(f.native_name()).ordinal],
      total,
      vs,
      lc,
      tm("(\{f.zeros()} : List[Value])"),
      zeros_tac(),
      arity_tac(),
    ) catch { e => raise Failure("call to "+f.name+": "+e.to_string()) }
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
fn bounded_call(
  funcs : Array[FunctionSpec],
  table : @kernel.Thm,
  body : @kernel.Term,
  specs : Array[@kernel.Thm],
  call : (Int32, Array[String]),
  locals : Array[String],
  prefix~ : Array[String] = [],
) -> (@kernel.Thm, @kernel.Thm) raise {
  let a = @basics.strip_comb(@basics.strip_forall(body).1).1.to_array()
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



// A call cut is proved using the callee's contract. When the module
// equations are available, compose the same cuts with their numeric costs.

///|
priv struct Cut {
  safe : @kernel.Thm
  call : ((Int,Array[String]),Array[String],Array[String])?
}

///|
fn cuts(
  funcs : Array[FunctionSpec],
  specs : Array[@kernel.Thm],
  body : @kernel.Term,
  label : String,
  ops : Array[@kernel.Term],
  calls : Array[(Int,Array[String])],
  locals : (Int) -> Array[String],
  below : (Int) -> Array[String],
  conditions : Array[Array[@tactics.Tactic]],
  afters : Map[Int,Array[String]],
  rules~ : Array[@kernel.Thm] = call_rules(),
) -> Array[Cut] raise {
  let a = @basics.strip_comb(@basics.strip_forall(body).1).1.to_array()
  let mut p = a[5]
  let mut pos = 0
  let mut k = 0
  let result = []
  let span = (until : Int,target : @kernel.Term,from : @kernel.Term,ix : Int) => {
    let safe = segment("enc_"+label+"_cut_\{ix}",body,from,
      ops[pos:until].to_owned(),target,rws=rules,vcs=conditions[ix],
      afters=if afters.get(ix) is Some(q) { q } else { [] })
    result.push(Cut::{safe,call:None})
  }
  for j,op in ops {
    if @logic.head_name(op) != "Call" { continue }
    let (index,args) = calls[k]
    let f = funcs[index]
    assert_true(@basics.aconv(@kernel.rand(op),tm(f.index.to_string())))
    let locs = locals(k)
    let held = below(k)
    let spec = specialize(specs[index],args)
    let pq = @basics.strip_comb(@kernel.concl(spec)).1.to_array()
    let rule = @bool.ispecl(@list.List(a[:5].to_owned()+[
      tm(f.index.to_string()),pq[2],pq[3],tm("(\{values(held)} : List[Value])"),tm(values(locs)),a[8]]),
      thm("sl_call_g"))
    let safe = @bool.mp(rule,spec)
    let (entry,_,exit,_) = @logic.triple_l_terms(@kernel.concl(safe))
    span(j,entry,p,k)
    result.push({safe,call:Some((calls[k],locs,held))})
    pos = j+1
    p = exit
    k += 1
  }
  assert_eq(k,calls.length())
  if pos < ops.length() || conditions.length() > k { span(ops.length(),a[7],p,k) }
  result
}

///|
fn price(
  funcs : Array[FunctionSpec],
  specs : Array[@kernel.Thm],
  body : @kernel.Term,
  steps : Array[Cut],
  table : @kernel.Thm,
  ok : @kernel.Thm,
  rest? : @kernel.Thm,
) -> @kernel.Thm raise {
  let pairs = steps.map(cut=>match cut.call {
    None => (cut.safe,@logic.term_of_bound(ok,cut.safe))
    Some((call,lc,stack)) => bounded_call(funcs,table,body,specs,call,lc,prefix=stack)
  })
  let tail = match rest {Some(term)=>term; None=>pairs.pop().unwrap().1}
  prepend_bounds(ok,pairs,tail)
}

///|
fn call_rules() -> Array[@kernel.Thm] raise {
  borrow_rules()+star_rules()+[thm("pts_nil"),thm("star_emp_l"),@lists.thm("LENGTH"),thm("zempty_address"),arith("0 < 2147483648"),@words.thm("WORD_ADD_0"),@class.thm("ETA_AX")]
}

///|
fn compose(a : @kernel.Thm,b : @kernel.Thm) -> @kernel.Thm raise {
  let th = @drule.match_mp(thm("sl_seq_g"))(@bool.conj(a,b))
  @equal.conv_rule(@equal.rator_conv(@equal.rator_conv(@equal.rand_conv(
    @simp.pure_rewrite_conv(ths([@lists.thm("APPEND")]))))),th)
}

///|
fn chain(body : @kernel.Term,steps : Array[Cut]) -> @kernel.Thm raise {
  let open_ = (t : @kernel.Thm)=>@equal.conv_rule(beta(),t)
  let mut proof = open_(steps[0].safe)
  for i=1;i<steps.length();i=i+1 {
    proof = compose(proof,open_(steps[i].safe))
  }
  @bool.genl(@basics.strip_forall(body).0,proof)
}
