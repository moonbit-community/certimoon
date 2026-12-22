// Keep the executable code and the numeric bound intact when changing
// only the syntactic presentation of a cut's entry assertion.

///|
fn Fragment::entry_as(f : Fragment, exact : String) -> Fragment raise {
  let before = @logic.triple_l_terms(@kernel.concl(f.safe)).0
  let eq = @tactics.prove(@basics.mk_eq(before,tm(exact)),
    rw([@class.thm("FUN_EQ_THM"),thm("st"),@class.taut(tm("((a && b) && c) == (a && (b && c))"))]))
  let under = @equal.rator_conv(@equal.rator_conv(@equal.rand_conv(_=>eq)))
  {
    safe: @equal.conv_rule(@equal.rator_conv(under),f.safe),
    term: @equal.conv_rule(under,f.term),
  }
}

///|
/// Close a void block whose fallthrough and branch target coincide.
/// For an empty operand stack the length restriction is redundant.
fn Fragment::block0(f : Fragment) -> Fragment raise {
  let a = @basics.strip_comb(@kernel.concl(f.safe)).1.to_array()
  let stack = @basics.strip_comb(a[5]).1.to_array()
  let rest = @kernel.rand(a[8])
  let ty = tm("(NONE : Option[Valtype])")
  let rule = @bool.ispecl(@list.List(a[:5].to_owned()+stack+[ty,a[6],a[7],rest]),thm("sl_block_st_g"))
  let l = @lists.thm
  let normalize = @simp.rewrite_rule(ths([l("APPEND"),l("LENGTH"),l("LENGTH_EQ_NIL"),
    thm("tbv_results"),@class.taut(tm("(a && a && b) == (a && b)"))]))
  let safe = @bool.mp(normalize(@equal.conv_rule(beta(),rule)),normalize(f.safe))
  let term = @logic.block_term(ok_specs(),@logic.total_g(f.safe,f.term),stack[0],ty)
  {safe,term}
}

///|
/// Carry the same entailment into both safety and termination. Reducing
/// beta redexes here must leave the program and its cost unchanged.
fn Fragment::pre(f : Fragment,p : @kernel.Term,tac : @tactics.Tactic,assuming? : @kernel.Term) -> Fragment raise {
  let a = @basics.strip_comb(@kernel.concl(f.safe)).1.to_array()
  let args = a[:6].to_owned()+[p]+a[6:].to_owned()
  let rule = @bool.ispecl(@list.List(args),thm("sl_pre_g"))
  let term = @bool.ispecl(@list.List(a[1:4].to_owned()+[a[5],p,a[6],@kernel.rand(@kernel.concl(f.term))]),thm("sl_term_pre"))
  let need = @basics.dest_conj(@basics.dest_imp(@kernel.concl(rule)).0).0
  let proof = seq([@tactics.conv_tac(beta()),tac,@logic.show_goal("entailment")])
  let point = match assuming {
    None => @tactics.prove(need,proof)
    Some(c) => @bool.undisch(@tactics.prove(@bool.mk_imp(c,need),seq([@tactics.disch_tac,proof])))
  }
  {safe:@bool.mp(rule,@bool.conj(point,f.safe)),term:@bool.mp(term,@bool.conj(point,f.term))}
}

///|
fn Fragment::subst(f : Fragment, pairs : Array[(String,String)]) -> Fragment raise {
  let sub = @list.List(pairs.map(p=>(tm(p.1),tm(p.0))))
  let inst = (th : @kernel.Thm)=>@equal.conv_rule(beta(),@kernel.inst_rule(sub,th))
  {safe:inst(f.safe),term:inst(f.term)}
}

///|
/// A local or scratch value is no longer live if it occurs only in the
/// precondition. The cost must also be independent of the hidden value.
fn Fragment::hide(f : Fragment, vars : Array[String]) -> Fragment raise {
  let mut proof = f
  for v in vars.rev() {
    let x = tm("(\{v})")
    let a = @basics.strip_comb(@kernel.concl(proof.safe)).1.to_array()
    let q = @kernel.mk_abs(x,a[5])
    let tag = if v.has_suffix("Num") {"num"} else if v.has_suffix(word_list) {"words"} else if v.has_suffix(token_list) {"tokens"} else if v.has_suffix(bs) {"bytes"} else if v.has_suffix("Bool") {"bool"} else if v.has_suffix(fast_fields_ty) {"fields"} else {"word"}
    let rule = @bool.ispecl(@list.List(a[:5].to_owned()+[q]+a[6:].to_owned()),thm("sl_ex_g"))
    let term = @bool.ispecl(@list.List(a[1:4].to_owned()+[q,a[6],@kernel.rand(@kernel.concl(proof.term))]),thm("enc_term_ex_"+tag))
    proof = {
      safe:@bool.mp(@equal.beta_rule(rule),@bool.gen(x,proof.safe)),
      term:@bool.mp(@equal.beta_rule(term),@bool.gen(x,proof.term)),
    }
  }
  proof
}


///|
/// Both branch proofs use the same labels and postcondition. Keep the
/// test as a hypothesis until the corresponding block has been closed.
fn guarded_if(
  yes : Fragment,no : Fragment,exact : String,test_ : String,
  nz : @tactics.Tactic,z : @tactics.Tactic,
) -> Fragment raise {
  let p = tm(exact)
  let c = tm(as_word(test_))
  let pos = tm("!(\{as_word(test_)} == word(0))")
  let neg = tm("\{as_word(test_)} == word(0)")
  let y = yes.pre(p,nz,assuming=pos).block0()
  let n = no.pre(p,z,assuming=neg).block0()
  let a = @basics.strip_comb(@kernel.concl(y.safe)).1.to_array()
  let branch = (f : Fragment)=>@kernel.rand(@basics.dest_list(@logic.triple_l_terms(@kernel.concl(f.safe)).1).to_array()[0])
  let block = @basics.dest_list(a[6]).to_array()[0]
  let parts = @basics.strip_comb(p).1.to_array()+[c,@kernel.rand(@kernel.rator(block)),branch(y),branch(n)]
  let rule = @bool.ispecl(@list.List(a[:5].to_owned()+parts+a[7:].to_owned()),thm("sl_if_st_g"))
  let join = (u : @kernel.Thm,v : @kernel.Thm)=>@bool.conj(@bool.disch(pos,u),@bool.disch(neg,v))
  let safe = @bool.mp(rule,join(y.safe,n.safe))
  let term = @logic.if_term(@bool.disch(pos,y.term),@bool.disch(neg,n.term))
  {safe,term}
}

///|
fn Fragment::skip(f : Fragment) -> Fragment raise {
  let a = @basics.strip_comb(@kernel.concl(f.safe)).1.to_array()
  let safe = @bool.ispecl(@list.List(a[:5].to_owned()+a[7:].to_owned()),thm("sl_nil_g"))
  {safe,term:@logic.term_of_bound(ok_specs(),safe)}
}

///|
/// Weaken the fallthrough assertion without weakening the branch labels.
fn Fragment::post(f : Fragment,q : String,tac : @tactics.Tactic) -> Fragment raise {
  let a = @basics.strip_comb(@kernel.concl(f.safe)).1.to_array()
  let args = a[:6].to_owned()+[a[5],a[6],a[7],tm(q),a[8],a[8]]
  let rule = @bool.ispecl(@list.List(args),thm("sl_conseq_g"))
  let need = @basics.dest_imp(@kernel.concl(rule)).0
  let prove = @tactics.prove(need,seq([
    @tactics.thenl(@tactics.conj_tac,@list.List([seq([gen(),@tactics.disch_tac,@tactics.first_assum(t=>@tactics.accept_tac(t))]),@tactics.all_tac])),
    @tactics.thenl(@tactics.conj_tac,@list.List([@tactics.accept_tac(f.safe),@tactics.all_tac])),
    @tactics.thenl(@tactics.conj_tac,@list.List([seq([@tactics.conv_tac(beta()),tac]),seq([rw([]),strip(),arw([])])])),
    @logic.show_goal("fallthrough")]))
  {safe:@bool.mp(rule,prove),term:f.term}
}

///|
fn Fragment::as_state(f : Fragment) -> Fragment raise {
  let (vars,body) = @basics.strip_abs(@logic.triple_l_terms(@kernel.concl(f.safe)).0)
  let (v,r) = @basics.dest_conj(body)
  let (l,assertion) = @basics.dest_conj(r)
  let mut q = assertion
  for x in vars.to_array()[2:].to_owned().rev() { q = @kernel.mk_abs(x,q) }
  let p = @basics.list_mk_icomb("st",@list.List([@equal.rhs(v),@equal.rhs(l),q]))
  f.pre(p,rw([thm("st")]))
}

///|
/// Instantiate the branch label straight from the block rule. This
/// also handles the stack-length constraint on a result-valued block.
fn Fragment::wrap_block(f : Fragment,ty : @kernel.Term) -> Fragment raise {
  let a = @basics.strip_comb(@kernel.concl(f.safe)).1.to_array()
  let stack = @basics.strip_comb(a[5]).1.to_array()
  let rule = @bool.ispecl(@list.List(a[:5].to_owned()+stack+[ty,a[6],a[7],a[8]]),thm("sl_block_st_g"))
  let norm = @simp.pure_rewrite_rule(ths([@lists.thm("APPEND")]))
  let premise = @basics.dest_imp(@kernel.concl(norm(@equal.conv_rule(beta(),rule)))).0
  let labels = @kernel.rand(premise)
  let safe = @bool.mp(norm(@equal.conv_rule(beta(),rule)),norm(@kernel.inst_rule(@list.List([(labels,a[8])]),f.safe)))
  let term = @logic.block_term(ok_specs(),@logic.total_g(f.safe,f.term),stack[0],ty)
  {safe,term}
}

///|
fn Fragment::if_one(f : Fragment,parts : Array[@kernel.Term]) -> Fragment raise {
  let a = @basics.strip_comb(@kernel.concl(f.safe)).1.to_array()
  let stack = @basics.strip_comb(a[5]).1.to_array()
  let test_ = stack+[tm(as_word("word(1)"))]+parts
  let nz = @tactics.prove(tm("!((word(1) : Word[32]) == word(0))"),@tactics.conv_tac(@words.word_reduce_conv))
  let reduce = @simp.rewrite_rule(ths([nz,@lists.thm("APPEND"),@arith.thm("MAX")]))
  let cond = @bool.ispecl(@list.List(a[:5].to_owned()+test_+[a[7],a[8]]),thm("sl_if_st_g"))
  let safe = @bool.mp(reduce(cond),reduce(f.safe))
  let inner = @kernel.rand(@kernel.rand(@kernel.concl(f.term)))
  let rule = @bool.ispecl(@list.List(a[1:4].to_owned()+test_+[inner,tm("0")]),thm("sl_term_if"))
  let term = @bool.mp(reduce(rule),reduce(f.term))
  {safe,term}
}

///|
/// The same extracted If may have different bounds on its two paths.
fn combine_cases(test_ : String,yes : Fragment,no : Fragment) -> Fragment raise {
  let c = tm(test_)
  let cases = @bool.spec(c,@class.thm("EXCLUDED_MIDDLE"))
  let safe = @bool.disj_cases(cases,yes.safe,no.safe)
  let left = @kernel.rand(@kernel.concl(yes.term))
  let right = @kernel.rand(@kernel.concl(no.term))
  let sum = @kernel.vsubst(@list.List([(left,tm("(a : Num)")),(right,tm("(b : Num)"))]),tm("(a : Num)+(b : Num)"))
  let widen = (t : @kernel.Thm)=>{
    let args = @basics.strip_comb(@kernel.concl(t)).1.to_array()
    let rule = @bool.ispecl(@list.List(args+[sum]),thm("enc_term_mono"))
    let le = @basics.dest_imp(@kernel.concl(rule)).0
    @bool.mp(@bool.mp(rule,@tactics.prove(le,@int.arith_tac)),t)
  }
  let bound = @bool.disj_cases(cases,widen(yes.term),widen(no.term))
  let term = @equal.conv_rule(@equal.rand_conv(@calc_num.num_reduce_conv),bound)
  {safe,term}
}

///|
fn only_registers(regs : Array[String]) -> Array[(String,String)] {
  let pairs = []
  for i,x in regs {
    if x != "v\{i}" { pairs.push((as_word("v\{i}"),as_word(x))) }
  }
  pairs
}

///|
fn Fragment::returns(f : Fragment,q : String,tac : @tactics.Tactic) -> Fragment raise {
  let a = @basics.strip_comb(@kernel.concl(f.safe)).1.to_array()
  let rule = @bool.ispecl(@list.List(a[:5].to_owned()+[tm(q)]+a[5:].to_owned()),thm("sl_conseq_ret_g"))
  let need = @basics.dest_conj(@basics.dest_imp(@kernel.concl(rule)).0).0
  let proof = @tactics.prove(need,seq([@tactics.conv_tac(beta()),tac,@logic.show_goal("return assertion")]))
  {safe:@equal.conv_rule(beta(),@bool.mp(rule,@bool.conj(proof,f.safe))),term:f.term}
}

///|
fn Fragment::finish_return(f : Fragment,tac : @tactics.Tactic) -> Fragment raise {
  let a = @basics.strip_comb(@kernel.concl(f.safe)).1.to_array()
  let safe = @bool.ispecl(@list.List(a[:5].to_owned()+[a[8]]),thm("sl_return_g"))
  let end_ : Fragment = {safe,term:@logic.term_of_bound(ok_specs(),safe)}
  f.then_(end_.pre(a[7],seq([strip(),exs(["(NIL : List[Value])","(vs : List[Value])"]),rw([@lists.thm("APPEND")]),tac])))
}
