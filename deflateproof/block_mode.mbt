// The outer dispatcher and the common writer have a mode-2 guard.
// At known modes 0 and 1 only the empty arm is reachable. Bound the
// conditional by the cost of that arm, even when the other arm calls out.

///|
fn skip_standard(name : String,ops : Array[@kernel.Term],n : Int,m : String) -> Fragment raise {
  let lc = Array::makei(n,i=>"v\{i}")
  lc[6] = m
  let vars = "∀ rp : \{sassn}, "+fast_regs(lc)
  let state = "st(NIL,\{values(lc)},(fp : \{rty}))"
  let pushed = "st(\{values([zero])},\{values(lc)},(fp : \{rty}))"
  let parts = @basics.strip_comb(ops[3]).1.to_array()
  let nop = @basics.list_mk_icomb("Block",@list.List([parts[0],parts[2]]))
  let empty = fragment(name+"_empty",vars,"rp",state,[nop],state,"labs",[])
  let a = @basics.strip_comb(@kernel.concl(empty.safe)).1.to_array()
  let guard_args = @basics.strip_comb(a[5]).1.to_array()+[tm(as_word(zero))]+parts
  let simpl = @simp.rewrite_rule(ths([@lists.thm("APPEND")]))
  let cond = @bool.ispecl(@list.List(a[:5].to_owned()+guard_args+[a[5],a[8]]),thm("sl_if_st_g"))
  let safe = @bool.mp(simpl(cond),empty.safe)
  let rule = @bool.ispecl(@list.List(a[1:4].to_owned()+guard_args+[tm("0"),tm("0")]),thm("sl_term_if"))
  let term = @bool.mp(@equal.conv_rule(@calc_num.num_reduce_conv,simpl(rule)),empty.term)
  let guard_ = fragment(name+"_test",vars,"rp",state,ops[:3].to_owned(),pushed,"labs",
    [seq([rw([@wasm.thm("wasm_bool")]),@tactics.conv_tac(@words.word_reduce_conv),arw([])])])
  guard_.then_({safe,term})
}

///|
fn Fragment::if_zero(f : Fragment,parts : Array[@kernel.Term]) -> Fragment raise {
  let a = @basics.strip_comb(@kernel.concl(f.safe)).1.to_array()
  let stack = @basics.strip_comb(a[5]).1.to_array()
  let test_ = stack+[tm(as_word(zero))]+parts
  let reduce = @simp.rewrite_rule(ths([@lists.thm("APPEND"),@arith.thm("MAX")]))
  let cond = @bool.ispecl(@list.List(a[:5].to_owned()+test_+[a[7],a[8]]),thm("sl_if_st_g"))
  let safe = @bool.mp(reduce(cond),reduce(f.safe))
  let inner = @kernel.rand(@kernel.rand(@kernel.concl(f.term)))
  let rule = @bool.ispecl(@list.List(a[1:4].to_owned()+test_+[tm("0"),inner]),thm("sl_term_if"))
  let term = @bool.mp(reduce(rule),reduce(f.term))
  {safe,term}
}

///|
fn forward_block(f : FunctionSpec,funcs : Array[FunctionSpec],specs : Array[@kernel.Thm]) -> BoundBody raise {
  let target = if f.name=="encode_block" {"basic_block"} else {"fast_basic_block"}
  let ops = @basics.dest_list(@wasm.code_of_wat(role("encode_block").wat)).to_array()
  let body = tm(f.body())
  let (vs,goal) = @basics.strip_forall(body)
  let a = @basics.strip_comb(goal).1.to_array()
  let lc = f.params+[zero,zero]
  let q = body_post("(\{f.post})")
  let pre = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{f.pre})(\{values(f.params)},gs,ms,h)"
  let check = skip_standard(f.name+"_guard",ops,11,lc[6]).subst(only_registers(lc)+[
    ("(fp : \{rty})",pre),("(rp : \{sassn})",q),("(labs : List[\{sassn}])","[\{q}]"),
  ]).pre(a[5],seq([rw([thm("st")]),strip(),arw([@lists.thm("APPEND")])]))
    .subst([("(G : \{@logic.specs_ty})","\{f.scope}_spec(\{inst})")])
  a[5] = @logic.triple_l_terms(@kernel.concl(check.safe)).2
  let tail = @bool.list_mk_forall(vs,@basics.list_mk_icomb("sl_triple_g",@list.List(a)))
  let call = (pick(funcs,target).ordinal,[inst]+f.terms())
  let done = if f.name=="encode_block" { [] } else {
    [seq([exs([fast_ts,workspace_tape,fast_slots,packet_next,packet_y,packet_s]),arw([])])]
  }
  let steps = cuts(funcs,specs,tail,f.name+"_forward",ops[4:].to_owned(),[call],_=>lc,_=>[],[[],done],{})
  let safe = link_body(f,compose(check.safe,@bool.spec_all(chain(tail,steps))))
  let bound = (table : @kernel.Thm,ok : @kernel.Thm) => {
    let rest = price(funcs,specs,tail,steps,table,ok)
    let proof = @logic.term_seq(ok,check.safe,@bool.prove_hyp(ok,check.term),rest)
    // Restore the unreduced body precondition used by the native call rule.
    let xs = @basics.strip_comb(@kernel.concl(proof)).1.to_array()
    xs[3] = @basics.strip_comb(@kernel.concl(@bool.spec_all(safe))).1.to_array()[5]
    let exact = @basics.list_mk_icomb("sl_term",@list.List(xs))
    @kernel.eq_mp(@equal.sym(beta()(exact)),@equal.conv_rule(beta(),proof))
  }
  {safe,bound}
}
