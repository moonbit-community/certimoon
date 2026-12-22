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
  body : @kernel.Thm,
  label : String,
  ops : Array[@kernel.Term],
  calls : Array[(Int,Array[String])],
  locals : (Int) -> Array[String],
  below : (Int) -> Array[String],
  conditions : Array[Array[@tactics.Tactic]],
  afters : Map[Int,String],
  rules~ : Array[@kernel.Thm] = @inflateproof.call_rules(),
) -> Array[Cut] raise {
  let a = @basics.strip_comb(@kernel.concl(@bool.spec_all(body))).1.to_array()
  let mut p = a[5]
  let mut pos = 0
  let mut k = 0
  let result = []
  let span = (until : Int,target : @kernel.Term,from : @kernel.Term,ix : Int) => {
    let safe = @inflateproof.segment("gzip_"+label+"_cut_\{ix}",body,from,
      ops[pos:until].to_owned(),target,rws=rules,vcs=conditions[ix],
      afters=if afters.get(ix) is Some(q) { [q] } else { [] })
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
  if pos < ops.length() { span(ops.length(),a[7],p,k) }
  result
}

///|
fn price(
  funcs : Array[FunctionSpec],
  specs : Array[@kernel.Thm],
  body : @kernel.Thm,
  steps : Array[Cut],
  table : @kernel.Thm,
  ok : @kernel.Thm,
) -> @kernel.Thm raise {
  let pairs = steps.map(cut=>match cut.call {
    None => (cut.safe,@logic.term_of_bound(ok,cut.safe))
    Some((call,lc,stack)) => @inflateproof.bounded_call(funcs,table,body,specs,call,lc,prefix=stack)
  })
  let tail = pairs.pop().unwrap().1
  @inflateproof.prepend_bounds(ok,pairs,tail)
}

///|
fn range_cuts(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm],body : @kernel.Thm) -> Array[Cut] raise {
  let vc = range_vcs()+raw_conditions()
  let j = joins()
  let v = (start : Int,n : Int)=>vc[start:start+n].to_owned()
  cuts(funcs,specs,body,"range",@basics.dest_list(@wasm.code_of_wat(role("range").wat)).to_array(),
    range_calls(),regs,range_stack,
    [[],[],[],[],[],v(0,2),v(2,2),v(4,2),v(6,2),v(8,1),v(9,1),v(10,3),v(13,3),v(16,1)],
    {5:j[0],6:j[1],7:j[2],8:j[3],11:j[4],12:j[5]})
}

///|
fn sequence_cuts(
  funcs : Array[FunctionSpec],specs : Array[@kernel.Thm],sequence : Sequence,
) -> (Array[Cut],Array[Cut]) raise {
  let (start,body,_) = split_loop(@wasm.code_of_wat(role("concat").wat))
  let initial = load_length(0,original,concat_req)
  let initial = (initial.0,initial.1.map(x=>x.replace_all(old="m0",new="x").replace_all(old="m1",new="y")))
  let first = cuts(funcs,specs,sequence.begin,"enter",start,[initial],
    _=>parameters+Array::make(4,"word(0)"),_=>[],[[],[init_tac()]],{})
  let vc = loop_conditions()
  let locs = (k : Int)=>{
    let r = loop_regs.copy()
    if k==1 { r[6] = range_result }
    r
  }
  let iter = cuts(funcs,specs,sequence.iter.step,"walk",@basics.dest_list(body).to_array(),
    [run_call(),read_call()],locs,_=>[],[[],vc[:3].to_owned(),vc[3:].to_owned()],{1:after_call})
  (first,iter)
}

///|
fn forwarding_cuts(
  funcs : Array[FunctionSpec],specs : Array[@kernel.Thm],f : FunctionSpec,body : @kernel.Thm,
) -> Array[Cut] raise {
  let simple = @inflateproof.call_rules()
  let (call,vc,rules) = match f.name {
    "single" => (first_call(),[],first_rules())
    "crc" => (fold_call(role("fold").ordinal),[crc_pre()],[])
    _ => {
      let target = if f.name=="inflate" { "concat" } else { "single" }
      ((role(target).ordinal,[inst]+f.terms()),[],simple)
    }
  }
  cuts(funcs,specs,body,f.name,@basics.dest_list(@wasm.code_of_wat(role(f.name).wat)).to_array(),
    [call],_=>f.params,_=>[],[vc],{},rules~)
}
