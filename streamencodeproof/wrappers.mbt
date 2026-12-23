// Parametric forwarding triples. For every input/output resource and
// return word, the entry call has exactly the arguments of the export.
// The raw-pointer bridge additionally passes its result through index 7.

///|
fn forwarding() -> Unit raise {
  let env = "∀ fs : List[Cl], ∀ tabs : List[(Tab_t,List[V_ref])], ∀ inst : Inst, "
  let fp = @logic.fprop
  let assertion = (params : Array[String],r : String)=>{
    "((args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    "args == \{values(params)} && \{r}(gs,ms,h))"
  }
  for (tag,n,index) in [("init",5,29),("step",9,26),("block_raw",9,31)] {
    let raw = tag=="block_raw"
    let fields = Array::makei(n,i=>"v"+i.to_string())
    let bind = (fields+["rc"]).map(v=>v+" : Word[32]")+["before : "+rty,"after : "+rty]
    let vars = bind.map(v=>"∀ \{v}, ").join("")
    let params = bind.map(v=>"(\{v})")
    let p = assertion(fields,"before")
    let q = assertion(["rc"],"after")
    let g = "se_"+tag+"_spec"
    let pred = g+"((inst : Inst),"+params.join(",")+")"
    let scope = g+"((inst : Inst),"+params.join(",")+",(a : Num),(P : \{fp}),(Q : \{fp}))"
    let main = "a == sfunc_ind(inst,\{index}) && P == \{p} && Q == \{q}"
    let extra = if raw {" || (a == sfunc_ind(inst,7) && P == \{q} && Q == \{q})"} else {""}
    def(g,"\{scope} == ((\{main})\{extra})")
    let specs = []
    let calls = []
    for i in 0..<(if raw {2} else {1}) {
      let id = if i==0 {index} else {7}
      let entry = if i==0 {p} else {q}
      let goal = "∀ inst : Inst, "+vars+"\{pred}(sfunc_ind(inst,\{id}),\{entry},\{q})"
      specs.push(lemma(g+i.to_string(),goal,rw([thm(g)])))
      calls.push((i,["(inst : Inst)"]+params))
    }
    let pre = @logic.body_pre(p,"args","NIL")
    let post = @logic.body_post(q)
    let goal = env+vars+"∀ args : List[Value], sl_triple_g(\{pred},fs,tabs,inst,\{post},\{pre},\{code(tag)},\{post},[\{post}])"
    ignore(@logic.sym_prove("se_"+tag+"_forward",goal,[],[],specs~,calls~,kind="theorem"))
  }
}
