///|
let nil_bytes = "(NIL : List[Word[8]])"

///|
fn initial(s : String) -> String {
  s.replace_all(old=prefix_bytes,new=nil_bytes).replace_all(old=start,new="0")
}

///|
let first = "spec_gzip_member_into(\{source},\{cap})"

///|
let first_status = "(if \{short} { word(4294967292) } else { gret(\{first}) } : Word[32])"

///|
fn first_spec(name : String) -> FunctionSpec {
  function_spec(name,public_vars,parameters,0,image(remaining,remaining,before_work,frame),
    first_status,initial(range_post),requires=constraints(remaining),ensures=initial(active_fits))
}

///|
fn first_call() -> (Int,Array[String]) raise {
  (role("range").ordinal,[inst]+public_vars.map(v=>"(\{typed(v)})")+
    [nil_bytes,"0","true","(fp : \{rty})"])
}

///|
fn first_rules() -> Array[@kernel.Thm] raise {
  @inflateproof.call_rules()+[@lists.thm("APPEND"),@arith.thm("LE_0"),thm("spec_gzip_member_into")]
}

///|
fn prove_first(f : FunctionSpec,specs : Array[@kernel.Thm]) -> @kernel.Thm raise {
  sym_prove("gzip_single_body",f.body(),[],[],specs~,calls=[first_call()],rws=first_rules(),kind="lemma")
}

///|
fn consumed_spec() -> FunctionSpec {
  let mem = stars([cell("work",0,"n")],frame)
  function_spec("consumed",["work","n","zfact"],["work"],0,mem,"n",mem,requires="zfact",ensures="zfact")
}

///|
let concat_vars : Array[String] = ["src","dst","work","nw","input","dict","x","y","t","tab"]

///|
let entry_work : String = before_work.replace_all(old="m0",new="x").replace_all(old="m1",new="y")

///|
let concat_req : String = constraints(original)

///|
let concat_pre : String = image(original,original,entry_work,frame)

///|
let iter_vars : Array[String] = ["origin : Num","prefix : "+bs,"buf : "+bs,"m0 : Word[32]","m1 : Word[32]","fuel : Num"]

///|
let iter_exists : String = iter_vars.map(v=>"∃ \{v}, ").join("")

///|
let success_claim = "(\{whole} == Ok(\{actual},\{source_len}) && \{publication} && \{consumed} == \{source_len})"

///|
let iter_claim = "(\{path} && \{start} <= \{source_len} && \{active_fits} && (\{negative} || \{success_claim}))"

///|
fn last_member(fr : String) -> String {
  "((h0 : \{heap}) => \{iter_exists}\{iter_claim} && \{image(full,range_dst,after_work,fr)}(h0))"
}

///|
fn concat_spec(name : String) -> FunctionSpec {
  function_spec(name,concat_vars,parameters,if name=="concat" { 4 } else { 0 },
    concat_pre,total_status,last_member(frame),requires=concat_req)
}

///|
fn prove_wrapper(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm],name : String) -> @kernel.Thm raise {
  if name=="inflate_member" { return @inflateproof.prove_export(funcs,specs,name~,target="single") }
  let f = funcs[role(name).ordinal]
  sym_prove("gzip_inflate_body",f.body(),[],[
    seq([exs(normal_fields),arw([])]),
    seq([exs(normal_fields),@tactics.undisch_then(tm(path),t=>@tactics.mp_tac(t)),
      @tactics.undisch_then(tm(active_fits),t=>@tactics.mp_tac(t)),take_star(),arw([]),strip(),arw([])]),
  ],specs~,calls=[(role("concat").ordinal,[inst]+f.terms())],kind="lemma")
}
