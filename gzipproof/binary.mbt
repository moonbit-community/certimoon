///|
fn functions() -> Array[FunctionSpec] raise {
  let specs = framing_specs()+[string_spec(),fold_spec("fold"),crc_spec(),trailer_spec(),
    @inflateproof.length_spec(),@inflateproof.range_spec(),range_spec(),consumed_spec(),first_spec("inflate_member"),first_spec("single"),
    concat_spec("concat"),concat_spec("inflate")]
  let funcs = specs.map(attach)
  funcs.sort_by_key(f=>f.ordinal)
  funcs
}

///|
fn link_module(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm],bodies : Array[@kernel.Term]) -> @kernel.Thm raise {
  let loops : Map[String,Fragment] = Map([])
  let get = (name : String)=>funcs[role(name).ordinal]
  let many = prove_sequence(get("concat"),specs)
  let (entry,iteration) = sequence_cuts(funcs,specs,many)
  let priced : Map[String,(@kernel.Thm,@kernel.Thm) -> @kernel.Thm raise] = Map([])
  priced["concat"] = (table,ok)=>{
    let first = price(funcs,specs,many.begin,entry,table,ok)
    let step = price(funcs,specs,many.iter.step,iteration,table,ok)
    let walk = loop_cost(many.iter,step,ok)
    let end = @equal.conv_rule(@inflateproof.beta(),@bool.spec_all(many.end))
    let finish = @logic.term_of_bound(ok,end)
    let tail = @logic.term_seq(ok,many.iter.safe,walk,finish)
    @logic.term_seq(ok,@bool.spec_all(many.begin),first,tail)
  }
  let call = (f : FunctionSpec,safe : @kernel.Thm) => {
    let spans = if f.name == "range" { range_cuts(funcs,specs,safe) } else {
      forwarding_cuts(funcs,specs,f,safe)
    }
    priced[f.name] = (table,ok)=>{
      let term = price(funcs,specs,safe,spans,table,ok)
      if f.name=="crc" { crc_cost(term) } else { term }
    }
    safe
  }
  let leaf = (f : FunctionSpec,pair : (@kernel.Thm,Fragment))=>{
    loops[f.name] = pair.1
    pair.0
  }
  let proved : Map[String,@kernel.Thm] = Map([])
  for f in funcs {
    if f.name=="raw" { continue }
    proved[f.name] = match f.name {
      "length" | "consumed" => sym_prove("gzip_"+f.name+"_body",f.body(),[],[],kind="lemma")
      "gate" | "fixed" | "count" | "check" => prove_header(f)
      "string" => leaf(f,@inflateproof.prove_leaf(f,prove_scan(f)))
      "trailer" => prove_trailer(f)
      "fold" => leaf(f,prove_fold(f))
      "crc" => call(f,prove_crc(f,specs,role("fold").ordinal))
      "range" => call(f,prove_range(f,specs))
      "single" => call(f,prove_first(f,specs))
      "concat" => many.body
      "inflate" | "inflate_member" => call(f,prove_wrapper(funcs,specs,f.name))
      _ => raise Failure("unknown gzip function")
    }
  }
  section("Shared DEFLATE proof with a private destination suffix")
  let f = get("raw")
  let raw = @inflateproof.prove_raw(bodies[f.ordinal],framed=true,ranged=true)
  proved["raw"] = leaf(f,@inflateproof.prove_leaf(f,raw))
  section("Native function contracts and finite bounds")
  let safety = funcs.map(f=>proved[f.name])
  let table = @inflateproof.prove_module(funcs,safety)
  @inflateproof.module_bounds(funcs,bodies,safety,specs,table,
    gzip_manifest.bottom_up().map(f=>f.ordinal),loops,{calls:[],lengths:[],arms:[]},custom=priced)
  table
}
