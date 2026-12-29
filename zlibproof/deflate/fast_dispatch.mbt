// Only the branch that passes every gate borrows private workspace.
// Short buffers and invalid modes use the original dispatch contract.

///|
fn Format::active_guard(f : Format) -> String {
  "\{f.active_valid()} && !(\{short_work}) && !(\{cap} < \{f.hsize})"
}

///|
fn Format::fast_open(f : Format) -> String {
  stars(f.active_private(true)+[output(f.head)]+controls(committed("0",f.hsize))+unchanged,frame)
}

///|
fn Format::fast_remaining(f : Format) -> String {
  let keep = if f.gzip {table_mem} else {"(if \{has} == word(0) { \{table_mem} } else { emp })"}
  stars([keep]+headers,frame)
}

///|
fn Format::fast_checks(f : Format,first : Int,mode_ : Bool) -> Array[@tactics.Tactic] raise {
  let gate = (k : Int)=>{
    let n = if k==8192 {table_len} else {nw}
    let tst = seq([get_fact("enc_lt_\{k}",[n]),@tactics.pop_assum(t=>both([t,thm("zand_bool")])),
      @tactics.try_tac(@tactics.conv_tac(@words.word_reduce_conv)),@logic.split_conjs()])
    [seq([tst,@int.asm_arith_tac])]
  }
  let no = seq([both([thm("zand_bool"),thm("wasm_bool_zero")]),
    @tactics.rule_assum_tac(t=>@equal.conv_rule(@words.word_reduce_conv,t)),both([]),@tactics.first_assum(t=>@tactics.contr_tac(t))])
  if !mode_ {return gate(first)}
  let initial = gate(first)+[no]
  if f.standard {initial+[no]+gate(360512)} else {initial+gate(196672)+[no]}
}

///|
priv struct ActiveCuts {
  entry : FunctionSpec
  body : @kernel.Term
  prefix_ : Array[Cut]
  tail : Array[@kernel.Term]
  locals : Array[String]
}

///|
fn Format::active_calls(f : Format,funcs : Array[FunctionSpec],specs : Array[@kernel.Thm]) -> ActiveCuts raise {
  let entry = pick(funcs,f.active_name()+"_entry")
  let calls = []
  let locals = []
  let below = []
  let joins : Map[Int,Array[String]] = Map([])
  let vcs = []
  let lc = entry.params+Array::make(f.locals,zero)
  let base = f.args.length()
  let push = (name : String,args : Array[String],stack : Array[String],after : Array[String],proof : Array[@tactics.Tactic]) => {
    let index = pick(funcs,name).ordinal
    if !after.is_empty() { joins[calls.length()] = after }
    calls.push((index,[inst]+args))
    locals.push(lc.copy())
    below.push(stack)
    vcs.push(proof)
  }
  let valid = f.active_valid()
  let space = f.active_private(true)
  let keep = stars(space,frame)
  let length = (i : Int)=>load_length(i,valid).map(t=>t.replace_all(old=frame,new=keep))
  push("length",length(2),[],[],[])
  lc[if f.raw {6} else if f.gzip {7} else {8}] = "word(\{nw})"
  let gate = join_state(lc,valid,stars(space,base_mem))
  if f.gzip {push("length",length(3),[],[gate],f.fast_checks(64,false))}
  push("length",length(1),[],[gate,gate,gate,gate],f.fast_checks(if f.gzip {8192} else {64},true))
  lc[if f.raw {7} else {base}] = "word(\{cap})"
  push("length",length(0),[],[],[])
  lc[if f.gzip {6} else if f.raw {8} else {9}] = "word(\{source_len})"
  let hdr = [dst,as_word("word(\{cap})"),as_word("word(\{f.hsize})")]
  if !f.gzip {
    push("length",length(3),[],[],[])
    lc[if f.raw {9} else {10}] = "word(\{table_len})"
    if !f.raw {
      let fp = region(stars([source_mem,output(nil),workspace(dirty)]+headers,keep))
      push("update",[as_word("word(1)"),tptr,as_word(zero),tptr,table_data,table_len,valid,fp],hdr,[],
        [seq([arw([thm("enc_zsize")]),@tactics.conv_tac(@words.word_reduce_conv),@class.cond_cases_tac,rw([]),@int.arith_tac])])
    }
  }
  let prefix_ = [src,as_word("word(\{source_len})"),dst,as_word("word(\{cap})")]
  push("header",[dst,buf,f.hsize,f.id,wp]+dirty.map(as_word)+[valid,region(stars(unchanged,keep))],
    if f.raw {prefix_} else {[]},[],[seq([have("!(\{short_work})",@int.asm_arith_tac),write_header(f)])])
  if !f.raw {lc[if f.gzip {8} else {11}] = "word(\{f.hsize})"}
  push(f.active_prefix()+"blocks",[src,source,dst,buf,f.head,f.hist,f.fast_seed(),wp,fast_tape0,fast_heads0]+f.scratch_witness(true)+[f.active_guard(),region(f.fast_remaining())],[],
    if f.raw {[]} else {[join_state(lc,f.active_guard(),f.fast_open())]},fast_header_vcs(f))
  let body = tm(entry.body())
  let ops = @basics.dest_list(@wasm.code_of_wat(role(entry.native_name()).wat)).to_array()
  let mut stop = ops.length()
  for i,t in ops {
    if @logic.head_name(t)=="Call" && @basics.aconv(@kernel.rand(t),tm(role("blocks").index.to_string())) {stop=i+1;break}
  }
  let steps = cuts(funcs,specs,body,f.active_name(),ops[:stop].to_owned(),calls,i=>locals[i],i=>below[i],vcs,joins)
  {entry,body,prefix_:steps,tail:ops[stop:].to_owned(),locals:lc}
}

///|
fn fast_header_vcs(f : Format) -> Array[@tactics.Tactic] raise {
  let l = @lists.thm
  let rules = [thm("enc_hsize"),thm("enc_gsize"),thm("enc_work"),thm("enc_star_emp"),thm("star_emp_l"),
    thm("pts_nil"),l("LENGTH"),l("LENGTH_APPEND")]+star_rules()
  let size_ok = if f.gzip || f.raw {rw([thm("enc_size")])} else {rw([thm("enc_zsize_ok")])}
  let common = seq([have("!(\{short_work})",@int.asm_arith_tac),
    get_fact("enc_header_length",[f.hsize,f.id],tac=size_ok)])
  let enter = seq([common,have("\{f.hsize} <= \{cap}",@int.asm_arith_tac),
    have("val(\{wp})+\{if f.standard {360512} else {196672}} <= 4294967296",@int.asm_arith_tac),
    have("!(\{cap} < \{f.hsize})",@int.asm_arith_tac),
    take_star(),arw([thm("enc_hlen")]+rules),@tactics.try_tac(@class.cond_cases_tac),
    arw(rules+[thm("zempty_address")]),calc(),rw(rules),@int.asm_arith_tac])
  if f.raw {return [enter]}
  let sign = seq([common,get_fact("enc_short_sign",[f.hsize,cap],tac=size_ok),@tactics.pop_assum(t=>both([t]))])
  let short = seq([sign,return_value(),exs([values([full])]),arw([]),
    exs(["false",nil,"0",fast_tape0,fast_heads0]+Array::make(4,as_word(zero))+f.scratch_witness(true)),
    take_star(),arw(rules+[thm("store_bound_extra")]),calc(),rw(rules),@tactics.disch_tac,
    @tactics.try_tac(@class.asm_cases_tac(tm("\{has} == word(0)"))),both([thm("enc_zsize")]),
    @tactics.try_tac(@class.cond_cases_tac),arw([]),@int.asm_arith_tac])
  let open_ = seq([sign,take_star(),arw(rules),calc(),rw(rules)])
  [short,open_,enter]
}
