///|
fn update_spec(name : String) -> FunctionSpec {
  let leaf = name == "update"
  function_spec(
    name,["adler","src","off","dst","out","upper","zfact"],
    ["adler","src","off","word(LENGTH((out : List[Word[8]])))"],if leaf {4} else {0},
    @adlerproof.adler_mem,"word(adler32_seed_update(val((adler : Word[32])),out))",@adlerproof.adler_mem,
    vectors=if leaf {8} else {0},requires="word_add(src,off) == dst && \{@adlerproof.adler_limits}",ensures="zfact",
  )
}

///|
fn prove_update(f : FunctionSpec) -> (@kernel.Thm,Fragment) raise {
  let (_,_,safe,term) = @adlerproof.update_proof()
  prove_leaf(f,{ safe, term })
}

// Use the generic SL proof before specialization to crc32_spec. The
// definition of enc_fold_code is unfolded by prove_leaf.

///|
fn fold_spec(name : String) -> FunctionSpec raise {
  let (pre,post,_,_) = @crc32proof.fold_proof()
  let params = ["c","src","off","n","t"]
  let f = function_spec(name,params+["input"],params,0,frame,"c",frame)
  { ..f, pre, post }
}

///|
fn prove_fold(f : FunctionSpec) -> (@kernel.Thm,Fragment) raise {
  let (_,_,safe,term) = @crc32proof.fold_proof()
  prove_leaf(f,{ safe, term })
}

///|
fn crc_spec() -> FunctionSpec {
  let mem = stars([source_mem,table_mem],frame)
  function_spec("crc",["src","input","t","tab","zfact"],[zero,src,zero,"word(\{source_len})",tptr],0,
    mem,"crc32(\{source})",mem,requires="(zfact : Bool) && \{source_ok} && \{table_ok} && \{table_valid}",ensures="zfact")
}

///|
fn prove_crc(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm]) -> BoundBody raise {
  let f = pick(funcs,"crc")
  let tail = "star(pts(val(\{tptr})+8192,drop(8192,\{table_data})),\{frame})"
  let fr = region("(h0 : \{heap}) => ((zfact : Bool) && \{table_valid} && \{source_ok} && \{table_ok}) && \{tail}(h0)")
  let call = (pick(funcs,"fold").ordinal,[inst]+f.params.map(as_word)+[source,fr])
  let focus = get_fact("crc_update_focus",[tptr,table_data],tac=arw([]))
  let pre = seq([val_words_tac(),focus,take_star(),arw([thm("crc_frame")]+star_rules()),strip(),arw([]),@int.asm_arith_tac])
  let take = @simp.rewrite_rule(ths([@lists.thm("APPEND_NIL")]))(at("crc_take_left",[source,nil]))
  let post = seq([both([thm("crc_frame")]),@logic.split_conjs(),focus,val_words_tac(),take_star(),
    arw([take,@wasm.thm("drop"),@class.thm("ETA_AX"),thm("crc32_public_zero")]+star_rules())])
  let template = tm(f.body())
  let ops = @basics.dest_list(@wasm.code_of_wat(role(f.name).wat)).to_array()
  let steps = cuts(funcs,specs,template,"crc",ops,[call],_=>f.params,_=>[],[[pre],[post]],{},rules=[])
  let safe = link_body(f,chain(template,steps))
  {safe,bound:(table,ok)=>price(funcs,specs,template,steps,table,ok)}
}
