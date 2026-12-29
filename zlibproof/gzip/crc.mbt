// Use the generic SL proof before specialization to crc32_spec. The
// definition of gzip_fold_code is unfolded by prove_leaf.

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
  @inflateproof.prove_leaf(f,{ safe, term })
}

///|
let table_data = "(tab : List[Word[8]])"

///|
let table_mem = "pts(val((t : Word[32])),\{table_data})"

///|
let table_len = "LENGTH(\{table_data})"

///|
let table_valid = "8192 <= \{table_len} && crc_table_ok(take(8192,tab)) && val((t : Word[32]))+\{table_len} <= 4294967296"

///|
let crc_span = "(nhead : Num)"

///|
let crc_args : Array[String] = ["word(0)","src","word(\{start})","word(\{crc_span})","t"]

///|
fn crc_spec() -> FunctionSpec {
  let mem = stars([src_mem,table_mem],frame)
  function_spec("crc",["src","input","origin","nhead","t","tab","zfact"],crc_args,0,
    mem,"crc32(take(\{crc_span},drop(\{start},\{source})))",mem,
    requires="(zfact : Bool) && \{src_bounds} && \{start}+\{crc_span} <= \{source_len} && \{table_valid}",
    ensures="zfact")
}

///|
fn fold_call(index : Int) -> (Int,Array[String]) {
  let tail = "star(pts(val((t : Word[32]))+8192,drop(8192,\{table_data})),\{frame})"
  let fr = region("(h0 : \{heap}) => ((zfact : Bool) && \{table_valid} && \{src_bounds} && \{start}+\{crc_span} <= \{source_len}) && \{tail}(h0)")
  (index,["(inst : Inst)"]+crc_args.map(as_word)+[source,fr])
}

///|
fn crc_pre() -> @tactics.Tactic raise {
  seq([val_words_tac(),
    get_fact("crc_update_focus",[as_word("t"),table_data],tac=arw([])),
    take_star(),arw([thm("crc_frame")]+star_rules()),strip(),arw([]),@int.asm_arith_tac])
}

///|
fn prove_crc(f : FunctionSpec,specs : Array[@kernel.Thm],index : Int) -> @kernel.Thm raise {
  let pre = crc_pre()
  let post = seq([both([thm("crc_frame")]),@logic.split_conjs(),
    get_fact("crc_update_focus",[as_word("t"),table_data],tac=arw([])),
    val_words_tac(),take_star(),arw([@class.thm("ETA_AX"),thm("crc32_public_zero")]+star_rules())])
  sym_prove("gzip_crc_body",f.body(),[],[pre,post],specs~,calls=[fold_call(index)],kind="lemma")
}
