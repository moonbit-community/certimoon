///|
fn size_body(f : FunctionSpec) -> @kernel.Thm raise {
  let size_eq = @bool.conjuncts_rule(at("enc_partition",[xs])).to_array()[3]
  let vc = seq([rw([thm("wasm_bool_zero"),thm("val_ugt"),size_eq]),
    val_words_tac(),@class.asm_cases_tac(tm("\{chunk} > 32768")),arw([])])
  sym_prove("enc_size_body",f.body(),[],[vc],rules=store_rules,kind="lemma")
}

///|
fn functions() -> Array[FunctionSpec] raise {
  let funcs = [length_spec(),tail_spec(true),tail_spec(false),header_spec(),{..block_spec(), name:"basic_block"},{..block_spec(), locals:2},
    emission_spec(),valid_runs_spec(),price_spec(),validate_spec(),prepare_spec(),rle_spec(),pad_spec(),trim_spec(),order_spec(),build_spec(),merge_spec(),sort_spec(),symbols_spec(),size_spec(),history_spec(false),history_spec(true),pointer_spec(),fold_spec("fold"),update_spec("update"),blocks_spec(),crc_spec()]
  for name in ["raw","zlib","gzip"] {
    funcs.push(format(name).spec(false))
    funcs.push(format(name).spec(true))
  }
  let all = funcs.map(attach)
  all.sort_by_key(f=>f.ordinal)
  all.push(std_native(build_pad_spec(),all.length()))
  all.mapi((i,f)=>{..f,ordinal:i})
}

///|
fn link(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm]) -> (@kernel.Thm,Array[@kernel.Thm]) raise {
  let loops : Map[String,Fragment] = Map([])
  let priced : Map[String,(@kernel.Thm,@kernel.Thm) -> @kernel.Thm raise] = Map([])
  let leaf = (f : FunctionSpec,pair : (@kernel.Thm,Fragment))=>{
    loops[f.name] = pair.1
    pair.0
  }
  let caller = (f : FunctionSpec,body : BoundBody)=>{
    priced[f.name] = body.bound
    body.safe
  }
  let safety = funcs.map(f=>match f.name {
    "length" | "pointer" => sym_prove("enc_"+f.name+"_body",f.body(),[],[],kind="lemma")
    "history_size" | "history_ptr" => sym_prove(f.code()+"_body",f.body(),[],[history_vc()],rules=store_rules,kind="lemma")
    "size" => size_body(f)
    "add_cl_leaf" => prove_pad(f)
    "std_add_cl_leaf" => prove_build_pad(f)
    "build_huffman_lengths" => caller(f,prove_builder(funcs,specs))
    "trim_lengths" => leaf(f,prove_trim(f))
    "validate_and_assign_codes" => leaf(f,prove_validate(f))
    "emit_dynamic_block" => leaf(f,prove_emission(f))
    "validate_runs" => leaf(f,prove_valid_runs(f))
    "price_dynamic" => leaf(f,prove_price(f))
    "prepare_header" => leaf(f,prove_prepare(f))
    "rle_encode_lengths" => leaf(f,prove_rle(f))
    "cl_order_size" => leaf(f,prove_order(f))
    "merge_queues" => leaf(f,prove_merge(f))
    "sort_leaves" => leaf(f,prove_sort(f))
    "count_symbols" => leaf(f,prove_symbols(f))
    "header" => prove_header(f)
    "ztail" | "gtail" => prove_tail(f)
    "std_basic_block" => leaf(f,std_leaf(f,std_retry_code(f)))
    "standard_scan" => leaf(f,prove_std_scan(f))
    "fast_basic_block" => leaf(f,prove_fast_native(f))
    "fast_blocks" => caller(f,prove_fast_blocks(funcs,specs))
    "basic_block" => caller(f,prove_block(f))
    "encode_block" | "fast_encode_block" => caller(f,forward_block(f,funcs,specs))
    "fold" => leaf(f,prove_fold(f))
    "update" => leaf(f,prove_leaf(f,prove_update_loops()))
    "crc" => caller(f,prove_crc(funcs,specs))
    "blocks" => caller(f,prove_walk(funcs,specs))
    "raw" | "zlib" | "gzip" | "fast_raw" | "fast_zlib" | "fast_gzip" => caller(f,forward_export(funcs,specs,f))
    "fast_raw_entry" => caller(f,format("raw").active_dispatch(funcs,specs))
    "fast_zlib_entry" => caller(f,format("zlib").active_dispatch(funcs,specs))
    "fast_gzip_entry" => caller(f,format("gzip").active_dispatch(funcs,specs))
    "raw_entry" => caller(f,format("raw").dispatch(funcs,specs))
    "zlib_entry" => caller(f,format("zlib").dispatch(funcs,specs))
    "gzip_entry" => caller(f,format("gzip").dispatch(funcs,specs))
    _ => raise Failure("unassigned encoder function")
  })
  section("Linking direct calls and bounding all executions")
  let table = prove_module(funcs,safety)
  let order = []
  for native in deflate_manifest.bottom_up() {
    for f in funcs {
      if f.index == native.index { order.push(f.ordinal) }
    }
  }
  assert_eq(order.length(),funcs.length())
  module_bounds(funcs,safety,specs,table,order,loops,custom=priced)
  (table,safety)
}

///|
fn forward_export(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm],f : FunctionSpec) -> BoundBody raise {
    let target = f.name+"_entry"
    let proof = prove_export(funcs,specs,name=f.name,target~)
    let call = (pick(funcs,target).ordinal,[inst]+f.terms())
    let ops = @basics.dest_list(@wasm.code_of_wat(role(f.native_name()).wat)).to_array()
    let template = @kernel.concl(proof)
    let steps = cuts(funcs,specs,template,f.name+"_export",ops,[call],_=>f.params,_=>[],[[]],{})
    {safe:proof,bound:(table,ok)=>price(funcs,specs,template,steps,table,ok)}
}
