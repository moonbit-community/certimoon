///|
fn build_binary() -> Unit raise {
  check_closure()
  section("RFC 1950 framing and checksum observations")
  define_member()
  define_abi()
  prove_member_refinement()
  prove_refinement()
  head_rules()
  define_dictionary()
  dict_refinement()
  id_layout()
  gate_rules()
  let funcs = functions()
  let bodies = programs(funcs,zlib_manifest.functions.map(f=>f.wat))
  let specs = define_specs(funcs)
  let header = prove_header(funcs[role("header").ordinal])
  let trailer = prove_trailer(funcs[role("trailer").ordinal])
  let check = prove_check(funcs[role("check_dict").ordinal])
  let dispatch = prove_dispatch(funcs,specs)
  let dictionary = prove_dictionary(funcs,specs)
  let entry = prove_export(funcs,specs)
  let seeded = prove_export(funcs,specs,name="inflate_dict",target="dispatch_dict")
  let adler = prove_export(funcs,specs,name="adler32_update",target="update")
  let finish = prove_finish(funcs,specs)
  section("Seeded SIMD Adler-32 and read-only effects")
  effects(funcs)
  let (_, _, update_safe, update_term) = @adlerproof.update_proof()
  let (sum, update) = prove_leaf(
    funcs[role("update").ordinal],
    Fragment::{ safe: update_safe, term: update_term },
  )
  section("Raw DEFLATE with the advertised window and dictionary suffix")
  let f = funcs[role("raw").ordinal]
  let (scan,raw) = prove_leaf(f,prove_raw(bodies[f.ordinal],framed=true))
  section("Native functions and direct call bounds")
  let safety = funcs.map(f=>match f.name {
    "length" | "expected" => sym_prove("zlib_"+f.name+"_body",f.body(),[],[],kind="lemma")
    "header" => header
    "trailer" => trailer
    "check_dict" => check
    "raw" => scan
    "update" => sum
    "finish" => finish
    "adler32_update" => adler
    "inflate" => entry
    "inflate_dict" => seeded
    "dispatch_dict" => dictionary
    "dispatch" => dispatch
    _ => raise Failure("unexpected closure function")
  })
  let table = prove_module(funcs,safety)
  let call = (name : String) => prove_call(funcs,table,specs[role(name).ordinal],name~)
  let j = role("dispatch_dict").ordinal
  module_bounds(funcs,bodies,safety,specs,table,zlib_manifest.bottom_up().map(f=>f.ordinal),
    {"raw":raw,"update":update},dispatch_plan(funcs),
    other={"adler32_update":adler_plan(funcs,false),"finish":adler_plan(funcs,true)},
    custom={"dispatch_dict":(native,ok)=>dict_bound(funcs,dictionary,bodies[j],specs,ok,
      (target,locals,prefix)=>bounded_call(funcs,native,dictionary,specs,target,locals,prefix~))})
  section("Whole memory and total binary correctness")
  prove_adler_closed(funcs,call("adler32_update"))
  let view : @inflateproof.Observation = {scan:res,result,written,observation}
  let legacy = call("inflate")
  prove_closed(view,funcs,legacy)
  prove_closed(view,funcs,legacy,any_layout=true)
  let preset : @inflateproof.Observation = {
    scan:dict_res,result:dict_status,written:dict_data,observation:dict_observation,
  }
  prove_closed(preset,funcs,call("inflate_dict"),any_layout=true,dict=true)
}
