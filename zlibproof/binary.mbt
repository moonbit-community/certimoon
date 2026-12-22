///|
fn build_binary() -> Unit raise {
  check_closure()
  section("RFC 1950 framing and checksum observations")
  define_member()
  define_abi()
  prove_member_refinement()
  prove_refinement()
  head_rules()
  let funcs = functions()
  let bodies = programs(funcs,zlib_manifest.functions.map(f=>f.wat))
  let specs = define_specs(funcs)
  let header = prove_header(funcs[role("header").ordinal])
  let trailer = prove_trailer(funcs[role("trailer").ordinal])
  let dispatch = prove_dispatch(funcs,specs)
  let entry = prove_export(funcs,specs)
  let plan = dispatch_plan(funcs)
  section("Deferred SIMD Adler-32")
  prove_adler_math()
  prove_adler_cursor()
  adler_rows()
  adler_lanes()
  adler_dots()
  adler_accumulators()
  let (sum,finish) = prove_leaf(funcs[role("finish").ordinal],prove_finish_loops())
  section("Raw DEFLATE with the advertised window and two-byte origin")
  let f = funcs[role("raw").ordinal]
  let (scan,raw) = prove_leaf(f,prove_raw(bodies[f.ordinal],framed=true))
  section("Native functions and direct call bounds")
  let safety = funcs.map(f=>match f.name {
    "length" => sym_prove("zlib_length_body",f.body(),[],[],kind="lemma")
    "header" => header
    "trailer" => trailer
    "raw" => scan
    "finish" => sum
    "inflate" => entry
    "dispatch" => dispatch
    _ => raise Failure("unexpected closure function")
  })
  let table = prove_module(funcs,safety)
  let call = prove_call(funcs,table,specs[role("inflate").ordinal])
  module_bounds(funcs,bodies,safety,specs,table,zlib_manifest.bottom_up().map(f=>f.ordinal),
    {"raw":raw,"finish":finish},plan)
  section("Whole memory and total binary correctness")
  let view : @inflateproof.Observation = {scan:res,result,written,observation}
  prove_closed(view,funcs,call)
  prove_closed(view,funcs,call,any_layout=true)
}
