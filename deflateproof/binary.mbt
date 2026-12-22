///|
fn build_encoder() -> Unit raise {
  output_rules()
  arithmetic_rules()
  header_rules()
  let funcs = functions()
  for f in funcs {
    ignore(program(f.code(), @term_syntax.print_term(@wasm.code_of_wat(role(f.name).wat))))
  }
  partition_rules()
  path_rules()
  span_rules()
  return_rules()
  term_rules()
  contract_rules()
  section("SIMD Adler-32 on the extracted code")
  prove_adler_math()
  prove_adler_cursor()
  adler_rows()
  adler_lanes()
  adler_dots()
  adler_accumulators()
  section("Encoder contracts and instruction-level proofs")
  placement()
  inversion_rules()
  let specs = define_specs(funcs)
  let table = link(funcs,specs)
  section("Whole-memory total correctness and suffix-parametric inversion")
  for name in ["raw","zlib","gzip"] {
    let f = pick(funcs,name)
    let proof = adequacy(funcs,f)
    close_export(f,proof,prove_call(funcs,table,specs[f.ordinal],name~))
  }
}
