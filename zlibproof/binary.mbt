///|
fn build_binary() -> Unit raise {
  check_closure()
  section("Committed prefixes and refinement to the bit-level decoder")
  bit_rules()
  define_member()
  prove_member_refinement()
  section("Committed output, unsigned arithmetic and ABI")
  output_rules()
  machine_rules()
  define_abi()
  workspace_rules()
  workspace_access()
  prove_refinement()
  let bodies = [
    zlib_func_0_wat, zlib_func_1_wat, zlib_func_2_wat, zlib_func_3_wat, zlib_func_4_wat,
  ].map(@wasm.code_of_wat)
  section("Release Wasm closure")
  for i, f in ["length", "finish", "member", "inflate", "dispatch"] {
    ignore(program("zlib_" + f + "_code", @term_syntax.print_term(bodies[i])))
  }
  sign_rule()
  let funcs = functions()
  let specs = define_specs(funcs)
  let export_body = prove_export(funcs[3], specs)
  let dispatch = prove_dispatch(funcs[4], specs)
  let len = sym_prove("zlib_length_body", funcs[0].body(), [], [], kind="lemma")
  section("Ranked loops and deferred Adler-32")
  rank_safety()
  block_rules()
  branch_rules()
  prove_adler_cursor()
  adler_rows()
  adler_lanes()
  adler_dots()
  adler_accumulators()
  select_rule()
  let (sum, finish) = prove_leaf(funcs[1], prove_finish_loops())
  section("Bit buffer, canonical ranges and fixed fields")
  cursor_rules()
  bitbuf_rules()
  rewind_rules()
  fixed_tables()
  field_rules()
  canonical_rules()
  fixed_prefix_rules()
  section("Canonical tables and dynamic Huffman headers")
  tree_math()
  tree_prefix()
  table_predicates()
  scatter_rules()
  table_frames()
  command_rules()
  table_reads()
  validation_rules()
  dynamic_rules()
  header_math()
  cl_rules()
  cl_select()
  lookup_rules()
  root_math()
  root_rules()
  expansion_rules()
  run_math()
  split_rules()
  section("Stored, fixed and dynamic blocks, LZ77 and trailer")
  copy_rules()
  bulk_rules()
  let (scan, inflate) = prove_leaf(funcs[2], member_block())
  section("Native functions and direct call bounds")
  let safety = [len, sum, scan, export_body, dispatch]
  let table = prove_module(funcs, safety)
  let call = prove_call(funcs, table, specs[3])
  module_bounds(funcs, bodies, safety, specs, table, finish, inflate)
  section("Whole memory and total binary correctness")
  prove_closed(funcs, call, prove_layout(), prove_frame())
}

///|
fn check_closure() -> Unit raise {
  assert_eq(zlib_export_name, "zlib_inflate")
  assert_eq(zlib_export_index, 3)
  assert_eq(zlib_func_indices, [0, 1, 2, 3, 4])
  assert_eq(zlib_memory_min, 1)
  assert_true(zlib_memory_max is None)
  assert_eq(zlib_data_0_offset, 10008)
  assert_eq(zlib_data_0_bytes, [224, 255, 255, 255])
  let params = [
    zlib_func_0_params, zlib_func_1_params, zlib_func_2_params, zlib_func_3_params,
    zlib_func_4_params,
  ]
  let results = [
    zlib_func_0_results, zlib_func_1_results, zlib_func_2_results, zlib_func_3_results,
    zlib_func_4_results,
  ]
  let locals = [
    zlib_func_0_locals, zlib_func_1_locals, zlib_func_2_locals, zlib_func_3_locals,
    zlib_func_4_locals,
  ]
  for k, f in functions() {
    assert_eq(params[k], Array::make(f.params.length(), "i32"))
    assert_eq(results[k], ["i32"])
    assert_eq(locals[k], Array::make(f.locals, "i32") + Array::make(f.vectors, "v128"))
  }
}
