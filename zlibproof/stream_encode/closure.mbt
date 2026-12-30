// Use explicit ABI roles. Repeated calls, signatures, local declarations
// and the identities of both exports are part of the closure check.

///|
let roles : Array[String] = [
  "length", "write16", "copy", "clear", "write_be", "write", "read", "pointer",
  "standard_scan", "basic_block", "validate_runs", "validate_and_assign_codes",
  "price_dynamic", "prepare_header", "emit_dynamic_block", "rle_encode_lengths",
  "cl_order_size", "trim_lengths", "add_cl_leaf", "merge_queues", "sort_leaves",
  "count_symbols", "fold", "update", "step", "init", "step_entry", "report",
  "emit", "init_entry", "block_raw", "encode_block", "try_dynamic",
  "build_huffman_lengths", "crc",
]

///|
fn code(name : String) -> String {
  "se_"+name+"_code"
}

///|
fn check_closure() -> Unit raise {
  let m = stream_manifest
  assert_false(m.producer.is_empty() || m.tools.is_empty())
  assert_eq(m.sha256,"c8ac2ad688ace77ce7d91f4b668918a659a67a3d9718e575833289cf3fa51d89")
  assert_eq(stream_export_name,"deflate_init")
  assert_eq(stream_export_index,25)
  assert_eq(m.functions.length(),roles.length())
  assert_eq(m.memory,Some((1,None)))
  assert_true(m.globals.is_empty())
  assert_eq(m.data,[(10008,[224,255,255,255])])
  assert_eq(stream_func_indices,Array::makei(roles.length(),i=>i))
  for i,f in m.functions {
    assert_eq(f.index,i)
    assert_eq(f.ordinal,i)
    assert_eq(f.exports,if i==24 {["deflate_step"]} else if i==25 {["deflate_init"]} else {[]})
    assert_eq(f.params,Array::make(f.params.length(),"i32"))
    assert_eq(f.results,if (1<=i && i<=5) || i==28 {[]} else {["i32"]})
    assert_true(f.locals.iter().all(t=>t=="i32" || t=="v128"))
    assert_true(f.callees.iter().all(n=>n>=0 && n<roles.length()))
    let body = @wasm.code_of_wat(f.wat)
    ignore(@logic.program(code(roles[i]),@term_syntax.print_term(body)))
    if i < 8 { @logic.record("se_"+roles[i]+"_bound",@logic.step_bound(tm(code(roles[i])))) }
  }
  assert_eq(m.functions[24].params.length(),9)
  assert_eq(m.functions[25].params.length(),5)
  assert_eq(m.functions[24].callees,[26])
  assert_eq(m.functions[25].callees,[29])
  assert_eq(m.functions[30].callees,[31,7])
  assert_eq(m.functions[26].callees.filter(i=>i>=7),[27,27,27,23,34,28,27,28,28])
}

///|
fn native_table() -> Unit raise {
  let types = (ts : Array[String])=>{
    if ts.is_empty() { "NIL" } else {
      "["+ts.map(t=>if t=="i32" {"T_num(T_i32)"} else {"T_vec(T_v128)"}).join(",")+"]"
    }
  }
  let rows = stream_manifest.functions.map(f=>{
    let sig = "Tf(\{types(f.params)},\{types(f.results)})"
    "EL(sfunc_ind(inst,\{f.index}),fs) == Func_native(inst,\{sig},\{types(f.locals)},\{code(roles[f.index])})"
  })
  def("se_natives","se_natives((inst : Inst),(fs : List[Cl])) == ("+rows.join(" && ")+")")
}
