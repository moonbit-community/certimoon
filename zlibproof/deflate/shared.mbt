///|
/// The streaming closure checks the complete native type, including its
/// zero-initialized locals. Return copies so callers cannot edit the manifest.
pub fn shared_signature(
  name : String,
) -> (Int32, Array[String], Array[String], Array[String], Array[Int32]) raise {
  let f = role(name)
  (
    f.index,
    f.params.copy(),
    f.results.copy(),
    f.locals.copy(),
    f.callees.copy(),
  )
}

///|
/// Reuse the proofs up to the point where a caller chooses a module
/// signature. A streaming replay has its own set of native functions.
/// Keep the one-shot release path and its exported statements separate.
pub fn load_block_library() -> Unit raise {
  @compressspec.load()
  @adlerproof.load()
  @crc32proof.load()
  ignore(@logic.extend_theory("deflateproof", () => {
    check_closure()
    machine_rules()
    select_rule()
    build_encoder(library=true)
  }, title="DEFLATE block library"))
}

///|
fn shared_index(i : Int) -> Bool {
  i == 0 || (i >= 7 && i <= 23) || i >= 31
}

///|
/// Both stages of the Standard proof use the same native table, even
/// while the contract for try_dynamic is still under construction.
fn native_closure(funcs : Array[FunctionSpec]) -> Array[DeflateFunction] {
  if funcs[0].scope == "enc" {
    deflate_manifest.functions
  } else {
    deflate_manifest.functions.filter(f => shared_index(f.index))
  }
}

///|
fn native_slot(funcs : Array[FunctionSpec], f : FunctionSpec) -> Int raise {
  for i, g in native_closure(funcs) {
    if g.index == f.index { return i }
  }
  raise Failure("not in the selected closure: " + f.name)
}

///|
/// Instantiate the same body proofs, including their reduction bounds,
/// for the closed subgraph reached by the streaming block writer. Do not
/// assume specs for one-shot entry points which have been replaced.
pub fn link_blocks() -> Unit raise {
  let all = functions()
  let fast = fast_block_spec()
  for f in [
    { ..fast, name: "fast_basic_block" }, { ..fast, locals: 2 },
    std_scan_spec(), std_retry_spec(),
  ] {
    all.push(std_native(f, all.length()))
  }
  let funcs = all.filter(f => shared_index(f.index)).mapi((i,f) => {
    // A streaming call restarts at pending[0] while the workspace byte
    // count accumulates across blocks. The two offsets are independent.
    let spec = if f.name=="basic_block" || f.name=="encode_block" {
      { ..block_spec(streaming=true), name:f.name, index:f.index, locals:f.locals }
    } else { f }
    { ..spec, ordinal: i, scope: "se_base" }
  })
  assert_eq(native_closure(funcs).length(), 22)
  for f in native_closure(funcs) {
    assert_true(f.callees.iter().all(shared_index))
  }
  let specs = define_specs(funcs)
  let (table,safety) = link(funcs,specs)
  prove_proposal(funcs,specs,table)
  alpha_link(funcs,specs,table)
  std_tree_accept()
  quote_layout()
  quote_begin()
  let offered = offer_native(table)
  let priced = quote_link(funcs,specs,table)
  quote_native(offered,priced,table)
  ignore(send_link(funcs,specs,table))
  ignore(link_standard(funcs,specs,safety))
}

///|
/// The raw-pointer adapter has the same inputs and frame as its target.
/// Use the contract builders, independently of the derived body theorems.
pub fn block_contract(
  name : String,
) -> (Array[String], Array[String], String, String) raise {
  let f = match name {
    "fold" => fold_spec("fold")
    "encode_block" => block_spec(streaming=true)
    "fast_encode_block" => fast_block_spec()
    "std_encode_block" => std_block_spec()
    _ => raise Failure("unknown block contract " + name)
  }
  (f.binders(), f.params, f.pre, f.post)
}

///|
fn FunctionSpec::contract_name(f : FunctionSpec) -> String {
  if f.scope=="se_base" && (f.name=="basic_block" || f.name=="encode_block") {
    "se_store_"+f.name
  } else { "enc_"+f.name }
}
