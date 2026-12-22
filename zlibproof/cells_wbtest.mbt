///|
fn witness_instance(closure : ZlibClosure) -> String {
  // The store has only the closure. The instance maps original Wasm
  // indices to the corresponding store slots, including any holes.
  let indices = []
  for f in closure.functions {
    while indices.length() <= f.index {
      indices.push("0")
    }
    indices[f.index] = f.ordinal.to_string()
  }
  "Inst(NIL,\{hol_list(indices)},NIL,[0],NIL,NIL,NIL)"
}

///|
let witness_inst : String = witness_instance(zlib_manifest)

///|
using @witness {
  type Cell, type MemoryRules, arg_rewrite, scratch_image, image_conv,
  canary_word, le, byte_terms, discharge,
}
