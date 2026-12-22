///|
test "unordered total theorem with dirty, short and shared empty objects" {
  load()
  let fs = hol_list(functions().map(f => f.native(witness_inst, f.code())))
  @witness.check_layouts("zlib_inflate_total_any_layout",fs,witness_inst)
  @testkit.check_axioms()
}
