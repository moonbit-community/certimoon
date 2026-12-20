// CompCert v3.18, backend/Allocation.v, builtin arguments.
// See allocation.mbt for the license.

///|
fn allocation_builtin_check(goals : Array[String]) -> Unit raise {
  @compcert_backend.load()
  let rules = [
    "allocation_add_equations_builtin", "allocation_add_equations_builtin_args",
    "allocation_add_equations_debug_args", "allocation_scan_builtin_args",
    "allocation_add_equations_builtin_arg", "allocation_bind_equations", "allocation_add_equation",
  ].map(@compcert_backend.thm) + [
    @lists.thm("MEM"), @ind_types.distinctness("list"), @ind_types.distinctness("positive"),
    @ind_types.distinctness("builtin_arg"), @ind_types.injectivity("builtin_arg"),
    @ind_types.injectivity("allocation_equation"), @ind_types.distinctness("loc"),
  ]
  let proof = @tactics.prove(@common.tm(goals.join(" && ")), @simp.rewrite_tac(@list.List(rules)))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}

///|
test "Allocation matches explicit split arguments but rejects splitting a bare register on RV64" {
  let add = (src : String, dst : String) =>
    "allocation_add_equations_builtin_arg((r : Positive) => Tlong, \{src}, \{dst}, NIL)"
  let slot = "S(Local, int_of_num(0), Tint)"
  let split = "BA_splitlong(BA(R(R5)), BA(\{slot}))"
  let hi = "Alloc_Eq(Alloc_Full, XH, R(R5))"
  let lo = "Alloc_Eq(Alloc_Full, XO(XH), \{slot})"
  allocation_builtin_check([
    add("BA(XH)", split) + " == NONE",
    add("BA_splitlong(BA(XH), BA(XO(XH)))", split) + " == SOME([\{lo}, \{hi}])",
    add("BA_addptr(BA(XH), BA(XO(XH)))", split) + " == NONE",
  ])
}

///|
test "Allocation matches builtin constants and checks both subexpressions of a pointer" {
  let env = "(r : Positive) => Tlong"
  let add = (src : String, dst : String) =>
    "allocation_add_equations_builtin_arg(\{env}, \{src}, \{dst}, NIL)"
  let leaves = "[BA_int(word(7)), BA_long(word(8)), BA_float(word(9)), BA_single(word(10)), " +
    "BA_loadstack(Mint64, word(8)), BA_addrstack(word(0)), BA_loadglobal(Mint32, XH, word(4)), BA_addrglobal(XH, word(0))]"
  let src = "BA_addptr(BA(XH), BA_addrglobal(XH, word(0)))"
  let dst = (id : String) => "BA_addptr(BA(R(R5)), BA_addrglobal(\{id}, word(0)))"
  allocation_builtin_check([
    "allocation_add_equations_builtin_args(\{env}, \{leaves}, \{leaves}, NIL) == SOME(NIL)",
    add(src, dst("XH")) + " == SOME([Alloc_Eq(Alloc_Full, XH, R(R5))])",
    add(src, dst("XO(XH)")) + " == NONE",
    add("BA_addptr(BA_int(word(0)), BA(XH))", dst("XH")) + " == NONE",
  ])
}

///|
test "Allocation permits dropping source operands only for debug calls" {
  let env = "(r : Positive) => Tint"
  let debug = "EF_debug(XH, XO(XH), [Tint, Tint, Tint])"
  let match_args = (ef : String, src : String, dst : String) =>
    "allocation_add_equations_builtin(\{ef}, \{env}, \{src}, \{dst}, NIL)"
  let src = "[BA_int(word(1)), BA(XH), BA(XO(XH))]"
  let target = "[BA(R(R5))]"
  let full = "[Alloc_Eq(Alloc_Full, XH, R(R5))]"
  allocation_builtin_check([
    match_args(debug, src, target) + " == SOME(\{full})",
    match_args("EF_vstore(Mint32)", src, target) + " == NONE",
    match_args(debug, src, "NIL") + " == SOME(NIL)",
    match_args("EF_vstore(Mint32)", src, "NIL") + " == NONE",
    match_args(debug, "[BA_int(word(1))]", target) + " == NONE",
    match_args(debug, "NIL", target) + " == NONE",
  ])
}
