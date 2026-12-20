// Closed computations of Allocation.transf_program. See allocation.mbt
// for the license.

///|
test "Allocation preserves externals and reports type and allocator errors in the right function" {
  @compcert_backend.load()
  let helper = compiler_rtl_graphs()[1]
  let inferred = rtltyping_check(helper, "OK(unityping_makeassign(Tint, Unityping_Mk(ptree_set(XH, Tint, ptree_empty), NIL)))")
  let broken = "Mkfunction(signature_main, NIL, int_of_num(0), ptree_empty, XH)"
  let bad = "MSG(\{@lib.coq_string("bad successor ")}), POS(XH)"
  let rejected = rtltyping_check(broken, "Error([\{bad}])")
  let rules = [inferred, rejected] + [
    "allocation_transf_program", "allocation_transf_fundef", "allocation_transf_function",
    "transform_partial_program", "transform_partial_program2", "transf_globdefs", "transf_partial_fundef",
    "prog_defs", "prog_public", "prog_main", "bind",
  ].map(@compcert_backend.thm)
  let failure = "MSG(\{@lib.coq_string("allocator failed")})"
  let alloc = "(f : Rtl_function) => (Error([\{failure}]) : Res[Ltl_function])"
  let ext = "(XH, Gfun(External(EF_external(NIL, signature_main))))"
  let prefix = "MSG(\{@lib.coq_string("In function ")}), CTX(XO(XH)), MSG(\{@lib.coq_string(": ")})"
  let program = (tail : String, ty : String) =>
    "(Mkprogram([\{ext}\{tail}], [XH], XH) : Program[Fundef[\{ty}], Unit])"
  for (tail, expected) in [
    ("", "OK(\{program("", "Ltl_function")})"),
    (", (XO(XH), Gfun(Internal(\{helper})))", "Error([\{prefix}, \{failure}])"),
    (", (XO(XH), Gfun(Internal(\{broken})))", "Error([\{prefix}, \{bad}])"),
  ] {
    let p = program(tail, "Rtl_function")
    let goal = @common.tm("allocation_transf_program(\{alloc}, \{p}) == \{expected}")
    let proof = @tactics.prove(goal, @simp.rewrite_tac(@list.List(rules)))
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
}
