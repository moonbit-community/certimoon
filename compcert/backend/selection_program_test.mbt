// End-to-end instruction selection for a Cminor program. See selection.mbt
// for the license.

///|
test "Selection checks all runtime helpers and translates a main returning 42" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let opts = selection_test_options()
  let (helpers, hf) = selection_helper_fixture()
  // The helpers occupy identifiers 1 through 15.
  let main = "XO(XO(XO(XO(XH))))"
  let header = "signature_main, NIL, NIL, int_of_num(0)"
  let body = "Cminor_Sreturn(SOME(Cminor_Econst(Cminor_Ointconst(word(42)))))"
  let target = "CminorSel_Sreturn(SOME(CminorSel_Eop(Ointconst(word(42)), CminorSel_Enil)))"
  let f = "Cminor_Mkfunction(\{header}, \{body})"
  let tf = "CminorSel_Mkfunction(\{header}, \{target})"
  let program = (decls : Array[String], func : String, ty : String) => {
    let defs = decls + ["(\{main}, Gfun(Internal(\{func})))"]
    "(Mkprogram([\{defs.join(", ")}], [\{main}], \{main}) : \{ty})"
  }
  let p = program(helpers, f, "Cminor_program")
  let tp = program(helpers, tf, "Cminorsel_program")
  let bare = program([], f, "Cminor_program")
  let lookup = selection_helper_reduce()
  let check = (src : String, expected : String, facts : Array[@kernel.Thm]) => {
    let proof = @tactics.prove(tm("selection_sel_program(\{opts}, \{src}) == \{expected}"),
      @simp.rewrite_tac(@list.List([th("selection_sel_program"), th("bind")] + facts)))
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
    proof
  }
  let missing = @lib.coq_string(": missing or incorrect declaration")
  let err = "Error([MSG(selection_name_i64_dtos), MSG(\{missing})])"
  let absent = @tactics.prove(tm("selection_get_helpers(prog_defmap(\{bare})) == \{err}"), lookup)
  ignore(check(bare, err, [absent]))
  let found = @tactics.prove(tm("selection_get_helpers(prog_defmap(\{p})) == OK(\{hf})"), lookup)
  let env = "unityping_makeassign(Tint, Unityping_Mk(ptree_empty, NIL))"
  let typed = cminortyping_check("cminortyping_type_function(\{f}) == OK(\{env})")
  let rules = [
    "transform_partial_program", "transform_partial_program2", "transf_globdefs", "transf_partial_fundef",
    "prog_defs", "prog_public", "prog_main", "selection_sel_fundef", "selection_sel_function",
    "cminor_fn_sig", "cminor_fn_params", "cminor_fn_vars", "cminor_fn_stackspace", "cminor_fn_body",
    "selection_sel_stmt", "selection_sel_expr", "selection_sel_constant", "option_map",
  ].map(th)
  let result = check(p, "OK(\{tp})", rules + [found, typed])
  let matched = @drule.match_mp(th("selection_transf_program_match"))(result)
  assert_true(@basics.aconv(@kernel.concl(matched), tm("selection_match_prog(\{opts}, \{p}, \{tp})")))
  assert_true(@kernel.hyp(matched).is_empty())
  assert_true(@kernel.frees(@kernel.concl(matched)).is_empty())
}
