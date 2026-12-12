// End-to-end instruction selection for a Cminor program. See selection.mbt
// for the license.

///|
/// The same Cminor input and expected CminorSel output are also used
/// in the three-pass driver test.
fn selection_test_main(
  main : String, helpers : Array[String], hf : String,
) -> (String, String, @kernel.Thm) raise {
  let th = @compcert_backend.thm
  let tm = @common.tm
  let opts = selection_test_options()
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
  let found = @tactics.prove(tm("selection_get_helpers(prog_defmap(\{p})) == OK(\{hf})"), selection_helper_reduce())
  let env = "unityping_makeassign(Tint, Unityping_Mk(ptree_empty, NIL))"
  let typed = cminortyping_check("cminortyping_type_function(\{f}) == OK(\{env})")
  let rules = [
    "transform_partial_program", "transform_partial_program2", "transf_globdefs", "transf_partial_fundef",
    "prog_defs", "prog_public", "prog_main", "selection_sel_fundef", "selection_sel_function",
    "cminor_fn_sig", "cminor_fn_params", "cminor_fn_vars", "cminor_fn_stackspace", "cminor_fn_body",
    "selection_sel_stmt", "selection_sel_expr", "selection_sel_constant", "option_map",
  ].map(th)
  let result = @tactics.prove(tm("selection_sel_program(\{opts}, \{p}) == OK(\{tp})"),
    @simp.rewrite_tac(@list.List([th("selection_sel_program"), th("bind"), found, typed] + rules)))
  (p, tp, result)
}

///|
test "Selection checks all runtime helpers and translates a main returning 42" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let opts = selection_test_options()
  let (helpers, hf) = selection_helper_fixture()
  // The helpers occupy identifiers 1 through 15.
  let main = "XO(XO(XO(XO(XH))))"
  let (p, tp, result) = selection_test_main(main, helpers, hf)
  let matched = @drule.match_mp(th("selection_transf_program_match"))(result)
  assert_true(@basics.aconv(@kernel.concl(matched), tm("selection_match_prog(\{opts}, \{p}, \{tp})")))
  assert_true(@kernel.hyp(matched).is_empty())
  assert_true(@kernel.frees(@kernel.concl(matched)).is_empty())
  let simulation = @drule.match_mp(th("selection_transf_program_correct"))(result)
  let expected = tm("smallstep_forward_simulation(cminor_semantics(\{p}), cminorsel_semantics(\{tp}))")
  assert_true(@basics.aconv(@kernel.concl(simulation), expected))
  assert_true(@kernel.hyp(simulation).is_empty())
  assert_true(@kernel.frees(@kernel.concl(simulation)).is_empty())
}
