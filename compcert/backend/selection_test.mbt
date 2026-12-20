// Closed Selection.v classifications. See selection.mbt for the license.

///|
fn selection_check(goal : String) -> @kernel.Thm raise {
  @compcert_backend.load()
  let rules = [
    "selection_classify_stmt", "selection_seq_class", "selection_classify_call",
    "selection_expr_is_addrof_ident", "ef_inline", "integers_one_not_zero", "ptree_gsspec", "ptree_gempty",
  ].map(@compcert_backend.thm) + [
    @ind_types.distinctness("selection_stmt_class"), @ind_types.distinctness("cminor_expr"),
    @ind_types.injectivity("cminor_expr"), @ind_types.distinctness("positive"),
  ]
  let proof = @tactics.prove(@common.tm(goal), @simp.rewrite_tac(@list.List(rules)))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  proof
}

///|
test "Selection recognizes a single assignment under skips and debug annotations" {
  let debug = "EF_debug(XH, XO(XH), NIL)"
  let note = "Cminor_Sbuiltin(NONE, \{debug}, NIL)"
  let same = "Cminor_Sassign(XH, Cminor_Evar(XH))"
  let x = "Cminor_Evar(XO(XH))"
  let write = "Cminor_Sassign(XH, \{x})"
  let before = "Cminor_Sseq(\{note}, Cminor_Sseq(Cminor_Sskip, \{same}))"
  let branch = "Cminor_Sseq(\{before}, Cminor_Sseq(\{write}, \{note}))"
  let assign = "Selection_SCassign(XH, \{x})"
  ignore(selection_check("selection_classify_stmt(\{before}) == Selection_SCskip"))
  let recognized = selection_check("selection_classify_stmt(\{branch}) == \{assign}")
  let ge = "genv_globalenv((Mkprogram(NIL, NIL, XH) : Cminor_program))"
  let rule = @bool.ispecl(@list.List([@common.tm(ge), @common.tm(branch)]),
    @compcert_backend.thm("selection_classify_stmt_sound"))
  let sound = @simp.rewrite_rule(@list.List([recognized]))(rule)
  let expected = @common.tm("selection_class_effect(\{ge}, \{branch}, \{assign})")
  assert_true(@basics.aconv(@kernel.concl(sound), expected))
  assert_true(@kernel.hyp(sound).is_empty())
  for other in [
    "Cminor_Sseq(\{write}, \{write})", "Cminor_Slabel(XH, \{write})",
    "Cminor_Sbuiltin(SOME(XH), \{debug}, NIL)", "Cminor_Sbuiltin(NONE, EF_free, NIL)",
  ] {
    ignore(selection_check("selection_classify_stmt(\{other}) == Selection_SCother"))
  }
}

///|
test "Selection distinguishes immediate, inline and indirect calls" {
  let sym = "Cminor_Econst(Cminor_Oaddrsymbol(XH, integers_zero))"
  let offset = "Cminor_Econst(Cminor_Oaddrsymbol(XH, integers_one))"
  let builtin = "EF_builtin(NIL, signature_main)"
  let ordinary = "EF_external(NIL, signature_main)"
  let table = (ef : String) => "ptree_set(XH, Gfun(External(\{ef})), ptree_empty)"
  let check = (dm : String, a : String, kind : String) =>
    ignore(selection_check("selection_classify_call(\{dm}, \{a}) == \{kind}"))
  check(table(builtin), sym, "Selection_Call_builtin(\{builtin})")
  check(table(ordinary), sym, "Selection_Call_imm(XH)")
  check("ptree_empty", sym, "Selection_Call_imm(XH)")
  check(table(builtin), offset, "Selection_Call_default")
  check(table(builtin), "Cminor_Evar(XH)", "Selection_Call_default")
}
