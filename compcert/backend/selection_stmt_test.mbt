// CompCert v3.18, Selection.v and Selectionproof.v. See selection.mbt
// for the license.

///|
/// A heuristic that inspects its continuation and a compiler that
/// proposes one exit. Only the validator decides if that exit is legal.
fn selection_test_options(action? : String = "dfl") -> String {
  "((id : Positive) => F), F, " +
  "((id : Positive) => (c : Cminor_expr) => (a : Cminor_expr) => (b : Cminor_expr) => " +
  "(ty : Typ) => (k : Cminorsel_stmt) => k == CminorSel_Sskip), " +
  "((md : Int) => (dfl : Num) => (tbl : Switch_table) => Switch_CTaction(\{action}))"
}

///|
fn selection_test_stmt(
  s : String,
  dm? : String = "ptree_empty",
  action? : String = "dfl",
  kont? : String = "CminorSel_Sskip",
) -> String {
  let args = selection_test_options(action~)
  "selection_sel_stmt(\{args}, \{dm}, pset_add(XH, pset_empty), (id : Positive) => Tint, \{s}, \{kont})"
}

///|
fn selection_check_stmt(goal : String, names : Array[String]) -> @kernel.Thm raise {
  let rules = ([
    "selection_sel_stmt", "selection_sel_expr", "selection_sel_exprlist", "selection_sel_constant",
    "bind", "option_map",
  ] + names).map(@compcert_backend.thm) + [
    @ind_types.distinctness("cminorsel_stmt"), @ind_types.distinctness("cminor_expr"),
    @ind_types.distinctness("positive"), @ind_types.distinctness("option"), @nums.thm("NOT_SUC"),
  ]
  let proof = @tactics.prove(@common.tm(goal), @simp.rewrite_tac(@list.List(rules)))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  proof
}

///|
test "Selection distinguishes ordinary calls, inline builtins and tail calls" {
  @compcert_backend.load()
  let sym = "Cminor_Econst(Cminor_Oaddrsymbol(XH, integers_zero))"
  let emit = "CminorSel_Eop(Oaddrsymbol(XH, integers_zero), CminorSel_Enil)"
  let ef = "EF_builtin(NIL, signature_main)"
  let dm = "ptree_set(XH, Gfun(External(\{ef})), ptree_empty)"
  let defs = [
    "selection_sel_call", "selection_sel_tailcall", "selection_classify_call",
    "selection_expr_is_addrof_ident", "ef_inline", "ptree_gsspec", "ptree_gempty", "selectop_addrsymbol",
  ]
  let direct = "Cminor_Scall(NONE, signature_main, \{sym}, NIL)"
  let tail = "Cminor_Stailcall(signature_main, \{sym}, NIL)"
  let indirect = "Cminor_Scall(NONE, signature_main, Cminor_Evar(XH), NIL)"
  let call = (fn1 : String) => "CminorSel_Scall(NONE, signature_main, \{fn1}, CminorSel_Enil)"
  let tc = (fn1 : String) => "CminorSel_Stailcall(signature_main, \{fn1}, CminorSel_Enil)"
  let check = (s : String, t : String) => ignore(selection_check_stmt("\{s} == OK(\{t})", defs))
  check(selection_test_stmt(direct), call("INR(XH)"))
  check(selection_test_stmt(indirect), call("INL(CminorSel_Evar(XH))"))
  check(selection_test_stmt(tail), tc("INR(XH)"))
  check(selection_test_stmt(direct, dm~), "selection_sel_builtin((id : Positive) => F, F, NONE, \{ef}, NIL)")
  check(selection_test_stmt(tail, dm~), tc("INL(\{emit})"))
}

///|
test "Selection validates both switch widths and propagates translation errors in order" {
  @compcert_backend.load()
  let defs = [
    "selection_switch_stmt", "switch_validate_switch", "switch_validate", "switch_validate_action",
    "selection_sel_switch_long", "selection_sel_switch_int", "selection_sel_switch", "selection_if_conversion",
    "selection_classify_stmt",
  ]
  let small = "Cminor_Sswitch(F, Cminor_Evar(XH), NIL, 0)"
  let large = "Cminor_Sswitch(T, Cminor_Evar(XH), NIL, 0)"
  let pair = "Cminor_Sseq(\{small}, \{large})"
  let choice = "Cminor_Sifthenelse(Cminor_Evar(XH), \{small}, \{large})"
  let exit = "CminorSel_Sswitch(CminorSel_XElet(CminorSel_Evar(XH), CminorSel_XEexit(0)))"
  ignore(selection_check_stmt("\{selection_test_stmt(pair)} == OK(CminorSel_Sseq(\{exit}, \{exit}))", defs))
  for (s, kind) in [(small, "int"), (large, "long"), (pair, "long"), (choice, "int")] {
    let msg = @lib.coq_string("Selection: bad switch (\{kind})")
    let call = selection_test_stmt(s, action="SUC(0)")
    ignore(selection_check_stmt("\{call} == Error(msg(\{msg}))", defs))
  }
}

///|
test "Selection passes the translated suffix to if-conversion and resets it in loops" {
  @compcert_backend.load()
  let a = "Cminor_Evar(XH)"
  let b = "Cminor_Econst(Cminor_Ointconst(word(2)))"
  let branch = "Cminor_Sifthenelse(\{a}, Cminor_Sskip, Cminor_Sassign(XH, \{b}))"
  let x = "CminorSel_Evar(XH)"
  let y = "CminorSel_Eop(Ointconst(word(2)), CminorSel_Enil)"
  let converted = "CminorSel_Sassign(XH, selection_sel_select_expr((id : Positive) => F, F, Tint, \{a}, \{a}, \{b}))"
  let plain = "CminorSel_Sifthenelse(selection_condexpr_of_expr(\{x}), CminorSel_Sskip, CminorSel_Sassign(XH, \{y}))"
  let check = (s : String, t : String) => {
    let tr = selection_test_stmt(s, kont="CminorSel_Sexit(0)")
    let proof = @tactics.prove(@common.tm("\{tr} == OK(\{t})"), @tactics.every(@list.List([
      @simp.rewrite_tac(@list.List([@compcert_backend.thm("selection_sel_stmt"), @compcert_backend.thm("bind")])),
      selection_if_reduce(),
      @simp.rewrite_tac(@list.List(["bind", "selection_sel_expr", "selection_sel_constant"].map(@compcert_backend.thm))),
    ])))
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
  check(branch, plain)
  check("Cminor_Sseq(\{branch}, Cminor_Sskip)", "CminorSel_Sseq(\{converted}, CminorSel_Sskip)")
  check("Cminor_Sloop(\{branch})", "CminorSel_Sloop(\{converted})")
  check("Cminor_Sblock(\{branch})", "CminorSel_Sblock(\{plain})")
}

///|
test "Selection finds a label inside a block and loop with the translated suffix pending" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let program = "(Mkprogram(NIL, NIL, XH) : Cminor_program)"
  let jump = "Cminor_Sgoto(XH)"
  let ret = "Cminor_Sreturn(NONE)"
  let s = "Cminor_Sloop(Cminor_Sblock(Cminor_Sseq(Cminor_Slabel(XH, \{jump}), \{ret})))"
  let tj = "CminorSel_Sgoto(XH)"
  let tr = "CminorSel_Sreturn(NONE)"
  let ts = "CminorSel_Sloop(CminorSel_Sblock(CminorSel_Sseq(CminorSel_Slabel(XH, \{tj}), \{tr})))"
  let k = "Cminor_Kseq(\{ret}, Cminor_Kblock(Cminor_Kseq(\{s}, Cminor_Kstop)))"
  let tk = "CminorSel_Kseq(\{tr}, CminorSel_Kblock(CminorSel_Kseq(\{ts}, CminorSel_Kstop)))"
  let lhs = "cminor_find_label(XH, \{s}, Cminor_Kstop)"
  let rhs = "cminorsel_find_label(XH, \{ts}, CminorSel_Kstop)"
  let defs = ["cminor_find_label", "cminorsel_find_label"]
  let compiled = selection_check_stmt("\{selection_test_stmt(s)} == OK(\{ts})", [])
  ignore(selection_check_stmt("\{lhs} == SOME((\{jump}, \{k})) && \{rhs} == SOME((\{tj}, \{tk}))", defs))
  let args = selection_test_options() + ", ptree_empty, pset_add(XH, pset_empty), (id : Positive) => Tint, " + program
  let theorem = @drule.match_mp(th("selection_find_label_commut"))(compiled)
  let step = @bool.specl(@list.List([program, "XH", "Cminor_Kstop", "CminorSel_Kstop"].map(tm)), theorem)
  let stop = @bool.conjuncts_rule(th("selection_match_cont_rules")).to_array()[2]
  let proof = @tactics.prove(tm(
    "selection_match_label(\{args}, SOME((\{jump}, \{k})), SOME((\{tj}, \{tk})))"),
    @tactics.every(@list.List([
      @tactics.mp_tac(step), @simp.rewrite_tac(@list.List(defs.map(th) + [stop])),
    ])))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}
