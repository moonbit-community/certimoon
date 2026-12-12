// Closed instruction selection examples for the RV64 target.
// See selectop.mbt and selection.mbt for the licenses.

///|
test "SelectOp negates only the integer comparisons that need swapping" {
  @compcert_backend.load()
  let rules = [
    "selectop_select", "selectop_select_supported", "selectop_select_swap",
    "negate_condition", "negate_comparison", "archi_ptr64",
  ].map(@compcert_backend.thm) + [@ind_types.distinctness("comparison")]
  let check = (goal : String) => {
    let proof = @tactics.prove(@common.tm(goal), @simp.rewrite_tac(@list.List(rules)))
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
  check("selectop_select_supported(Tint) && selectop_select_supported(Tlong)")
  check("!selectop_select_supported(Tfloat) && !selectop_select_supported(Tsingle)")
  let x = "CminorSel_Evar(XH)"
  let y = "CminorSel_Evar(XO(XH))"
  let args = (a : String, b : String) => "CminorSel_Econs(\{a}, CminorSel_Econs(\{b}, CminorSel_Enil))"
  let vl = args(x, y)
  let result = (c : String, a : String, b : String) =>
    "CminorSel_Eop(Osel(\{c}, Tlong), CminorSel_Econs(\{a}, CminorSel_Econs(\{b}, \{vl})))"
  let select = (c : String) => "selectop_select(Tlong, \{c}, \{vl}, \{x}, \{y})"
  check(select("Ccomplu(Cge)") + " == " + result("Ccomplu(Clt)", y, x))
  check(select("Ccomp(Cle)") + " == " + result("Ccomp(Cgt)", y, x))
  check(select("Ccompu(Cne)") + " == " + result("Ccompu(Cne)", x, y))
  check(select("Ccompf(Cle)") + " == " + result("Ccompf(Cle)", x, y))
}

///|
test "SelectOp evaluates a selection over translated Cminor constants" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let ge = "(genv_empty_genv(NIL) : Cminor_genv)"
  let tge = "(genv_empty_genv(NIL) : Cminorsel_genv)"
  let rw = (rules : Array[@kernel.Thm]) => @simp.rewrite_tac(@list.List(rules))
  let symbols = @tactics.prove(tm(
    "∀ id : Positive, genv_find_symbol(\{tge}, id) == genv_find_symbol(\{ge}, id)"),
    rw([th("genv_find_symbol"), th("genv_empty_genv_fields")]))
  let constant = @bool.mp(@bool.ispecl(@list.List([tm(ge), tm(tge)]), th("selection_sel_constant_correct")), symbols)
  let c = (n : Int) => "Cminor_Ointconst(word(\{n}))"
  let a = (n : Int) => "selection_sel_constant(\{c(n)})"
  let v = (n : Int) => "Vint(word(\{n}))"
  let env = tm("(ptree_empty : Cminor_env)")
  let le = tm("(NIL : Cminorsel_letenv)")
  let ctx = [tm("Vundef"), env, tm("mem_empty"), le]
  let operand = (n : Int) => {
    let specialize = @bool.ispecl(@list.List(ctx + [tm(c(n)), tm(v(n))]), constant)
    let eval = @tactics.prove(tm("cminor_eval_constant(\{ge}, Vundef, \{c(n)}) == SOME(\{v(n)})"),
      rw([th("cminor_eval_constant")]))
    @bool.mp(specialize, eval)
  }
  let (nil, cons) = @bool.conj_pair(th("cminorsel_eval_exprlist_rules"))
  let empty = @bool.ispecl(@list.List([tm(tge)] + ctx), nil)
  let al = "CminorSel_Econs(\{a(3)}, CminorSel_Enil)"
  let values = "[\{v(3)}]"
  let args = @drule.match_mp(cons)(@bool.conj(operand(3), empty))
  let cond = "Ccompimm(Cge, word(2))"
  let step = @bool.ispecl(@list.List([tm(tge)] + ctx + [
    tm("Tint"), tm(cond), tm(al), tm(values), tm(a(11)), tm(v(11)), tm(a(29)), tm(v(29)),
  ]), th("selectop_eval_select"))
  let supported = @tactics.prove(tm("selectop_select_supported(Tint)"), rw([th("selectop_select_supported")]))
  let result = @bool.mp(@bool.mp(@bool.mp(@bool.mp(step, supported), args), operand(11)), operand(29))
  let target = "selectop_select(Tint, \{cond}, \{al}, \{a(11)}, \{a(29)})"
  let expected = @common.tm((
    $|∃ r : Val, cminorsel_eval_expr(\{tge}, Vundef, ptree_empty, mem_empty, NIL, \{target}, r) &&
    $|  val_lessdef(val_select(eval_condition(\{cond}, \{values}, mem_empty), \{v(11)}, \{v(29)}, Tint), r)
  ))
  assert_true(@basics.aconv(@kernel.concl(result), expected))
  assert_true(@kernel.hyp(result).is_empty())
  assert_true(@kernel.frees(@kernel.concl(result)).is_empty())
}
