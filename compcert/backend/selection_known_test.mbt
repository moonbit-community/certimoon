// Closed cases for Selection.v. See selection.mbt for the license.

///|
test "Selection recognizes select, fabs and fabsf only at the required arity" {
  @compcert_backend.load()
  let rules = ["selection_sel_known_builtin", "selectop_absf", "selectop_absfs"].map(@compcert_backend.thm)
  let check = (goal : String) => {
    let proof = @tactics.prove(@common.tm(goal), @simp.rewrite_tac(@list.List(rules)))
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
  let x = "CminorSel_Evar(XH)"
  let y = "CminorSel_Evar(XO(XH))"
  let z = "CminorSel_Evar(XI(XH))"
  let one = "CminorSel_Econs(\{x}, CminorSel_Enil)"
  let three = "CminorSel_Econs(\{x}, CminorSel_Econs(\{y}, CminorSel_Econs(\{z}, CminorSel_Enil)))"
  let known = (bf : String, args : String) => "selection_sel_known_builtin(BI_standard(\{bf}), \{args})"
  check("\{known("BI_select(Tfloat)", three)} == SOME(selection_sel_select(Tfloat, \{x}, \{y}, \{z}))")
  check("\{known("BI_select(Tint)", one)} == NONE")
  check("\{known("BI_fabs", one)} == SOME(CminorSel_Eop(Oabsf, \{one}))")
  check("\{known("BI_fabsf", one)} == SOME(CminorSel_Eop(Oabsfs, \{one}))")
  check("\{known("BI_fabs", three)} == NONE")
  check("\{known("BI_fabsf", "CminorSel_Enil")} == NONE")
  check("\{known("BI_fsqrt", one)} == NONE")
}

///|
test "Selection assigns, discards and falls back on builtin calls" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let name = @lib.coq_string("__builtin_sel")
  let sg = "standard_builtin_sig(BI_select(Tint))"
  let ef = "EF_builtin(\{name}, \{sg})"
  let runtime = "EF_runtime(\{name}, \{sg})"
  // Resolve the first entry of the actual standard builtin table.
  let lookup = @tactics.prove(@common.tm(
    "lookup_builtin_function(\{name}, \{sg}) == SOME(BI_standard(BI_select(Tint)))"),
    @tactics.every(@list.List([
      @simp.rewrite_tac(@list.List([th("lookup_builtin_function"), th("standard_builtin_table")])),
      @simp.pure_once_rewrite_tac(@list.List([th("lookup_builtin")])),
      @simp.rewrite_tac(@list.List([th("option_map")])),
    ])))
  let rules = [
    "selection_sel_builtin", "selection_sel_builtin_body", "selection_builtin_lookup",
    "selection_sel_exprlist", "selection_sel_expr", "selection_sel_known_builtin", "selection_sno_op",
  ].map(th) + [lookup]
  let check = (goal : String) => {
    let proof = @tactics.prove(@common.tm(goal), @simp.rewrite_tac(@list.List(rules)))
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
  let args = "[Cminor_Evar(XH), Cminor_Evar(XO(XH)), Cminor_Evar(XI(XH))]"
  let target = "selection_sel_select(Tint, CminorSel_Evar(XH), CminorSel_Evar(XO(XH)), CminorSel_Evar(XI(XH)))"
  let call = (dst : String, op : String, al : String) =>
    "selection_sel_builtin((id : Positive) => F, F, \{dst}, \{op}, \{al})"
  check("\{call("SOME(XH)", ef, args)} == CminorSel_Sassign(XH, \{target})")
  check("\{call("NONE", ef, args)} == CminorSel_Sseq(CminorSel_Sskip, CminorSel_Sskip)")
  let plain = (dst : String, op : String, al : String) =>
    "selection_sel_builtin_default(\{dst}, \{op}, selection_sel_exprlist((id : Positive) => F, F, \{al}))"
  check("\{call("SOME(XH)", ef, "NIL")} == \{plain("SOME(XH)", ef, "NIL")}")
  check("\{call("NONE", runtime, args)} == \{plain("NONE", runtime, args)}")
}

///|
/// Specialize the correctness theorem to both truth values. A defined
/// source result uniquely determines the selected expression's value.
test "Selection evaluates the nonzero and zero cases of the select builtin" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let ge = "(genv_empty_genv(NIL) : Cminorsel_genv)"
  let ctx = "\{ge}, Vundef, ptree_empty, mem_empty, NIL"
  let eval = "cminorsel_eval_expr(\{ctx}, "
  let rw = (rules : Array[@kernel.Thm]) => @simp.rewrite_tac(@list.List(rules))
  let (nil, cons) = @bool.conj_pair(th("cminorsel_eval_exprlist_rules"))
  let empty = @bool.specl(@list.List([
    ge, "Vundef", "(ptree_empty : Cminor_env)", "mem_empty", "(NIL : Cminorsel_letenv)",
  ].map(tm)), nil)
  let c = (n : String) => "CminorSel_Eop(Ointconst(\{n}), CminorSel_Enil)"
  let add = (n : String, tail : @kernel.Thm) => {
    let value = @tactics.prove(tm("\{eval}\{c(n)}, Vint(\{n}))"),
      rw([th("selectop_eval_nullary"), th("eval_operation"), th("eval_operation_with_symbols")]))
    @drule.match_mp(cons)(@bool.conj(value, tail))
  }
  let arms = add("word(11)", add("word(29)", empty))
  let bf = "BI_standard(BI_select(Tint))"
  for (n, answer) in [("integers_zero", "29"), ("integers_one", "11")] {
    let args = "CminorSel_Econs(\{c(n)}, CminorSel_Econs(\{c("word(11)")}, CminorSel_Econs(\{c("word(29)")}, CminorSel_Enil)))"
    let target = "selection_sel_select(Tint, \{c(n)}, \{c("word(11)")}, \{c("word(29)")})"
    let compiled = @tactics.prove(tm("selection_sel_known_builtin(\{bf}, \{args}) == SOME(\{target})"),
      rw([th("selection_sel_known_builtin")]))
    let vl = "[Vint(\{n}), Vint(word(11)), Vint(word(29))]"
    let v = "Vint(word(\{answer}))"
    let sem = @tactics.prove(tm("builtin_function_sem(\{bf}, \{vl}) == SOME(\{v})"),
      rw([th("builtin_function_sem"), th("standard_builtin_sem"), th("integers_one_not_zero"), th("val_normalize")]))
    let result = [compiled, add(n, arms), sem].fold(init=th("selection_eval_sel_known_builtin"),
      (rule, fact) => @drule.match_mp(rule)(fact))
    let exact = @simp.rewrite_rule(@list.List([th("val_lessdef_iff"), @ind_types.distinctness("val")]))(result)
    let proof = @tactics.prove(tm("\{eval}\{target}, \{v})"), @meson.meson_tac(@list.List([exact])))
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
}
