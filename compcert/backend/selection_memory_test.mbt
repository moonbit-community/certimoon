// Closed cases for Selection.v, SelectOp.vp and Op.v.
// See selection.mbt, selectop.mbt and op.mbt for the licenses.

///|
fn selection_memory_check(goal : String, names : Array[String]) -> Unit raise {
  let rules = names.map(@compcert_backend.thm)
  let proof = @tactics.prove(@common.tm(goal), @simp.rewrite_tac(@list.List(rules)))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}

///|
test "Selection keeps relocatable symbols and selects stack and indexed addresses" {
  @compcert_backend.load()
  let x = "CminorSel_Evar(XH)"
  let one = (t : String) => "CminorSel_Econs(\{t}, CminorSel_Enil)"
  let sym = "CminorSel_Eop(Oaddrsymbol(XH, word(7)), CminorSel_Enil)"
  let stack = "CminorSel_Eop(Oaddrstack(word(8)), CminorSel_Enil)"
  let indexed = "CminorSel_Eop(Oaddlimm(word(5)), \{one(x)})"
  let mode = (pic : String) => "((id : Positive) => \{pic})"
  let check = (goal : String) => selection_memory_check(goal, [
    "selection_load", "selection_store", "selectop_addressing", "ptrofs_of_int64", "integers_repr_unsigned",
  ])
  check("selection_load(\{mode("F")}, Mint32, \{sym}) == CminorSel_Eload(Mint32, Aglobal(XH, word(7)), CminorSel_Enil)")
  check("selection_load(\{mode("T")}, Mint32, \{sym}) == CminorSel_Eload(Mint32, Aindexed(integers_zero), \{one(sym)})")
  check("selection_store(\{mode("T")}, Mint32, \{stack}, \{x}) == CminorSel_Sstore(Mint32, Ainstack(word(8)), CminorSel_Enil, \{x})")
  check("selectop_addressing(\{mode("T")}, Mint64, \{indexed}) == (Aindexed(word(5)), \{one(x)})")
  check("selectop_addressing(\{mode("F")}, Mint32, \{x}) == (Aindexed(integers_zero), \{one(x)})")
}

///|
test "Selection respects builtin constraints, argument order and missing constraints" {
  @compcert_backend.load()
  let check = (goal : String) => selection_memory_check(goal, [
    "selection_sel_builtin_default", "selection_sel_builtin_res", "selection_sel_builtin_args",
    "selection_sel_builtin_arg", "selectop_builtin_arg", "builtin_arg_ok", "builtin_arg_ok_1", "builtin_constraints",
  ])
  let x = "CminorSel_Evar(XH)"
  let c = (n : Int) => "CminorSel_Eop(Ointconst(word(\{n})), CminorSel_Enil)"
  let pair = (a : String, b : String) => "CminorSel_Econs(\{a}, CminorSel_Econs(\{b}, CminorSel_Enil))"
  let addr = (op : String) => "CminorSel_Eop(\{op}(word(5)), CminorSel_Econs(\{x}, CminorSel_Enil))"
  let ptr = addr("Oaddlimm")
  let small = addr("Oaddimm")
  let add = "BA_addptr(BA(\{x}), BA_long(word(5)))"
  check("selection_sel_builtin_arg(\{small}, OK_addressing) == BA(\{small})")
  check("selection_sel_builtin_arg(\{ptr}, OK_addrstack) == BA(\{ptr})")
  check("selection_sel_builtin_arg(\{c(3)}, OK_const) == BA_int(word(3))")
  check("selection_sel_builtin_args(\{pair(ptr, c(7))}, [OK_addressing]) == [\{add}, BA(\{c(7)})]")
  check("selection_sel_builtin_default(NONE, EF_vstore(Mint32), \{pair(ptr, c(7))}) == " +
    "CminorSel_Sbuiltin(BR_none, EF_vstore(Mint32), [\{add}, BA(\{c(7)})])")
  let make = (h : String) => "CminorSel_Eop(Omakelong, \{pair(h, c(2))})"
  check("selection_sel_builtin_arg(\{make(c(1))}, OK_const) == BA_long(int64_ofwords(word(1), word(2)))")
  check("selection_sel_builtin_arg(\{make(x)}, OK_default) == BA_splitlong(BA(\{x}), BA(\{c(2)}))")
  let stack = "CminorSel_Eload(Mint32, Ainstack(word(9)), CminorSel_Enil)"
  check("selection_sel_builtin_arg(\{stack}, OK_all) == BA_loadstack(Mint32, word(9))")
  check("selection_sel_builtin_arg(\{stack}, OK_addressing) == BA(\{stack})")
}
