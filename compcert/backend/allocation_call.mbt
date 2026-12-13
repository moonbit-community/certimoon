// CompCert v3.18, backend/Allocation.v lines 882–891 and 923–928,
// and backend/Allocproof.v lines 1319–1396 and 1459–1497.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. See LICENSE. The predicate tested by no_caller_saves is
// exactly callee_save_loc, applied to every equation in the set.

///|
fn define_allocation_call() -> Unit raise {
  def("allocation_no_caller_saves", (
    #|∀ e : Allocation_eqs, allocation_no_caller_saves(e) ==
    #|  ALL((q : Allocation_equation) => callee_save_loc(allocation_eloc(q)), e)
  ))
  def("allocation_ros_compatible_tailcall", (
    #|∀ ros : Sum[Mreg, Positive], allocation_ros_compatible_tailcall(ros) ==
    #|  (match ros { INL(r) => !is_callee_save(r); INR(id) => T })
  ))
}

///|
fn prove_allocation_call() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  lemma("allocation_return_regs_agree_callee_save", (
    #|∀ caller : Ltl_locset, ∀ callee : Ltl_locset, agree_callee_save(caller, ltl_return_regs(caller, callee))
  ), seq([
    rw([thm("agree_callee_save")]), gens,
    @tactics.thenl(cases_on("l", "Loc", "loc"), @list.List([
      @tactics.all_tac, cases_on("a0", "Slot", "slot"),
    ])),
    rw([thm("callee_save_loc"), thm("ltl_return_regs"), @ind_types.distinctness("slot")]),
    @tactics.disch_tac, kildall_asm_rw([]),
  ]))
  lemma("allocation_no_caller_saves_sound", (
    #|∀ e : Allocation_eqs, ∀ q : Allocation_equation, allocation_no_caller_saves(e) → MEM(q, e) →
    #|  callee_save_loc(allocation_eloc(q))
  ), seq([rw([thm("allocation_no_caller_saves"), @equal.gsym(@lists.thm("ALL_MEM"))]), op_meson([])]))
  for (word, value, law) in [("hiword", "v1", "hi"), ("loword", "v2", "lo")] {
    lemma("allocation_val_" + word + "_longofwords", (
      $|∀ v1 : Val, ∀ v2 : Val, val_lessdef(val_\{word}(val_longofwords(v1, v2)), \{value})
    ), seq([
      gens, cases_on("v1", "Val", "val"), cases_on("v2", "Val", "val"),
      rw([thm("val_longofwords"), thm("val_" + word), thm("int64_" + law + "_ofwords"), thm("val_lessdef_rules")]),
    ]))
  }
  lemma("allocation_find_function_tailcall", (
    #|∀ tge : Ltl_genv, ∀ ros : Sum[Mreg, Positive], ∀ ls1 : Ltl_locset, ∀ ls2 : Ltl_locset,
    #| allocation_ros_compatible_tailcall(ros) →
    #| ltl_find_function(tge, ros, ltl_return_regs(ls1, ls2)) == ltl_find_function(tge, ros, ls2)
  ), seq([
    gens, cases_on("ros", "Sum[Mreg, Positive]", "sum"),
    rw([thm("allocation_ros_compatible_tailcall"), thm("ltl_find_function"), thm("ltl_return_regs")]),
    @tactics.disch_tac, kildall_asm_rw([]),
  ]))
  prove_allocation_results()
  prove_allocation_arguments()
  prove_allocation_call_values()
  prove_allocation_function_return()
}
