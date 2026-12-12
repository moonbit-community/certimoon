// Selection.v, load and store, and the corresponding cases of
// Selectionproof.v. See selection.mbt for the license.

///|
fn define_selection_memory() -> Unit raise {
  let params = "∀ reloc : (Positive) -> Bool, ∀ chunk : Memory_chunk, ∀ a : Cminorsel_expr, "
  let mode = "selectop_addressing(reloc, chunk, a)"
  def("selection_load", params +
    "selection_load(reloc, chunk, a) == CminorSel_Eload(chunk, FST(\{mode}), SND(\{mode}))")
  def("selection_store", params + "∀ b : Cminorsel_expr, " +
    "selection_store(reloc, chunk, a, b) == CminorSel_Sstore(chunk, FST(\{mode}), SND(\{mode}), b)")
}

///|
fn prove_selection_memory() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  // A successful memory access forces the address to be a pointer.
  let access = (name : String, le : String, rule : @kernel.Thm) => {
    let fail = rw([thm("mem_" + name + "v"), @ind_types.distinctness("option")])
    let addr = @bool.ispecl(@list.List([
      "(ge : Cminorsel_genv)", "(sp : Val)", "(e : Cminor_env)", "(m : Mem)", le,
      "(reloc : (Positive) -> Bool)", "(chunk : Memory_chunk)", "(a : Cminorsel_expr)",
    ].map(@common.tm)), thm("selectop_eval_addressing"))
    let ptr = seq([
      rw([thm("selection_" + name)]), @tactics.disch_then(h =>
        @tactics.choose_then(@tactics.strip_assume_tac)(@drule.match_mp(addr)(h))),
      @tactics.repeat_tac(@tactics.disch_tac), @tactics.match_mp_tac(rule), op_meson([]),
    ])
    seq([gens, @tactics.thenl(cases_on("p", "Val", "val"), @list.List([fail, fail, fail, fail, fail, ptr]))])
  }
  let params = "∀ reloc : (Positive) -> Bool, ∀ chunk : Memory_chunk, ∀ a : Cminorsel_expr, ∀ p : Val, "
  let load = @bool.conjuncts_rule(thm("cminorsel_eval_expr_rules")).to_array()[2]
  let store = @bool.conjuncts_rule(thm("cminorsel_step_rules")).to_array()[4]
  lemma("selection_eval_load", cminorsel_eval_context + params + (
    #|∀ v : Val, cminorsel_eval_expr(ge, sp, e, m, le, a, p) → mem_loadv(chunk, m, p) == SOME(v) →
    #|  cminorsel_eval_expr(ge, sp, e, m, le, selection_load(reloc, chunk, a), v)
  ), access("load", "(le : Cminorsel_letenv)", load))
  lemma("selection_eval_store", selectop_ctx + params + (
    #|∀ b : Cminorsel_expr, ∀ v : Val, ∀ f : Cminorsel_function, ∀ k : Cminorsel_cont, ∀ m' : Mem,
    #|cminorsel_eval_expr(ge, sp, e, m, NIL, a, p) → cminorsel_eval_expr(ge, sp, e, m, NIL, b, v) →
    #|mem_storev(chunk, m, p, v) == SOME(m') →
    #|  cminorsel_step(ge, CminorSel_State(f, selection_store(reloc, chunk, a, b), k, sp, e, m), NIL,
    #|    CminorSel_State(f, CminorSel_Sskip, k, sp, e, m'))
  ), access("store", "(NIL : Cminorsel_letenv)", store))
}
