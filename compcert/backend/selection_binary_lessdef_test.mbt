// CompCert v3.18, backend/Selectionproof.v, eval_binop_lessdef.
// See selection.mbt for the license.

///|
test "Selection preserves a comparison of valid pointers to distinct blocks under extension" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let op = "Cminor_Ocmplu(Ceq)"
  let a = "Vptr(XH, integers_zero)"
  let b = "Vptr(XO(XH), integers_zero)"
  let v = "val_of_bool(F)"
  let args = [op, a, a, b, b, v, "(m : Mem)", "(m' : Mem)"]
  let step = @bool.specl(@list.List(args.map(tm)), th("selection_eval_binop_lessdef"))
  let same = @bool.conjunct1(th("val_lessdef_rules"))
  let goal = tm((
    $|∀ m : Mem, ∀ m' : Mem,
    $|mem_valid_pointer(m, XH, int_of_num(0)) → mem_valid_pointer(m, XO(XH), int_of_num(0)) →
    $|mem_extends(m, m') →
    $|  (∃ r : Val, cminor_eval_binop(\{op}, \{a}, \{b}, m') == SOME(r) && val_lessdef(\{v}, r))
  ))
  let proof = @tactics.prove(goal, @tactics.every(@list.List([
    @tactics.gen_tac, @tactics.gen_tac, @tactics.disch_tac, @tactics.disch_tac,
    @tactics.subgoal_then(@basics.dest_imp(@kernel.concl(step)).0, ev => {
      let left = @bool.mp(@bool.mp(step, ev), @bool.spec(tm(a), same))
      @tactics.accept_tac(@bool.mp(left, @bool.spec(tm(b), same)))
    }),
    @simp.asm_rewrite_tac(@list.List([
      th("cminor_eval_binop"), th("val_cmplu"), th("val_cmplu_bool"), th("archi_ptr64"),
      @ind_types.distinctness("positive"), th("integers_unsigned_zero"),
      th("val_cmp_different_blocks"), th("option_map"),
    ])),
  ])))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}
