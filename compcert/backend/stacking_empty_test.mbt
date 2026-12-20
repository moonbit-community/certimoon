// Closed starting memories for the Stacking prologue and epilogue.
// See stacking_frame.mbt for the license.

///|
fn stacking_empty_frame() -> @kernel.Thm raise {
  let th = @compcert_backend.thm
  let tm = @common.tm
  let empty = @simp.rewrite_rule(@list.List([th("mem_nextblock_empty"), th("mem_empty_inject_neutral")]))(
    @bool.spec(tm("mem_empty"), th("mem_neutral_inject")))
  let assertions = [
    "sepconj_pred", "minjection_pred", "globalenv_inject_pred", "sep_pure_assert_pred",
    "disjoint_footprint", "sepconj_footprint", "globalenv_inject_footprint", "sep_pure_assert_footprint",
  ].map(th)
  let globals = [
    "globalenv_preserved", "mem_flat_inj_some", "mem_nextblock_empty", "Ple_refl",
    "genv_find_symbol", "genv_find_funct_ptr", "genv_find_var_info", "genv_find_def",
    "genv_empty_genv_fields", "ptree_gempty",
  ].map(th)
  @tactics.prove(tm((
    #|m_pred(sepconj(minjection(mem_flat_inj(XH), mem_empty),
    #|  sepconj(globalenv_inject((genv_empty_genv(NIL) : Linear_genv), mem_flat_inj(XH)),
    #|    sep_pure_assert(T))), mem_empty)
  )), @tactics.every(@list.List([
    @simp.rewrite_tac(@list.List(assertions + [empty])),
    @tactics.exists_tac(tm("XH")),
    @simp.rewrite_tac(@list.List(globals + [@ind_types.distinctness("option")])),
    @meson.asm_meson_tac(@list.List([])),
  ])))
}
