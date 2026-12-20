// CompCert v3.18, backend/Selection.v and Selectionproof.v.
// See selection.mbt for the license.

///|
/// The external heuristic may inspect the approximate continuation.
let selection_if_heuristic : String =
  "(Positive, Cminor_expr, Cminor_expr, Cminor_expr, Typ, Cminorsel_stmt) -> Bool"

///|
let selection_if_params : String =
  "∀ reloc : (Positive) -> Bool, ∀ size : Bool, ∀ heuristic : \{selection_if_heuristic}, "

///|
fn define_selection_if() -> Unit raise {
  let ctx = selection_if_params +
    "∀ ki : Ptree_tree[Unit], ∀ env : \{cmty_te}, ∀ cond : Cminor_expr, "
  let base = "selection_if_conversion_base(reloc, size, heuristic, ki, env, cond, "
  def("selection_if_conversion_base", ctx + (
    #|∀ id : Positive, ∀ ifso : Cminor_expr, ∀ ifnot : Cminor_expr, ∀ kont : Cminorsel_stmt,
    $|\{base}id, ifso, ifnot, kont) ==
    #|  (if selectop_select_supported(env(id)) && cminortyping_is_known(ki, id) &&
    #|      cminortyping_safe_expr(ki, ifso) && cminortyping_safe_expr(ki, ifnot) &&
    #|      heuristic(id, cond, ifso, ifnot, env(id), kont) {
    #|    SOME(CminorSel_Sassign(id, selection_sel_select_expr(reloc, size, env(id), cond, ifso, ifnot)))
    #|  } else { NONE })
  ))
  def("selection_if_conversion", ctx + (
    #|∀ ifso : Cminor_stmt, ∀ ifnot : Cminor_stmt, ∀ kont : Cminorsel_stmt,
    #|selection_if_conversion(reloc, size, heuristic, ki, env, cond, ifso, ifnot, kont) ==
    #|  (match (selection_classify_stmt(ifso), selection_classify_stmt(ifnot)) {
    $|    (Selection_SCskip, Selection_SCassign(id, a)) => \{base}id, Cminor_Evar(id), a, kont);
    $|    (Selection_SCassign(id, a), Selection_SCskip) => \{base}id, a, Cminor_Evar(id), kont);
    #|    (Selection_SCassign(id1, a1), Selection_SCassign(id2, a2)) =>
    $|      if id1 == id2 { \{base}id1, a1, a2, kont) } else { NONE };
    #|    (c1, c2) => NONE
    #|  })
  ))
  def("selection_target_nolabel", (
    #|∀ s : Cminorsel_stmt, selection_target_nolabel(s) ==
    #|  (∀ lbl : Positive, ∀ k : Cminorsel_cont, cminorsel_find_label(lbl, s, k) == NONE)
  ))
}
