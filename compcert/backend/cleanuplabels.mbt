// CompCert's backend/CleanupLabels.v (v3.18), by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. Labelset is the shared pset over Ptree_tree[Unit]. HOL's
// ITLIST is Coq's List.fold_right for the jump table.

///|
fn define_cleanuplabels() -> Unit raise {
  let set = "Ptree_tree[Unit]"
  def(
    "cleanuplabels_add_label_branched_to",
    (
      $|∀ ls : \{set}, ∀ i : Linear_instruction,
      $|cleanuplabels_add_label_branched_to(ls, i) == (match i {
      $|  Linear_Lgoto(lbl) => pset_add(lbl, ls);
      $|  Linear_Lcond(cond, args, lbl) => pset_add(lbl, ls);
      $|  Linear_Ljumptable(arg, tbl) => ITLIST(pset_add, tbl, ls);
      $|  other => ls
      $|})
    ),
  )
  def(
    "cleanuplabels_labels_branched_to",
    "∀ c : Linear_code, cleanuplabels_labels_branched_to(c) == fold_left(cleanuplabels_add_label_branched_to, c, pset_empty)",
  )
  def(
    "cleanuplabels_remove_unused",
    (
      $|∀ bto : \{set}, ∀ i : Linear_instruction, ∀ k : Linear_code,
      $|cleanuplabels_remove_unused(bto, i, k) == (match i {
      $|  Linear_Llabel(lbl) => if pset_mem(lbl, bto) { CONS(i, k) } else { k };
      $|  other => CONS(i, k)
      $|})
    ),
  )
  def(
    "cleanuplabels_remove_unused_labels",
    "∀ bto : \{set}, ∀ c : Linear_code, cleanuplabels_remove_unused_labels(bto, c) == list_fold_right(cleanuplabels_remove_unused(bto), c, NIL)",
  )
  def(
    "cleanuplabels_cleanup_labels",
    "∀ c : Linear_code, cleanuplabels_cleanup_labels(c) == cleanuplabels_remove_unused_labels(cleanuplabels_labels_branched_to(c), c)",
  )
  def(
    "cleanuplabels_transf_function",
    "∀ f : Linear_function, cleanuplabels_transf_function(f) == Linear_Mkfunction(linear_fn_sig(f), linear_fn_stacksize(f), cleanuplabels_cleanup_labels(linear_fn_code(f)))",
  )
  def(
    "cleanuplabels_transf_fundef",
    "∀ f : Linear_fundef, cleanuplabels_transf_fundef(f) == transf_fundef(cleanuplabels_transf_function, f)",
  )
  def(
    "cleanuplabels_transf_program",
    "∀ p : Linear_program, cleanuplabels_transf_program(p) == transform_program(cleanuplabels_transf_fundef, p)",
  )
}
