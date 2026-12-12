// CompCert's lib/Maps.v (v3.18), elements_correct and elements_complete.
// ptree_xelements'_member proves both induction directions at once, on
// the canonical seven-constructor tree and with an arbitrary accumulator.
// prev_append(i, j) is Coq's prev (prev_append j i) by prev_append_prev.

///|
fn prove_maps_elements() -> Unit raise {
  let pos_exists = @tactics.prove(
    tm("∀ p : (Positive) -> Bool, (∃ j : Positive, p(j)) == (p(XH) || (∃ u : Positive, p(XO(u))) || (∃ u : Positive, p(XI(u))))"),
    meson([@ind_types.cases("positive")]),
  )
  let member_th = lemma(
    "ptree_xelements'_member",
    "∀ m : Ptree_tree'[A], ∀ i : Positive, ∀ tail : List[(Positive, A)], ∀ k : Positive, ∀ v : A, MEM((k, v), ptree_xelements'(m, i, tail)) == (MEM((k, v), tail) || (∃ j : Positive, k == prev_append(i, j) && ptree_get'(j, m) == SOME(v)))",
    seq([
      induct(thm("ptree_tree'_induct")),
      @tactics.conv_tac(@equal.rand_conv(@equal.rand_conv(@simp.once_rewrite_conv(ths([pos_exists]))))),
      asm_rw([thm("ptree_xelements'"), thm("ptree_get'"), thm("prev"), thm("prev_append"),
        @lists.thm("MEM"), @pair.thm("PAIR_EQ"), @ind_types.injectivity("option"), @ind_types.distinctness("option")]),
      meson([]),
    ]),
  )
  let cases = @tactics.struct_cases_tac(@bool.ispec(tm("(m : Ptree_tree[A])"), @ind_types.cases("ptree_tree")))
  let membership = seq([
    @tactics.repeat_tac(@tactics.gen_tac), cases,
    rw([thm("ptree_get"), thm("ptree_elements"), member_th, thm("prev_append"), @lists.thm("MEM"), @ind_types.distinctness("option")]),
    meson([]),
  ])
  let _ = lemma(
    "ptree_elements_correct",
    "∀ m : Ptree_tree[A], ∀ i : Positive, ∀ v : A, ptree_get(i, m) == SOME(v) → MEM((i, v), ptree_elements(m))",
    membership,
  )
  let _ = lemma(
    "ptree_elements_complete",
    "∀ m : Ptree_tree[A], ∀ i : Positive, ∀ v : A, MEM((i, v), ptree_elements(m)) → ptree_get(i, m) == SOME(v)",
    membership,
  )
}
