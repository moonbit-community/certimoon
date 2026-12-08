// Positive sets for Coq's FSetAVL.Make(OrderedPositive). CompCert's LGPL
// PTree supplies the representation and lookup laws. Only the operations
// and specification lemmas needed for CleanupLabels are included.

///|
fn define_pset() -> Unit raise {
  let set = "Ptree_tree[Unit]"
  let _ = def("pset_empty", "pset_empty == (ptree_empty : \{set})")
  let _ = def(
    "pset_add",
    "∀ x : Positive, ∀ s : \{set}, pset_add(x, s) == ptree_set(x, one, s)",
  )
  let _ = def(
    "pset_mem",
    "∀ x : Positive, ∀ s : \{set}, pset_mem(x, s) == !(ptree_get(x, s) == NONE)",
  )
  let _ = def(
    "pset_in",
    "∀ x : Positive, ∀ s : \{set}, pset_in(x, s) == pset_mem(x, s)",
  )
  let _ = def(
    "pset_subset",
    "∀ s : \{set}, ∀ s' : \{set}, pset_subset(s, s') == (∀ x : Positive, pset_in(x, s) → pset_in(x, s'))",
  )
}

///|
fn prove_pset() -> Unit raise {
  let set = "Ptree_tree[Unit]"
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let membership = [thm("pset_in"), thm("pset_mem"), thm("pset_add")]
  let _ = lemma(
    "pset_add_1",
    "∀ s : \{set}, ∀ x : Positive, ∀ y : Positive, x == y → pset_in(y, pset_add(x, s))",
    seq([gens, @tactics.disch_then(h => @tactics.subst1_tac(h)), rw(membership + [thm("ptree_gss"), @ind_types.distinctness("option")])]),
  )
  let _ = lemma(
    "pset_add_2",
    "∀ s : \{set}, ∀ x : Positive, ∀ y : Positive, pset_in(y, s) → pset_in(y, pset_add(x, s))",
    seq([
      gens, @tactics.thenl(@class.asm_cases_tac(tm("(y : Positive) == x")), @list.List([
        meson([thm("pset_add_1")]),
        @tactics.first_assum(h => rw(membership + [@decl.match_mp(thm("ptree_gso"))(h)])),
      ])),
    ]),
  )
  let _ = lemma(
    "pset_mem_1",
    "∀ s : \{set}, ∀ x : Positive, pset_in(x, s) → pset_mem(x, s) == T",
    rw([thm("pset_in")]),
  )
  let _ = lemma(
    "pset_mem_2",
    "∀ s : \{set}, ∀ x : Positive, pset_mem(x, s) == T → pset_in(x, s)",
    rw([thm("pset_in")]),
  )
}
