// Positive sets for Coq's FSetAVL.Make(OrderedPositive). CompCert's LGPL
// PTree supplies the representation and lookup laws. Only the operations
// and specification lemmas needed by CleanupLabels, Unusedglob and Linearize are included.
// Union folds add over the left trie. for_all checks the enumerated keys.
// pset_add_iff, pset_remove_iff and pset_union_iff expose the membership
// equations used by the FSet specification proofs.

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
        @tactics.first_assum(h => rw(membership + [@drule.match_mp(thm("ptree_gso"))(h)])),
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

///|
fn define_pset_operations() -> Unit raise {
  let set = "Ptree_tree[Unit]"
  let _ = def(
    "pset_remove",
    "∀ x : Positive, ∀ s : \{set}, pset_remove(x, s) == ptree_remove(x, s)",
  )
  let _ = def(
    "pset_union",
    "∀ s1 : \{set}, ∀ s2 : \{set}, pset_union(s1, s2) == ptree_fold((acc : \{set}) => (x : Positive) => (u : Unit) => pset_add(x, acc), s1, s2)",
  )
  let _ = def(
    "pset_for_all",
    "∀ f : (Positive) -> Bool, ∀ s : \{set}, pset_for_all(f, s) == ALL(f, MAP(FST, ptree_elements(s)))",
  )
}

///|
fn prove_pset_membership() -> Unit raise {
  let set = "Ptree_tree[Unit]"
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let mem = [thm("pset_in"), thm("pset_mem")]
  let split_keys = @class.asm_cases_tac(tm("(y : Positive) == x"))
  let add = lemma(
    "pset_add_iff",
    "∀ s : \{set}, ∀ x : Positive, ∀ y : Positive, pset_in(y, pset_add(x, s)) == (y == x || pset_in(y, s))",
    seq([gens, split_keys, asm_rw(mem + [thm("pset_add"), thm("ptree_gsspec"), @ind_types.distinctness("option")])]),
  )
  let _ = lemma(
    "pset_not_mem_iff",
    "∀ s : \{set}, ∀ x : Positive, (pset_mem(x, s) == F) == !pset_in(x, s)",
    rw([thm("pset_in")]),
  )
  let _ = lemma(
    "pset_empty_1",
    "∀ x : Positive, !pset_in(x, pset_empty)",
    rw(mem + [thm("pset_empty"), thm("ptree_gempty")]),
  )
  let _ = lemma(
    "pset_add_3",
    "∀ s : \{set}, ∀ x : Positive, ∀ y : Positive, !(x == y) → pset_in(y, pset_add(x, s)) → pset_in(y, s)",
    seq([rw([add]), meson([])]),
  )
  let rem = lemma(
    "pset_remove_iff",
    "∀ s : \{set}, ∀ x : Positive, ∀ y : Positive, pset_in(y, pset_remove(x, s)) == (!(y == x) && pset_in(y, s))",
    seq([gens, split_keys, asm_rw(mem + [thm("pset_remove"), thm("ptree_grspec")])]),
  )
  let _ = lemma(
    "pset_remove_1",
    "∀ s : \{set}, ∀ x : Positive, ∀ y : Positive, x == y → !pset_in(y, pset_remove(x, s))",
    seq([rw([rem]), meson([])]),
  )
  let _ = lemma(
    "pset_remove_2",
    "∀ s : \{set}, ∀ x : Positive, ∀ y : Positive, !(x == y) → pset_in(y, s) → pset_in(y, pset_remove(x, s))",
    seq([rw([rem]), meson([])]),
  )
  let _ = lemma(
    "pset_remove_3",
    "∀ s : \{set}, ∀ x : Positive, ∀ y : Positive, pset_in(y, pset_remove(x, s)) → pset_in(y, s)",
    seq([rw([rem]), meson([])]),
  )
  let fold_add = lemma(
    "pset_fold_add",
    "∀ l : List[(Positive, Unit)], ∀ s : \{set}, ∀ x : Positive, pset_in(x, fold_left((acc : \{set}) => (kv : (Positive, Unit)) => pset_add(FST(kv), acc), l, s)) == (MEM(x, MAP(FST, l)) || pset_in(x, s))",
    seq([
      @lists.list_induct_tac,
      asm_rw([thm("fold_left"), @lists.thm("MAP"), @lists.thm("MEM"), add]),
      meson([]),
    ]),
  )
  let keys = lemma(
    "pset_elements_keys",
    "∀ s : \{set}, ∀ x : Positive, MEM(x, MAP(FST, ptree_elements(s))) == pset_in(x, s)",
    seq([
      rw([@lists.thm("MEM_MAP")] + mem),
      gens,
      @tactics.thenl(@tactics.eq_tac, @list.List([
        seq([
          @tactics.disch_then(@tactics.choose_then(h => {
            let key = @bool.conjunct2(h)
            let kv = @kernel.rand(@kernel.rand(@kernel.concl(key)))
            seq([
              @tactics.mp_tac(h),
              @tactics.struct_cases_tac(@bool.ispec(kv, @pair.thm("PAIR_SURJECTIVE"))),
              rw([@pair.thm("FST")]),
              meson([thm("ptree_elements_complete"), @ind_types.distinctness("option")]),
            ])
          })),
        ]),
        seq([
          @tactics.disj_cases_tac(@bool.ispec(tm("ptree_get((x : Positive), (s : \{set}))"), @ind_types.cases("option"))),
          meson([thm("ptree_elements_correct"), @pair.thm("FST")]),
        ]),
      ])),
    ]),
  )
  let _ = lemma(
    "pset_for_all_1",
    "∀ s : \{set}, ∀ f : (Positive) -> Bool, (∀ x : Positive, pset_in(x, s) → f(x)) → pset_for_all(f, s) == T",
    rw([thm("pset_for_all"), @equal.gsym(@lists.thm("ALL_MEM")), keys]),
  )
  let _ = lemma(
    "pset_for_all_2",
    "∀ s : \{set}, ∀ f : (Positive) -> Bool, pset_for_all(f, s) == T → (∀ x : Positive, pset_in(x, s) → f(x))",
    rw([thm("pset_for_all"), @equal.gsym(@lists.thm("ALL_MEM")), keys]),
  )
  let union = lemma(
    "pset_union_iff",
    "∀ s1 : \{set}, ∀ s2 : \{set}, ∀ x : Positive, pset_in(x, pset_union(s1, s2)) == (pset_in(x, s1) || pset_in(x, s2))",
    rw([thm("pset_union"), thm("ptree_fold_spec"), fold_add, keys]),
  )
  let _ = lemma(
    "pset_union_1",
    "∀ s1 : \{set}, ∀ s2 : \{set}, ∀ x : Positive, pset_in(x, pset_union(s1, s2)) → pset_in(x, s1) || pset_in(x, s2)",
    rw([union]),
  )
  let _ = lemma(
    "pset_union_2",
    "∀ s1 : \{set}, ∀ s2 : \{set}, ∀ x : Positive, pset_in(x, s1) → pset_in(x, pset_union(s1, s2))",
    seq([rw([union]), meson([])]),
  )
  let _ = lemma(
    "pset_union_3",
    "∀ s1 : \{set}, ∀ s2 : \{set}, ∀ x : Positive, pset_in(x, s2) → pset_in(x, pset_union(s1, s2))",
    seq([rw([union]), meson([])]),
  )
}
