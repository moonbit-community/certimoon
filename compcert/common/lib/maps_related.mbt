// CompCert's lib/Maps.v (v3.18), Tree_Properties.of_list_related.
// ptree_of_list_related_rec is the local assertion REC, with the
// two initial maps made explicit for induction over list_forall2.

///|
fn prove_maps_ptree_related() -> Unit raise {
  let put = (ty : String) => "((m : Ptree_tree[\{ty}]) => (kv : (Positive, \{ty})) => ptree_set(FST(kv), SND(kv), m))"
  let keyed = "((a : (Positive, A)) => (b : (Positive, B)) => FST(a) == FST(b) && rel(SND(a), SND(b)))"
  let prefix = "∀ rel : (A, B) -> Bool, ∀ k : Positive, ∀ l1 : List[(Positive, A)], ∀ l2 : List[(Positive, B)], list_forall2(\{keyed}, l1, l2) → "
  let aux = lemma(
    "ptree_of_list_related_rec",
    prefix + "(∀ m1 : Ptree_tree[A], ∀ m2 : Ptree_tree[B], option_rel(rel, ptree_get(k, m1), ptree_get(k, m2)) → option_rel(rel, ptree_get(k, fold_left(\{put("A")}, l1, m1)), ptree_get(k, fold_left(\{put("B")}, l2, m2))))",
    seq([
      @tactics.gen_tac, @tactics.gen_tac, @tactics.match_mp_tac(thm("list_forall2_induct_at")),
      rw([thm("fold_left")]), strip(),
      @tactics.first_assum(@tactics.match_mp_tac),
      asm_rw([thm("ptree_gsspec")]), @class.cond_cases_tac,
      asm_simp([thm("option_rel_rules")]),
    ]),
  )
  let _ = lemma(
    "ptree_of_list_related",
    prefix + "option_rel(rel, ptree_get(k, ptree_of_list(l1)), ptree_get(k, ptree_of_list(l2)))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac), @tactics.disch_then(h => seq([
        rw([thm("ptree_of_list")]), @tactics.match_mp_tac(@drule.match_mp(aux)(h)),
        rw([thm("ptree_gempty"), thm("option_rel_rules")]),
      ])),
    ]),
  )
}
