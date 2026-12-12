// NodeSetForward and NodeSetBackward from CompCert's backend/Kildall.v.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. Both share PHeap's empty, insert, membership and all_nodes
// operations. The two pick operations choose opposite extrema.

///|
fn define_kildall_nodesets() -> Unit raise {
  def("kildall_nodeset_all_nodes",
    "∀ code : Ptree_tree[I], kildall_nodeset_all_nodes(code) == ptree_fold((s : Pheap_t) => (pc : Positive) => (instr : I) => pheap_insert(pc, s), code, pheap_empty)")
  for (direction, extreme) in [("forward", "max"), ("backward", "min")] {
    def("kildall_nodeset_" + direction + "_pick",
      "∀ s : Pheap_t, kildall_nodeset_\{direction}_pick(s) == (match pheap_find\{extreme}(s) { NONE => NONE; SOME(n) => SOME((n, pheap_delete\{extreme}(s))) })")
  }
}

///|
fn prove_kildall_nodesets() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let opt = [@ind_types.distinctness("option"), @ind_types.injectivity("option")]
  let insert = thm("pheap_in_insert")
  let empty = thm("pheap_in_empty")
  lemma("kildall_nodeset_empty_spec", "∀ n : Positive, !pheap_in(n, pheap_empty)",
    @tactics.match_accept_tac(empty))
  lemma("kildall_nodeset_add_spec",
    "∀ n : Positive, ∀ n' : Positive, ∀ s : Pheap_t, pheap_in(n', pheap_insert(n, s)) == (n == n' || pheap_in(n', s))",
    seq([rw([insert]), op_meson([])]))
  let fold = "fold_left((s : Pheap_t) => (kv : (Positive, I)) => pheap_insert(FST(kv), s), l, s)"
  lemma("kildall_nodeset_fold_add",
    "∀ l : List[(Positive, I)], ∀ s : Pheap_t, ∀ n : Positive, pheap_in(n, \{fold}) == (MEM(n, MAP(FST, l)) || pheap_in(n, s))",
    seq([@lists.list_induct_tac,
      kildall_asm_rw([thm("fold_left"), @lists.thm("MEM"), @lists.thm("MAP"), insert]),
      op_meson([])]))
  lemma("kildall_nodeset_all_nodes_spec",
    "∀ code : Ptree_tree[I], ∀ n : Positive, ∀ instr : I, ptree_get(n, code) == SOME(instr) → pheap_in(n, kildall_nodeset_all_nodes(code))",
    seq([
      rw([thm("kildall_nodeset_all_nodes"), thm("ptree_fold_spec"), thm("kildall_nodeset_fold_add"), empty, @lists.thm("MEM_MAP")]),
      gens, @tactics.disch_tac,
      @tactics.exists_tac(@common.tm("((n : Positive), (instr : I))")),
      rw([@pair.thm("FST")]), op_meson([thm("ptree_elements_correct")]),
    ]))
  for (direction, extreme) in [("forward", "max"), ("backward", "min")] {
    let prefix = "kildall_nodeset_" + direction
    let pick = prefix + "_pick"
    let eqs = [thm(pick), @pair.thm("PAIR_EQ")] + opt
    let cases = kildall_split("pheap_find\{extreme}((s : Pheap_t))", "option")
    lemma(prefix + "_pick_none",
      "∀ s : Pheap_t, ∀ n : Positive, \{pick}(s) == NONE → !pheap_in(n, s)",
      seq([gens, cases, kildall_asm_rw(eqs), op_meson([thm("pheap_find" + extreme + "_empty")])]))
    lemma(prefix + "_pick_some",
      "∀ s : Pheap_t, ∀ n : Positive, ∀ s' : Pheap_t, \{pick}(s) == SOME((n, s')) → (∀ n' : Positive, pheap_in(n', s) == (n == n' || pheap_in(n', s')))",
      seq([gens, cases, kildall_asm_rw(eqs), @tactics.strip_tac, subst_vars(),
        op_meson([thm("pheap_in_delete" + extreme)])]))
    lemma(prefix,
      "kildall_node_set(pheap_empty, pheap_insert, \{pick}, (kildall_nodeset_all_nodes : (Ptree_tree[I]) -> Pheap_t), pheap_in)",
      seq([
        rw([thm("kildall_node_set"), thm("kildall_nodeset_empty_spec"), thm(prefix + "_pick_none"),
          thm(prefix + "_pick_some"), thm("kildall_nodeset_all_nodes_spec"), thm("kildall_nodeset_add_spec")]),
        op_meson([]),
      ]))
  }
}
