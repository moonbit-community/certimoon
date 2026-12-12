// CompCert's lib/Heaps.v (v3.18), by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the LGPL, version 2.1 or later.
// SplayHeapSet is specialized to OrderedPositive (PHeap). R's Empty and
// Node are HeapEmpty and HeapNode. Comparisons use equality and plt.
// The Program definitions wrap the raw heap in the Pheap_t subtype.
// pheap_heap_size is a termination measure for recursion on grandchildren.
// pheap_children and pheap_heap_induct_children strengthen ordinary heap
// induction with the hypotheses for those grandchildren. The _aux lemmas
// put the induction variable first. pheap_r_plt_branches recovers the
// greater-than fact from the two failed tests. The subtype's _rep lemmas
// expose the equations after erasing the BST proof.

///|
fn pheap_recursive(name : String, ty : String, equations : String, order : String, size : @kernel.Thm) -> Unit raise {
  let (f, body) = @basics.dest_exists(tm("∃ \{name} : \{ty}, " + equations))
  let closed = @bool.list_mk_conj(@basics.conjuncts(body).map(clause =>
    @bool.list_mk_forall(@kernel.frees(clause).filter(v => v != f), clause)))
  let existence = @define.pure_prove_recursive_function_exists(@bool.mk_exists(f, closed))
  let premises = @kernel.hyp(existence).to_array()
  guard premises.length() == 1 else { raise Failure("heap recursion has additional premises: " + name) }
  let justified = @tactics.prove(premises[0], seq([
    @tactics.exists_tac(tm(order)),
    rw([@wf.thm("WF_MEASURE"), @wf.thm("MEASURE"), @pair.thm("SND"), size]),
    @tactics.repeat_tac(@tactics.conj_tac),
    @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.try_tac(@tactics.disch_tac),
    @int.asm_arith_tac,
  ]))
  let law = @nums.new_specification(@list.List([name]))(@bool.prove_hyp(justified, existence))
  record(name, law, kind="definition")
}

///|
fn define_heaps_raw() -> Unit raise {
  let h = "Pheap_heap"
  let _ = datatype("pheap_heap", "enum Pheap_heap { HeapEmpty; HeapNode(Pheap_heap, Positive, Pheap_heap) }")
  let _ = def("pheap_r_in",
    (
      $|(pheap_r_in : (Positive, \{h}) -> Bool)(x, HeapEmpty) == F &&
      $|pheap_r_in(x, HeapNode(a, y, b)) == (pheap_r_in(x, a) || x == y || pheap_r_in(x, b))
    ))
  let _ = def("pheap_r_lt_heap",
    (
      $|(pheap_r_lt_heap : (\{h}, Positive) -> Bool)(HeapEmpty, x) == T &&
      $|pheap_r_lt_heap(HeapNode(a, y, b), x) == (pheap_r_lt_heap(a, x) && plt(y, x) && pheap_r_lt_heap(b, x))
    ))
  let _ = def("pheap_r_gt_heap",
    (
      $|(pheap_r_gt_heap : (\{h}, Positive) -> Bool)(HeapEmpty, x) == T &&
      $|pheap_r_gt_heap(HeapNode(a, y, b), x) == (pheap_r_gt_heap(a, x) && plt(x, y) && pheap_r_gt_heap(b, x))
    ))
  let _ = def("pheap_r_bst",
    (
      $|pheap_r_bst(HeapEmpty) == T &&
      $|pheap_r_bst(HeapNode(a, x, b)) == (pheap_r_bst(a) && pheap_r_bst(b) && pheap_r_lt_heap(a, x) && pheap_r_gt_heap(b, x))
    ))
  let _ = def("pheap_r_le", "∀ x : Positive, ∀ y : Positive, pheap_r_le(x, y) == (x == y || plt(x, y))")
  // Split the two children on the left of the equations so their
  // grandchildren are visible to the termination prover.
  let right = (
    $|if y == p { (HeapNode(a, x, b1), b2) } else {
    $|  if plt(y, p) {
    $|    LET((parts : (Pheap_heap, Pheap_heap)) => (HeapNode(HeapNode(a, x, b1), y, FST(parts)), SND(parts)), pheap_r_partition(p, b2))
    $|  } else {
    $|    LET((parts : (Pheap_heap, Pheap_heap)) => (HeapNode(a, x, FST(parts)), HeapNode(SND(parts), y, b2)), pheap_r_partition(p, b1))
    $|  }
    $|}
  )
  let left = (
    $|if z == p { (a1, HeapNode(a2, x, b)) } else {
    $|  if plt(z, p) {
    $|    LET((parts : (Pheap_heap, Pheap_heap)) => (HeapNode(a1, z, FST(parts)), HeapNode(SND(parts), x, b)), pheap_r_partition(p, a2))
    $|  } else {
    $|    LET((parts : (Pheap_heap, Pheap_heap)) => (FST(parts), HeapNode(SND(parts), z, HeapNode(a2, x, b))), pheap_r_partition(p, a1))
    $|  }
    $|}
  )
  let equations = ["(pheap_r_partition : (Positive, \{h}) -> (\{h}, \{h}))(p, HeapEmpty) == (HeapEmpty, HeapEmpty)"]
  for a in ["HeapEmpty", "HeapNode(a1, z, a2)"] {
    for b in ["HeapEmpty", "HeapNode(b1, y, b2)"] {
      let smaller = if b == "HeapEmpty" { "(HeapNode(a, x, HeapEmpty), HeapEmpty)" } else { right }
      let larger = if a == "HeapEmpty" { "(HeapEmpty, HeapNode(HeapEmpty, x, b))" } else { left }
      let rhs = "if x == p { (a, b) } else { if plt(x, p) { \{smaller} } else { \{larger} } }"
      let expanded = rhs.replace_all(old="(a,", new="(\{a},").replace_all(old=", b)", new=", \{b})")
      equations.push("pheap_r_partition(p, HeapNode(\{a}, x, \{b})) == (\{expanded})")
    }
  }
  let size = def("pheap_heap_size",
    "pheap_heap_size(HeapEmpty) == 0 && pheap_heap_size(HeapNode(a, x, b)) == SUC(pheap_heap_size(a) + pheap_heap_size(b))")
  pheap_recursive("pheap_r_partition", "(Positive, \{h}) -> (\{h}, \{h})",
    equations.join(" && "), "MEASURE((ph : (Positive, \{h})) => pheap_heap_size(SND(ph)))", size)
  let _ = def("pheap_r_insert",
    (
      $|∀ x : Positive, ∀ h : \{h}, pheap_r_insert(x, h) ==
      $|LET((parts : (Pheap_heap, Pheap_heap)) => HeapNode(FST(parts), x, SND(parts)), pheap_r_partition(x, h))
    ))
  pheap_recursive("pheap_r_findmin", "(\{h}) -> Option[Positive]",
    (
      $|pheap_r_findmin(HeapEmpty) == (NONE : Option[Positive]) &&
      $|pheap_r_findmin(HeapNode(HeapEmpty, x, b)) == SOME(x) &&
      $|pheap_r_findmin(HeapNode(HeapNode(a, z, c), x, b)) == pheap_r_findmin(HeapNode(a, z, c))
    ), "MEASURE(pheap_heap_size)", size)
  pheap_recursive("pheap_r_findmax", "(\{h}) -> Option[Positive]",
    (
      $|pheap_r_findmax(HeapEmpty) == (NONE : Option[Positive]) &&
      $|pheap_r_findmax(HeapNode(a, x, HeapEmpty)) == SOME(x) &&
      $|pheap_r_findmax(HeapNode(a, x, HeapNode(b, y, c))) == pheap_r_findmax(HeapNode(b, y, c))
    ), "MEASURE(pheap_heap_size)", size)
  pheap_recursive("pheap_r_deletemin", "(\{h}) -> \{h}",
    (
      $|pheap_r_deletemin(HeapEmpty) == HeapEmpty &&
      $|pheap_r_deletemin(HeapNode(HeapEmpty, x, b)) == b &&
      $|pheap_r_deletemin(HeapNode(HeapNode(HeapEmpty, x, b), y, c)) == HeapNode(b, y, c) &&
      $|pheap_r_deletemin(HeapNode(HeapNode(HeapNode(a, w, d), x, b), y, c)) ==
      $|HeapNode(pheap_r_deletemin(HeapNode(a, w, d)), x, HeapNode(b, y, c))
    ), "MEASURE(pheap_heap_size)", size)
  pheap_recursive("pheap_r_deletemax", "(\{h}) -> \{h}",
    (
      $|pheap_r_deletemax(HeapEmpty) == HeapEmpty &&
      $|pheap_r_deletemax(HeapNode(a, x, HeapEmpty)) == a &&
      $|pheap_r_deletemax(HeapNode(a, x, HeapNode(b, y, HeapEmpty))) == HeapNode(a, x, b) &&
      $|pheap_r_deletemax(HeapNode(a, x, HeapNode(b, y, HeapNode(c, w, d)))) ==
      $|HeapNode(HeapNode(a, x, b), y, pheap_r_deletemax(HeapNode(c, w, d)))
    ), "MEASURE(pheap_heap_size)", size)
}

///|
fn pheap_cases(v : String, left : String, key : String, right : String) -> @tactics.Tactic raise {
  let cases = @bool.spec(tm("(\{v} : Pheap_heap)"), @ind_types.cases("pheap_heap"))
  let subst : @tactics.ThmTactic = eq => @tactics.subst_all_tac(eq)
  let node = @tactics.x_choose_then(tm("(\{left} : Pheap_heap)"))(
    @tactics.x_choose_then(tm("(\{key} : Positive)"))(
      @tactics.x_choose_then(tm("(\{right} : Pheap_heap)"))(subst)))
  @tactics.disj_cases_then2(subst, node)(cases)
}

///|
fn prove_heaps_partition() -> Unit raise {
  let h = "Pheap_heap"
  let pairs = [@pair.thm("FST"), @pair.thm("SND"), @pair.thm("LET_DEF")]
  let membership = thm("pheap_r_in")
  let lt = thm("pheap_r_lt_heap")
  let gt = thm("pheap_r_gt_heap")
  let bst = thm("pheap_r_bst")
  let le = thm("pheap_r_le")
  let partition = thm("pheap_r_partition")
  let trans = thm("Plt_trans")
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let bounds = [
    ("le_lt_trans", "pheap_r_le(x, y) → plt(y, z) → plt(x, z)"),
    ("lt_le_trans", "plt(x, y) → pheap_r_le(y, z) → plt(x, z)"),
    ("le_trans", "pheap_r_le(x, y) → pheap_r_le(y, z) → pheap_r_le(x, z)"),
  ]
  for (name, formula) in bounds {
    let _ = lemma("pheap_r_" + name, "∀ x : Positive, ∀ y : Positive, ∀ z : Positive, \{formula}",
      seq([rw([le]), meson([trans])]))
  }
  let _ = lemma("pheap_r_lt_heap_trans",
    "∀ x : Positive, ∀ y : Positive, pheap_r_le(x, y) → (∀ h : \{h}, pheap_r_lt_heap(h, x) → pheap_r_lt_heap(h, y))",
    seq([gens, @tactics.disch_tac, induct(thm("pheap_heap_induct")), rw([lt]), @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([lt]))), meson([thm("pheap_r_lt_le_trans")])]))
  let _ = lemma("pheap_r_gt_heap_trans",
    "∀ x : Positive, ∀ y : Positive, pheap_r_le(y, x) → (∀ h : \{h}, pheap_r_gt_heap(h, x) → pheap_r_gt_heap(h, y))",
    seq([gens, @tactics.disch_tac, induct(thm("pheap_heap_induct")), rw([gt]), @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([gt]))), meson([thm("pheap_r_le_lt_trans")])]))
  let _ = lemma("pheap_r_plt_branches",
    "∀ x : Positive, ∀ y : Positive, !(x == y) → !plt(x, y) → plt(y, x)",
    seq([gens, rw([thm("plt")]), meson([
      thm("pos_to_num_inj"), arith_rule("∀ m : Num, ∀ n : Num, !(m == n) → !(m < n) → n < m"),
    ])]))
  // Strengthen ordinary heap induction to retain the hypotheses for the
  // grandchildren as well as those for the immediate children.
  let children = def("pheap_children",
    (
      $|(pheap_children : ((\{h}) -> Bool, \{h}) -> Bool)(P, HeapEmpty) == T &&
      $|pheap_children(P, HeapNode(l, x, r)) == (P(l) && P(r))
    ))
  let step = "(∀ a : \{h}, ∀ x : Positive, ∀ b : \{h}, P(a) && pheap_children(P, a) && P(b) && pheap_children(P, b) → P(HeapNode(a, x, b)))"
  let deep = lemma("pheap_heap_induct_children",
    "∀ P : (\{h}) -> Bool, P(HeapEmpty) && \{step} → (∀ h : \{h}, P(h))",
    seq([
      @tactics.gen_tac, @tactics.strip_tac,
      have("∀ h : \{h}, P(h) && pheap_children(P, h)",
        seq([
          @tactics.match_mp_tac(thm("pheap_heap_induct")),
          rw([children]),
          meson([]),
        ])),
      meson([]),
    ]))
  let split_children = seq([
    @tactics.x_gen_tac(tm("(a : \{h})")),
    @tactics.x_gen_tac(tm("(x : Positive)")),
    @tactics.x_gen_tac(tm("(b : \{h})")),
    @tactics.disch_tac,
    pheap_cases("a", "a1", "z", "a2"),
    pheap_cases("b", "b1", "y", "b2"),
    @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([children]))),
  ])
  let check_partition = (name : String, formula : String, rules : Array[@kernel.Thm], finish : @tactics.Tactic) => {
    let simpl = [partition] + pairs + rules
    lemma(name, "∀ h : \{h}, \{formula}", @tactics.thenl(seq([@tactics.match_mp_tac(deep), @tactics.conj_tac]), @list.List([
      rw(simpl),
      seq([
        split_children, gens, rw(simpl),
        @tactics.repeat_tac(@class.cond_cases_tac),
        asm_rw(simpl),
        strip(),
        @tactics.try_tac(@tactics.first_assum(h => @tactics.accept_tac(h))),
        subst_vars(), finish,
      ]),
    ])))
  }
  let _ = check_partition("pheap_r_in_partition_aux",
    (
      $|∀ el : Positive, ∀ pivot : Positive, !(el == pivot) → pheap_r_bst(h) →
      $| (pheap_r_in(el, h) == (pheap_r_in(el, FST(pheap_r_partition(pivot, h))) ||
      $|                        pheap_r_in(el, SND(pheap_r_partition(pivot, h)))))
    ), [membership, bst], meson([]))
  let _ = lemma("pheap_r_in_partition",
    (
      $|∀ el : Positive, ∀ pivot : Positive, !(el == pivot) → (∀ h : \{h}, pheap_r_bst(h) →
      $| (pheap_r_in(el, h) == (pheap_r_in(el, FST(pheap_r_partition(pivot, h))) ||
      $|                        pheap_r_in(el, SND(pheap_r_partition(pivot, h))))))
    ), meson([thm("pheap_r_in_partition_aux")]))
  for (name, pred, rule) in [("lt", "pheap_r_lt_heap", lt), ("gt", "pheap_r_gt_heap", gt)] {
    let _ = check_partition("pheap_r_partition_" + name + "_aux",
      "∀ bound : Positive, ∀ pivot : Positive, \{pred}(h, bound) → \{pred}(FST(pheap_r_partition(pivot, h)), bound) && \{pred}(SND(pheap_r_partition(pivot, h)), bound)",
      [rule], meson([]))
    let _ = lemma("pheap_r_partition_" + name,
      "∀ bound : Positive, ∀ pivot : Positive, ∀ h : \{h}, \{pred}(h, bound) → \{pred}(FST(pheap_r_partition(pivot, h)), bound) && \{pred}(SND(pheap_r_partition(pivot, h)), bound)",
      meson([thm("pheap_r_partition_" + name + "_aux")]))
  }
  let transport_bounds = [
    thm("pheap_r_lt_heap_trans"), thm("pheap_r_gt_heap_trans"),
    thm("pheap_r_plt_branches"), trans, le,
  ]
  let _ = check_partition("pheap_r_partition_split_aux",
    "∀ pivot : Positive, pheap_r_bst(h) → pheap_r_lt_heap(FST(pheap_r_partition(pivot, h)), pivot) && pheap_r_gt_heap(SND(pheap_r_partition(pivot, h)), pivot)",
    [lt, gt, bst], meson(transport_bounds))
  let _ = lemma("pheap_r_partition_split",
    "∀ pivot : Positive, ∀ h : \{h}, pheap_r_bst(h) → pheap_r_lt_heap(FST(pheap_r_partition(pivot, h)), pivot) && pheap_r_gt_heap(SND(pheap_r_partition(pivot, h)), pivot)",
    meson([thm("pheap_r_partition_split_aux")]))
  let _ = check_partition("pheap_r_partition_bst_aux",
    "∀ pivot : Positive, pheap_r_bst(h) → pheap_r_bst(FST(pheap_r_partition(pivot, h))) && pheap_r_bst(SND(pheap_r_partition(pivot, h)))",
    [lt, gt, bst], meson(transport_bounds + [thm("pheap_r_partition_lt"), thm("pheap_r_partition_gt")]))
  let _ = lemma("pheap_r_partition_bst",
    "∀ pivot : Positive, ∀ h : \{h}, pheap_r_bst(h) → pheap_r_bst(FST(pheap_r_partition(pivot, h))) && pheap_r_bst(SND(pheap_r_partition(pivot, h)))",
    meson([thm("pheap_r_partition_bst_aux")]))
  let _ = lemma("pheap_r_insert_bst",
    "∀ x : Positive, ∀ h : \{h}, pheap_r_bst(h) → pheap_r_bst(pheap_r_insert(x, h))",
    seq([rw([thm("pheap_r_insert"), bst] + pairs), meson([thm("pheap_r_partition_bst"), thm("pheap_r_partition_split")])]))
  let _ = lemma("pheap_r_in_insert",
    "∀ x : Positive, ∀ h : \{h}, ∀ y : Positive, pheap_r_bst(h) → (pheap_r_in(y, pheap_r_insert(x, h)) == (y == x || pheap_r_in(y, h)))",
    seq([rw([thm("pheap_r_insert"), membership] + pairs), meson([thm("pheap_r_in_partition")])]))
}

///|
fn prove_heaps_extrema() -> Unit raise {
  let h = "Pheap_heap"
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let membership = thm("pheap_r_in")
  let bst = thm("pheap_r_bst")
  let distinct = @ind_types.distinctness("pheap_heap")
  let children = thm("pheap_children")
  let options = [@ind_types.distinctness("option"), @ind_types.injectivity("option")]
  let strengthen = thm("pheap_heap_induct_children")
  let induction = thm("pheap_heap_induct")
  let gen_node = seq([
    @tactics.x_gen_tac(tm("(a : \{h})")),
    @tactics.x_gen_tac(tm("(root : Positive)")),
    @tactics.x_gen_tac(tm("(b : \{h})")),
  ])
  for minimum in [true, false] {
    let side = if minimum { "min" } else { "max" }
    let bound = if minimum { "lt_heap" } else { "gt_heap" }
    let other = if minimum { "gt_heap" } else { "lt_heap" }
    let label = if minimum { "lt" } else { "gt" }
    let bound_name = "pheap_r_" + bound
    let other_name = "pheap_r_" + other
    let find_name = "pheap_r_find" + side
    let del_name = "pheap_r_delete" + side
    let find = thm(find_name)
    let del = thm(del_name)
    let order = thm("pheap_r_le")
    let trans = thm(other_name + "_trans")
    let ltgt = [thm(bound_name), thm(other_name)]
    let child_cases = if minimum {
      pheap_cases("a", "l", "child_key", "r")
    } else {
      pheap_cases("b", "l", "child_key", "r")
    }
    let grandchild_cases = if minimum {
      pheap_cases("l", "l1", "z", "l2")
    } else {
      pheap_cases("r", "r1", "z", "r2")
    }
    let cases = @tactics.thenl(child_cases, @list.List([@tactics.all_tac, grandchild_cases]))
    let two_levels = (rules : Array[@kernel.Thm], finish : @tactics.Tactic) =>
      @tactics.thenl(seq([@tactics.match_mp_tac(strengthen), @tactics.conj_tac]), @list.List([
        rw(rules),
        seq([
          gen_node, @tactics.disch_tac, cases,
          @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([distinct, children] + rules))),
          gens, rw(rules), strip(), subst_vars(),
          finish,
        ]),
      ]))
    let del_bound = lemma(del_name + "_" + label,
      "∀ x : Positive, ∀ h : \{h}, \{bound_name}(h, x) → \{bound_name}(\{del_name}(h), x)",
      seq([@tactics.gen_tac, two_levels([del] + ltgt, meson([]))]))
    let _ = lemma(del_name + "_bst",
      "∀ h : \{h}, pheap_r_bst(h) → pheap_r_bst(\{del_name}(h))",
      two_levels([del, bst] + ltgt, @tactics.first(@list.List([
        @tactics.first_assum(h => @tactics.accept_tac(h)),
        seq([@tactics.match_mp_tac(del_bound), asm_rw(ltgt)]),
        seq([
          @tactics.mp_tac(@bool.specl(@list.List([tm("(root : Positive)"), tm("(child_key : Positive)")]), trans)),
          asm_rw([order]), meson([]), @tactics.no_tac,
        ]),
        meson([]),
      ]))))
    let _ = lemma("pheap_r_in_delete" + side,
      (
        $|∀ y : Positive, ∀ x : Positive, ∀ h : \{h}, \{find_name}(h) == SOME(x) →
        $| (pheap_r_in(y, h) == (y == x || pheap_r_in(y, \{del_name}(h))))
      ),
      seq([@tactics.gen_tac, @tactics.gen_tac, two_levels([find, del, membership] + options, meson([]))]))
    let elem = if minimum { "plt(x, y)" } else { "plt(y, x)" }
    let _ = lemma(other_name + "_in",
      "∀ x : Positive, ∀ y : Positive, ∀ h : \{h}, \{other_name}(h, x) → pheap_r_in(y, h) → \{elem}",
      seq([@tactics.gen_tac, @tactics.gen_tac, induct(induction), rw([membership] + ltgt),
        @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([membership] + ltgt))), meson([])]))
    let _ = lemma(find_name + "_empty",
      "∀ h : \{h}, !(h == HeapEmpty) → !(\{find_name}(h) == NONE)",
      @tactics.thenl(seq([@tactics.match_mp_tac(induction), @tactics.conj_tac]), @list.List([
        rw([]),
        seq([
          gen_node, @tactics.disch_tac,
          if minimum { pheap_cases("a", "l", "y", "r") } else { pheap_cases("b", "l", "y", "r") },
          asm_rw([find, distinct] + options), meson([distinct]),
        ]),
      ])))
    let extremum = if minimum { "pheap_r_le(k, v)" } else { "pheap_r_le(v, k)" }
    let _ = lemma(find_name + "_" + side + "_aux",
      "∀ h : \{h}, ∀ k : Positive, \{find_name}(h) == SOME(k) → pheap_r_bst(h) → (∀ v : Positive, pheap_r_in(v, h) → \{extremum})",
      @tactics.thenl(seq([@tactics.match_mp_tac(induction), @tactics.conj_tac]), @list.List([
        rw([find] + options),
        seq([
          gen_node, @tactics.disch_tac,
          child_cases,
          @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([bst, membership] + ltgt))),
          rw([find, bst, membership] + ltgt + options),
          strip(), subst_vars(),
          meson([thm(other_name + "_in"), thm("pheap_r_le_trans"), thm("Plt_trans"), order]),
        ]),
      ])))
    let _ = lemma(find_name + "_" + side,
      "∀ k : Positive, ∀ h : \{h}, \{find_name}(h) == SOME(k) → pheap_r_bst(h) → (∀ v : Positive, pheap_r_in(v, h) → \{extremum})",
      meson([thm(find_name + "_" + side + "_aux")]))
  }
}

///|
fn define_heaps() -> Unit raise {
  let bst = thm("pheap_r_bst")
  let inhabited = @tactics.prove(tm("∃ h : Pheap_heap, pheap_r_bst(h)"), seq([
    @tactics.exists_tac(tm("HeapEmpty")), rw([bst]),
  ]))
  let bij = @class.new_type_definition("pheap_t", ("pheap_abs", "pheap_rep"), inhabited)
  record("pheap_tybij", bij, kind="datatype")
  let _ = def("pheap_empty", "pheap_empty == pheap_abs(HeapEmpty)")
  let _ = def("pheap_insert",
    "∀ x : Positive, ∀ h : Pheap_t, pheap_insert(x, h) == pheap_abs(pheap_r_insert(x, pheap_rep(h)))")
  let _ = def("pheap_in",
    "∀ x : Positive, ∀ h : Pheap_t, pheap_in(x, h) == pheap_r_in(x, pheap_rep(h))")
  for side in ["min", "max"] {
    let _ = def("pheap_find" + side,
      "∀ h : Pheap_t, pheap_find\{side}(h) == pheap_r_find\{side}(pheap_rep(h))")
    let _ = def("pheap_delete" + side,
      "∀ h : Pheap_t, pheap_delete\{side}(h) == pheap_abs(pheap_r_delete\{side}(pheap_rep(h)))")
  }
}

///|
fn prove_heaps() -> Unit raise {
  let _ = lemma("pheap_bst_rep", "∀ h : Pheap_t, pheap_r_bst(pheap_rep(h))",
    meson([thm("pheap_tybij")]))
  let _ = lemma("pheap_rep_abs",
    "∀ h : Pheap_heap, pheap_r_bst(h) → pheap_rep(pheap_abs(h)) == h",
    meson([thm("pheap_tybij")]))
  let rep_abs = thm("pheap_rep_abs")
  let rep_bst = thm("pheap_bst_rep")
  let _ = lemma("pheap_empty_rep", "pheap_rep(pheap_empty) == HeapEmpty",
    seq([rw([thm("pheap_empty")]), @tactics.match_mp_tac(rep_abs), rw([thm("pheap_r_bst")])]))
  let _ = lemma("pheap_insert_rep",
    "∀ x : Positive, ∀ h : Pheap_t, pheap_rep(pheap_insert(x, h)) == pheap_r_insert(x, pheap_rep(h))",
    seq([rw([thm("pheap_insert")]), strip(), @tactics.match_mp_tac(rep_abs),
      @tactics.match_mp_tac(thm("pheap_r_insert_bst")), rw([rep_bst])]))
  let _ = lemma("pheap_in_empty", "∀ x : Positive, !pheap_in(x, pheap_empty)",
    rw([thm("pheap_in"), thm("pheap_empty_rep"), thm("pheap_r_in")]))
  let _ = lemma("pheap_in_insert",
    "∀ x : Positive, ∀ h : Pheap_t, ∀ y : Positive, pheap_in(y, pheap_insert(x, h)) == (y == x || pheap_in(y, h))",
    seq([rw([thm("pheap_in"), thm("pheap_insert_rep")]), meson([thm("pheap_r_in_insert"), rep_bst])]))
  for side in ["min", "max"] {
    let find = "pheap_find" + side
    let del = "pheap_delete" + side
    let _ = lemma(del + "_rep",
      "∀ h : Pheap_t, pheap_rep(\{del}(h)) == pheap_r_delete\{side}(pheap_rep(h))",
      seq([rw([thm(del)]), strip(), @tactics.match_mp_tac(rep_abs),
        @tactics.match_mp_tac(thm("pheap_r_delete" + side + "_bst")), rw([rep_bst])]))
    let _ = lemma(find + "_empty",
      "∀ h : Pheap_t, ∀ y : Positive, \{find}(h) == NONE → !pheap_in(y, h)",
      seq([rw([thm(find), thm("pheap_in")]), meson([thm("pheap_r_find" + side + "_empty"), thm("pheap_r_in")])]))
    let ord = if side == "min" { "x == y || plt(x, y)" } else { "y == x || plt(y, x)" }
    let _ = lemma(find + "_" + side,
      "∀ h : Pheap_t, ∀ x : Positive, ∀ y : Positive, \{find}(h) == SOME(x) → pheap_in(y, h) → \{ord}",
      seq([rw([thm(find), thm("pheap_in"), @equal.gsym(thm("pheap_r_le"))]),
        meson([thm("pheap_r_find" + side + "_" + side), rep_bst])]))
    let _ = lemma("pheap_in_delete" + side,
      "∀ h : Pheap_t, ∀ x : Positive, ∀ y : Positive, \{find}(h) == SOME(x) → (pheap_in(y, h) == (y == x || pheap_in(y, \{del}(h))))",
      seq([rw([thm(find), thm("pheap_in"), thm(del + "_rep")]), meson([thm("pheap_r_in_delete" + side)])]))
  }
}
