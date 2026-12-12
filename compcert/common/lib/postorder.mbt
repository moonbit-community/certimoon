// CompCert's lib/Postorder.v (v3.18), by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the LGPL 2.1 or later and the
// INRIA Non-Commercial License Agreement.
//
// Differences from Coq:
// - The aliases node, graph and PositiveOrd.t use their underlying HOL
//   types. The state record is Postorder_state with four accessors;
//   PositiveOrd.leb is positiveord_leb, and the module
//   Sort := Mergesort.Sort(PositiveOrd) is sort_x: Coq's Mergesort
//   (merge, merge_list_to_stack, merge_stack, iter_merge, sort) at
//   positiveord_leb. The permutation proof is in postorder_sort.mbt.
// - postorder is wfiter_iterate(postorder_transition, init_state), as in
//   Coq without the order and its proofs (see iteration.mbt). The
//   termination order lt_state measures the graph by ptree_size, the
//   number of its entries (not in Coq), where Coq uses
//   PTree_Properties.cardinal, the length of PTree.elements: the proofs
//   need only that removing an entry makes the measure smaller
//   (ptree_size_remove), which Coq's elements_remove gives.
// - The section variables ginit and root are arguments of invariant and
//   postcondition, represented by conjunctions of their fields.
// - HOL proof helpers: sort_*_mem, ptree_size' and ptree_size with their
//   size/remove lemmas, worklist shape and constructor-level transition
//   lemmas, ptree_gs_some, ptree_gs_none, ptree_gr_some, ptree_gr_none,
//   option_ne_none, postorder_disj_imp and postorder_reachable_mapped.

///|
fn define_postorder_sort() -> Unit raise {
  let ps = "List[Positive]"
  let _ = def("positiveord_leb", "∀ x : Positive, ∀ y : Positive, positiveord_leb(x, y) == !plt(y, x)")
  let _ = def(
    "sort_merge",
    "(sort_merge : (\{ps}, \{ps}) -> \{ps})(NIL, l2) == l2 && sort_merge(CONS(a1, l1), NIL) == CONS(a1, l1) && sort_merge(CONS(a1, l1), CONS(a2, l2)) == (if positiveord_leb(a1, a2) { CONS(a1, sort_merge(l1, CONS(a2, l2))) } else { CONS(a2, sort_merge(CONS(a1, l1), l2)) })",
  )
  let st = "List[Option[\{ps}]]"
  let _ = def(
    "sort_merge_list_to_stack",
    "(sort_merge_list_to_stack : (\{st}, \{ps}) -> \{st})(NIL, l) == CONS(SOME(l), NIL) && sort_merge_list_to_stack(CONS(NONE, stack), l) == CONS(SOME(l), stack) && sort_merge_list_to_stack(CONS(SOME(l1), stack), l) == CONS(NONE, sort_merge_list_to_stack(stack, sort_merge(l1, l)))",
  )
  let _ = def(
    "sort_merge_stack",
    "(sort_merge_stack : (\{st}) -> \{ps})(NIL) == NIL && sort_merge_stack(CONS(NONE, stack)) == sort_merge_stack(stack) && sort_merge_stack(CONS(SOME(l), stack)) == sort_merge(l, sort_merge_stack(stack))",
  )
  let _ = def(
    "sort_iter_merge",
    "(sort_iter_merge : (\{st}, \{ps}) -> \{ps})(stack, NIL) == sort_merge_stack(stack) && sort_iter_merge(stack, CONS(a, l)) == sort_iter_merge(sort_merge_list_to_stack(stack, CONS(a, NIL)), l)",
  )
  let _ = def("sort_sort", "∀ l : \{ps}, sort_sort(l) == sort_iter_merge(NIL, l)")
}

///|
fn prove_postorder_sort() -> Unit raise {
  let mem = @lists.thm("MEM")
  let option_inj = @ind_types.injectivity("option")
  let option_distinct = @ind_types.distinctness("option")
  let ps = "List[Positive]"
  let st = "List[Option[\{ps}]]"
  let merge_mem = lemma(
    "sort_merge_mem",
    "∀ l1 : \{ps}, ∀ l2 : \{ps}, ∀ x : Positive, MEM(x, sort_merge(l1, l2)) == (MEM(x, l1) || MEM(x, l2))",
    seq([
      @lists.list_induct_tac,
      rw([thm("sort_merge"), mem]),
      @lists.list_induct_tac,
      rw([thm("sort_merge"), mem]),
      @class.cond_cases_tac,
      asm_rw([mem]),
      meson([]),
    ]),
  )
  let in_stack = (s : String) => "(∃ l1 : \{ps}, MEM(SOME(l1), \{s}) && MEM(x, l1))"
  // induction on the stack, with a case split on its head
  let by_cases = seq([
    @tactics.match_mp_tac(@ind_types.thm("list_INDUCT")),
    rw([@ind_types.thm("FORALL_OPTION_THM")]),
    rw([thm("sort_merge_list_to_stack"), thm("sort_merge_stack"), mem, option_inj, option_distinct, merge_mem]),
    strip(),
    asm_rw([]),
    rw([
      merge_mem,
      @theorems.thm("RIGHT_OR_DISTRIB"),
      @theorems.thm("EXISTS_OR_THM"),
      @theorems.thm("UNWIND_THM1"),
      @theorems.thm("UNWIND_THM2"),
    ]),
    rw([merge_mem, @theorems.thm("DISJ_ACI")]),
  ])
  let mlts_mem = lemma(
    "sort_merge_list_to_stack_mem",
    "∀ stack : \{st}, ∀ l : \{ps}, ∀ x : Positive, \{in_stack("sort_merge_list_to_stack(stack, l)")} == (\{in_stack("stack")} || MEM(x, l))",
    by_cases,
  )
  let ms_mem = lemma(
    "sort_merge_stack_mem",
    "∀ stack : \{st}, ∀ x : Positive, MEM(x, sort_merge_stack(stack)) == \{in_stack("stack")}",
    by_cases,
  )
  let _ = lemma(
    "sort_iter_merge_mem",
    "∀ l : \{ps}, ∀ stack : \{st}, ∀ x : Positive, MEM(x, sort_iter_merge(stack, l)) == (\{in_stack("stack")} || MEM(x, l))",
    seq([
      @lists.list_induct_tac,
      asm_rw([thm("sort_iter_merge"), ms_mem, mlts_mem, mem]),
      meson([]),
    ]),
  )
  let _ = lemma(
    "postorder_In_sort",
    "∀ x : Positive, ∀ l : \{ps}, MEM(x, l) == MEM(x, sort_sort(l))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      g => {
        let l = tm("(l : \{ps})")
        let permuted = @bool.ispec(l, thm("sort_permuted_sort"))
        let membership = @bool.ispecl(
          @list.List([tm("(x : Positive)"), l, tm("sort_sort(l)")]),
          @permuted.thm("PERMUTED_MEM"),
        )
        @tactics.accept_tac(@drule.match_mp(membership)(permuted))(g)
      },
    ]),
  )
}

///|
/// The traversal: its state, a step, and the numbering; and the order in
/// which the steps decrease.
fn define_postorder() -> Unit raise {
  let g = "Ptree_tree[List[Positive]]"
  let w = "List[(Positive, List[Positive])]"
  let _ = datatype(
    "postorder_state",
    "enum Postorder_state { Postorder_mkstate(\{g}, \{w}, Ptree_tree[Positive], Positive) }",
  )
  let field = (name : String, ty : String, v : String) => def(
    "postorder_" + name,
    "(postorder_\{name} : (Postorder_state) -> \{ty})(Postorder_mkstate(gr, wrk, map, next)) == \{v}",
  )
  let _ = field("gr", g, "gr")
  let _ = field("wrk", w, "wrk")
  let _ = field("map", "Ptree_tree[Positive]", "map")
  let _ = field("next", "Positive", "next")
  let _ = def(
    "postorder_init_state",
    "∀ g : \{g}, ∀ root : Positive, postorder_init_state(g, root) == (match ptree_get(root, g) { SOME(succs) => Postorder_mkstate(ptree_remove(root, g), CONS((root, sort_sort(succs)), NIL), ptree_empty, XH); NONE => Postorder_mkstate(g, NIL, ptree_empty, XH) })",
  )
  let _ = def(
    "postorder_transition",
    "∀ s : Postorder_state, (postorder_transition : (Postorder_state) -> Sum[Ptree_tree[Positive], Postorder_state])(s) == (match postorder_wrk(s) { NIL => INL(postorder_map(s)); CONS((x, NIL), l) => INR(Postorder_mkstate(postorder_gr(s), l, ptree_set(x, postorder_next(s), postorder_map(s)), pos_succ(postorder_next(s)))); CONS((x, CONS(y, succs_x)), l) => (match ptree_get(y, postorder_gr(s)) { NONE => INR(Postorder_mkstate(postorder_gr(s), CONS((x, succs_x), l), postorder_map(s), postorder_next(s))); SOME(succs_y) => INR(Postorder_mkstate(ptree_remove(y, postorder_gr(s)), CONS((y, sort_sort(succs_y)), CONS((x, succs_x), l)), postorder_map(s), postorder_next(s))) }) })",
  )
  let _ = def(
    "postorder_postorder",
    "∀ g : \{g}, ∀ root : Positive, postorder_postorder(g, root) == wfiter_iterate(postorder_transition, postorder_init_state(g, root))",
  )
  let _ = inductive("postorder_reachable", [("postorder_reachable", "(\{g}, Positive, Positive) -> Bool")], [
    "postorder_reachable(g, root, root)",
    "postorder_reachable(g, root, x) && ptree_get(x, g) == SOME(succs) && MEM(y, succs) → postorder_reachable(g, root, y)",
  ])
  // the measure: the number of entries of a tree (not in Coq)
  let _ = def(
    "ptree_size'",
    "(ptree_size' : (Ptree_tree'[A]) -> Num)(Node001(r)) == ptree_size'(r) && ptree_size'(Node010(x)) == 1 && ptree_size'(Node011(x, r)) == 1 + ptree_size'(r) && ptree_size'(Node100(l)) == ptree_size'(l) && ptree_size'(Node101(l, r)) == ptree_size'(l) + ptree_size'(r) && ptree_size'(Node110(l, x)) == ptree_size'(l) + 1 && ptree_size'(Node111(l, x, r)) == ptree_size'(l) + 1 + ptree_size'(r)",
  )
  let _ = def(
    "ptree_size",
    "(ptree_size : (Ptree_tree[A]) -> Num)(Empty) == 0 && ptree_size(Nodes(m)) == ptree_size'(m)",
  )
  let _ = def(
    "postorder_size_worklist",
    "(postorder_size_worklist : (\{w}) -> Num)(NIL) == 0 && postorder_size_worklist(CONS(p, w)) == SUC(LENGTH(SND(p))) + postorder_size_worklist(w)",
  )
  let measure = (s : String) => "(ptree_size(postorder_gr(\{s})), postorder_size_worklist(postorder_wrk(\{s})))"
  let _ = def(
    "postorder_lt_state",
    "postorder_lt_state == ((s1 : Postorder_state) => (s2 : Postorder_state) => lex_ord((op_lt : (Num, Num) -> Bool), (op_lt : (Num, Num) -> Bool), \{measure("s1")}, \{measure("s2")}))",
  )
}

///|
fn prove_postorder_decreases() -> Unit raise {
  let tree_cases = @ind_types.cases("ptree_tree")
  let tree_ne_cases = @ind_types.cases("ptree_tree'")
  let option_cases = @ind_types.cases("option")
  let pos_cases = thm("positive_cases")
  let cases_of = (v : String, ty : String, th : @kernel.Thm) => @tactics.struct_cases_tac(
    @bool.ispec(tm("(" + v + " : " + ty + ")"), th),
  )
  let size = thm("ptree_size")
  let size_ne = thm("ptree_size'")
  let node = thm("ptree_node")
  let option_distinct = @ind_types.distinctness("option")
  let size_node = lemma(
    "ptree_size_node",
    "∀ l : Ptree_tree[A], ∀ o1 : Option[A], ∀ r : Ptree_tree[A], ptree_size(ptree_node(l, o1, r)) == ptree_size(l) + (match o1 { SOME(x) => 1; NONE => 0 }) + ptree_size(r)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      cases_of("l", "Ptree_tree[A]", tree_cases),
      cases_of("o1", "Option[A]", option_cases),
      cases_of("r", "Ptree_tree[A]", tree_cases),
      rw([node, size, size_ne]),
      arith(),
    ]),
  )
  let unhyp = @tactics.pop_assum(th => @tactics.mp_tac(th))
  let size_rem = lemma(
    "ptree_size_rem'",
    "∀ m : Ptree_tree'[A], ∀ i : Positive, ∀ y : A, ptree_get'(i, m) == SOME(y) → ptree_size(ptree_rem'(i, m)) < ptree_size'(m)",
    seq([
      induct(thm("ptree_tree'_induct")),
      unhyp,
      cases_of("i", "Positive", pos_cases),
      rw([thm("ptree_get'"), thm("ptree_rem'"), size, size_ne, size_node, option_distinct]),
      strip(),
      @tactics.try_tac(
        @tactics.first_assum(ih => @tactics.first_assum(h => @tactics.mp_tac(@drule.match_mp(ih)(h)))),
      ),
      arith(),
    ]),
  )
  let size_remove = lemma(
    "ptree_size_remove",
    "∀ i : Positive, ∀ m : Ptree_tree[A], ∀ y : A, ptree_get(i, m) == SOME(y) → ptree_size(ptree_remove(i, m)) < ptree_size(m)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      cases_of("m", "Ptree_tree[A]", tree_cases),
      rw([thm("ptree_get"), thm("ptree_remove"), size, option_distinct]),
      meson([size_rem]),
    ]),
  )
  ignore(tree_ne_cases)
  let lt_state = thm("postorder_lt_state")
  let measure = "(s : Postorder_state) => (ptree_size(postorder_gr(s)), postorder_size_worklist(postorder_wrk(s)))"
  let _ = lemma(
    "postorder_lt_state_wf",
    "WF(postorder_lt_state)",
    seq([
      rw([lt_state]),
      @tactics.mp_tac(@bool.ispec(tm(measure), @bool.ispec(tm("lex_ord((op_lt : (Num, Num) -> Bool), (op_lt : (Num, Num) -> Bool))"), @wf.thm("WF_MEASURE_GEN")))),
      rw([]),
      @tactics.thenl(@tactics.ants_tac, @list.List([
        @tactics.match_accept_tac(@drule.match_mp(@drule.match_mp(thm("wf_lex_ord"))(@wf.thm("WF_num")))(@wf.thm("WF_num"))),
        @tactics.disch_then(th => @tactics.accept_tac(th)),
      ])),
    ]),
  )
  // the transition, by the shape of the state
  let state_cases = @ind_types.cases("postorder_state")
  let list_cases = @ind_types.cases("list")
  let sum_distinct = @ind_types.distinctness("sum")
  let sum_inj = @ind_types.injectivity("sum")
  let fields = [
    thm("postorder_gr"),
    thm("postorder_wrk"),
    thm("postorder_map"),
    thm("postorder_next"),
  ]
  let lex_rules = thm("lex_ord_rules")
  let g = "Ptree_tree[List[Positive]]"
  let wl = "List[(Positive, List[Positive])]"
  let pair_shape = lemma(
    "postorder_pair_shape",
    "∀ p : (Positive, List[Positive]), (∃ x : Positive, p == (x, NIL)) || (∃ x : Positive, ∃ y : Positive, ∃ sx : List[Positive], p == (x, CONS(y, sx)))",
    meson([@pair.thm("PAIR_SURJECTIVE"), list_cases]),
  )
  let wl_shape = lemma(
    "postorder_worklist_shape",
    "∀ w : \{wl}, w == NIL || (∃ x : Positive, ∃ l : \{wl}, w == CONS((x, NIL), l)) || (∃ x : Positive, ∃ y : Positive, ∃ sx : List[Positive], ∃ l : \{wl}, w == CONS((x, CONS(y, sx)), l))",
    meson([list_cases, pair_shape]),
  )
  let size_wl = thm("postorder_size_worklist")
  let rule1 = @bool.conjunct1(lex_rules)
  let rule2 = @bool.conjunct2(lex_rules)
  // case analysis on ptree_get(y, g), kept as an assumption
  let opt_case = seq([
    @tactics.strip_assume_tac(@bool.ispec(tm("ptree_get((y : Positive), (g : \{g}))"), option_cases)),
    asm_rw([]),
  ]) |> @tactics.try_tac
  let decreases = lemma(
    "postorder_transition_decreases'",
    "∀ g : \{g}, ∀ w : \{wl}, ∀ m : Ptree_tree[Positive], ∀ n : Positive, ∀ s1 : Postorder_state, postorder_transition(Postorder_mkstate(g, w, m, n)) == INR(s1) → postorder_lt_state(s1, Postorder_mkstate(g, w, m, n))",
    seq([
      @tactics.gen_tac,
      @tactics.gen_tac,
      @tactics.strip_assume_tac(@bool.ispec(tm("(w : \{wl})"), wl_shape)),
      @tactics.first_x_assum(th => @tactics.subst_all_tac(th)),
      rw([thm("postorder_transition")] + fields),
      @tactics.repeat_tac(@tactics.gen_tac),
      opt_case,
      rw([sum_distinct, sum_inj]),
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.subst_all_tac(@equal.sym(th))),
      rw([lt_state, size_wl, @lists.thm("LENGTH")] + fields),
      @tactics.first(@list.List([
        seq([@tactics.match_mp_tac(rule2), arith()]),
        seq([
          @tactics.match_mp_tac(rule1),
          @tactics.match_mp_tac(size_remove),
          @tactics.exists_tac(tm("(a : List[Positive])")),
          @tactics.first_assum(th => @tactics.accept_tac(th)),
        ]),
      ])),
    ]),
  )
  let _ = lemma(
    "postorder_transition_decreases",
    "∀ s : Postorder_state, ∀ s1 : Postorder_state, postorder_transition(s) == INR(s1) → postorder_lt_state(s1, s)",
    seq([
      @tactics.gen_tac,
      @tactics.struct_cases_tac(@bool.ispec(tm("(s : Postorder_state)"), state_cases)),
      @tactics.match_accept_tac(decreases),
    ]),
  )
}

///|
/// The invariant of the traversal, and the correctness of postorder.
fn prove_postorder_correct() -> Unit raise {
  let g = "Ptree_tree[List[Positive]]"
  let wl = "List[(Positive, List[Positive])]"
  let s_ = "postorder_gr(s)"
  let m_ = "postorder_map(s)"
  let none = "(NONE : Option[List[Positive]])"
  let _ = def(
    "postorder_invariant",
    "∀ ginit : \{g}, ∀ root : Positive, ∀ s : Postorder_state, postorder_invariant(ginit, root, s) == ((∀ x : Positive, ∀ y : List[Positive], ptree_get(x, \{s_}) == SOME(y) → ptree_get(x, ginit) == SOME(y)) && ptree_get(root, \{s_}) == \{none} && (∀ x : Positive, ∀ y : Positive, ptree_get(x, \{m_}) == SOME(y) → plt(y, postorder_next(s))) && (∀ x1 : Positive, ∀ x2 : Positive, ∀ y : Positive, ptree_get(x1, \{m_}) == SOME(y) && ptree_get(x2, \{m_}) == SOME(y) → x1 == x2) && (∀ x : Positive, ∀ y : List[Positive], ptree_get(x, \{s_}) == SOME(y) → ptree_get(x, \{m_}) == NONE) && (∀ x : Positive, ∀ succs : List[Positive], ∀ n : Positive, ∀ y : Positive, ptree_get(x, ginit) == SOME(succs) && ptree_get(x, \{m_}) == SOME(n) && MEM(y, succs) → ptree_get(y, \{s_}) == \{none}) && (∀ x : Positive, ∀ l : List[Positive], MEM((x, l), postorder_wrk(s)) → ptree_get(x, \{s_}) == \{none} && (∃ l1 : List[Positive], ptree_get(x, ginit) == SOME(l1) && (∀ y : Positive, MEM(y, l1) && !MEM(y, l) → ptree_get(y, \{s_}) == \{none}))) && (∀ x : Positive, !(ptree_get(x, ginit) == \{none}) && ptree_get(x, \{s_}) == \{none} && ptree_get(x, \{m_}) == NONE → (∃ l : List[Positive], MEM((x, l), postorder_wrk(s)))))",
  )
  let _ = def(
    "postorder_postcondition",
    "∀ ginit : \{g}, ∀ root : Positive, ∀ map : Ptree_tree[Positive], postorder_postcondition(ginit, root, map) == ((∀ x1 : Positive, ∀ x2 : Positive, ∀ y : Positive, ptree_get(x1, map) == SOME(y) && ptree_get(x2, map) == SOME(y) → x1 == x2) && (!(ptree_get(root, ginit) == \{none}) → !(ptree_get(root, map) == NONE)) && (∀ x : Positive, ∀ succs : List[Positive], ∀ y : Positive, ptree_get(x, ginit) == SOME(succs) && !(ptree_get(x, map) == NONE) && MEM(y, succs) && !(ptree_get(y, ginit) == \{none}) → !(ptree_get(y, map) == NONE)))",
  )
  // PTree's gsspec and grspec as disjunctions, for meson (not in Coq)
  let option_distinct = @ind_types.distinctness("option")
  let option_inj = @ind_types.injectivity("option")
  let option_cases = @ind_types.cases("option")
  let by_spec = (spec : String) => seq([rw([thm(spec)]), @tactics.repeat_tac(@tactics.gen_tac), @class.cond_cases_tac, asm_rw([option_inj, option_distinct])])
  let gs_some = lemma(
    "ptree_gs_some",
    "∀ i : Positive, ∀ j : Positive, ∀ v : A, ∀ m : Ptree_tree[A], ∀ y : A, (ptree_get(i, ptree_set(j, v, m)) == SOME(y)) == (i == j && v == y || !(i == j) && ptree_get(i, m) == SOME(y))",
    by_spec("ptree_gsspec"),
  )
  let gs_none = lemma(
    "ptree_gs_none",
    "∀ i : Positive, ∀ j : Positive, ∀ v : A, ∀ m : Ptree_tree[A], (ptree_get(i, ptree_set(j, v, m)) == NONE) == (!(i == j) && ptree_get(i, m) == NONE)",
    by_spec("ptree_gsspec"),
  )
  let gr_some = lemma(
    "ptree_gr_some",
    "∀ i : Positive, ∀ j : Positive, ∀ m : Ptree_tree[A], ∀ y : A, (ptree_get(i, ptree_remove(j, m)) == SOME(y)) == (!(i == j) && ptree_get(i, m) == SOME(y))",
    by_spec("ptree_grspec"),
  )
  let gr_none = lemma(
    "ptree_gr_none",
    "∀ i : Positive, ∀ j : Positive, ∀ m : Ptree_tree[A], (ptree_get(i, ptree_remove(j, m)) == NONE) == (i == j || ptree_get(i, m) == NONE)",
    by_spec("ptree_grspec"),
  )
  let ne_none = lemma(
    "option_ne_none",
    "∀ o1 : Option[A], !(o1 == NONE) == (∃ v : A, o1 == SOME(v))",
    meson([option_cases, option_distinct]),
  )
  let fields = [
    thm("postorder_gr"),
    thm("postorder_wrk"),
    thm("postorder_map"),
    thm("postorder_next"),
  ]
  let simps = [
    thm("postorder_invariant"),
    thm("postorder_postcondition"),
    @lists.thm("MEM"),
    @pair.thm("PAIR_EQ"),
    gs_some,
    gs_none,
    gr_some,
    gr_none,
    thm("ptree_gempty"),
    option_distinct,
    option_inj,
  ] + fields
  // (∀ x l. (x == a && l == b) || M → P(x, l)) becomes P(a, b) && (∀ x l.
  // M → P(x, l)), so that strip makes the head of the worklist ground
  let disj_imp = lemma(
    "postorder_disj_imp",
    "∀ p : Bool, ∀ q : Bool, ∀ r : Bool, (p || q → r) == ((p → r) && (q → r))",
    meson([]),
  )
  let splits = [
    disj_imp,
    @theorems.thm("FORALL_AND_THM"),
    @theorems.thm("IMP_CONJ"),
    @theorems.thm("RIGHT_FORALL_IMP_THM"),
    @theorems.thm("FORALL_UNWIND_THM1"),
    @theorems.thm("FORALL_UNWIND_THM2"),
  ]
  let helpers = [
    thm("Plt_succ"),
    thm("Plt_trans_succ"),
    thm("Plt_strict"),
    thm("postorder_In_sort"),
    ne_none,
    option_inj,
    option_distinct,
    @lists.thm("MEM"),
  ]
  let opt_case = seq([
    @tactics.strip_assume_tac(@bool.ispec(tm("ptree_get((y : Positive), (g : \{g}))"), option_cases)),
    asm_rw([]),
  ]) |> @tactics.try_tac
  let inv = (st : String) => "postorder_invariant(ginit, root, \{st})"
  let spec = lemma(
    "postorder_transition_spec'",
    "∀ ginit : \{g}, ∀ root : Positive, ∀ g : \{g}, ∀ w : \{wl}, ∀ m : Ptree_tree[Positive], ∀ n : Positive, \{inv("Postorder_mkstate(g, w, m, n)")} → (match postorder_transition(Postorder_mkstate(g, w, m, n)) { INL(map) => postorder_postcondition(ginit, root, map); INR(s1) => \{inv("s1")} })",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.strip_assume_tac(@bool.ispec(tm("(w : \{wl})"), thm("postorder_worklist_shape"))),
      @tactics.first_x_assum(th => @tactics.subst_all_tac(th)),
      rw([thm("postorder_transition")] + fields),
      opt_case,
      rw(simps),
      rw(splits),
      strip(),
      subst_vars(),
      @tactics.try_tac(witness_from_assum()),
      meson(helpers),
    ]),
  )
  let state_cases = @ind_types.cases("postorder_state")
  let transition_spec = lemma(
    "postorder_transition_spec",
    "∀ ginit : \{g}, ∀ root : Positive, ∀ s : Postorder_state, \{inv("s")} → (match postorder_transition(s) { INL(map) => postorder_postcondition(ginit, root, map); INR(s1) => \{inv("s1")} })",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.struct_cases_tac(@bool.ispec(tm("(s : Postorder_state)"), state_cases)),
      @tactics.match_accept_tac(spec),
    ]),
  )
  let init_spec = lemma(
    "postorder_initial_state_spec",
    "∀ ginit : \{g}, ∀ root : Positive, \{inv("postorder_init_state(ginit, root)")}",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      rw([thm("postorder_init_state")]),
      @tactics.strip_assume_tac(@bool.ispec(tm("ptree_get((root : Positive), (ginit : \{g}))"), option_cases)),
      asm_rw([]),
      rw(simps),
      strip(),
      meson(helpers),
    ]),
  )
  let reach_induct = thm("postorder_reachable_induct")
  // the induction on reachability, for any map with the postcondition's
  // ROOT and SUCCS properties
  let root_prop = "(!(ptree_get(root, g) == \{none}) → !(ptree_get(root, map) == NONE))"
  let succs_prop = "(∀ x : Positive, ∀ succs : List[Positive], ∀ y : Positive, ptree_get(x, g) == SOME(succs) && !(ptree_get(x, map) == NONE) && MEM(y, succs) && !(ptree_get(y, g) == \{none}) → !(ptree_get(y, map) == NONE))"
  let mapped = "!(ptree_get(x, (g : \{g})) == \{none}) → !(ptree_get(x, (map : Ptree_tree[Positive])) == NONE)"
  let reach = lemma(
    "postorder_reachable_mapped",
    "∀ g : \{g}, ∀ root : Positive, ∀ map : Ptree_tree[Positive], \{root_prop} && \{succs_prop} → (∀ x : Positive, postorder_reachable(g, root, x) → \{mapped})",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.mp_tac(
        @bool.ispec(
          tm("(g1 : \{g}) => (root1 : Positive) => (x : Positive) => g1 == g && root1 == root → \{mapped}"),
          reach_induct,
        ),
      ),
      rw([]),
      @tactics.thenl(@tactics.ants_tac, @list.List([
        seq([strip(), subst_vars(), meson([option_distinct])]),
        seq([@tactics.disch_then(th => @tactics.mp_tac(@bool.ispec(tm("(root : Positive)"), @bool.ispec(tm("(g : \{g})"), th)))), rw([])]),
      ])),
    ]),
  )
  let _ = lemma(
    "postorder_postorder_correct",
    "∀ g : \{g}, ∀ root : Positive, (∀ x1 : Positive, ∀ x2 : Positive, ∀ y : Positive, ptree_get(x1, postorder_postorder(g, root)) == SOME(y) && ptree_get(x2, postorder_postorder(g, root)) == SOME(y) → x1 == x2) && (∀ x : Positive, postorder_reachable(g, root, x) → !(ptree_get(x, g) == \{none}) → !(ptree_get(x, postorder_postorder(g, root)) == NONE))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      have(
        "postorder_postcondition(g, root, postorder_postorder(g, root))",
        seq([
          rw([thm("postorder_postorder")]),
          @tactics.mp_tac(
            @bool.ispec(
              tm("postorder_postcondition(g, root)"),
              @bool.ispec(
                tm("postorder_invariant(g, root)"),
                @bool.ispec(tm("postorder_lt_state"), @bool.ispec(tm("postorder_transition"), thm("wfiter_iterate_prop"))),
              ),
            ),
          ),
          rw([thm("postorder_lt_state_wf"), thm("postorder_transition_decreases"), transition_spec]),
          @tactics.disch_then(th => @tactics.mp_tac(@bool.ispec(tm("postorder_init_state(g, root)"), th))),
          rw([init_spec]),
        ]),
      ),
      @tactics.pop_assum(th => @tactics.mp_tac(th)),
      rw([thm("postorder_postcondition")]),
      @tactics.disch_then(post => @tactics.thenl(@tactics.conj_tac, @list.List([
        @tactics.accept_tac(@bool.conjunct1(post)),
        @tactics.match_accept_tac(@drule.match_mp(reach)(@bool.conjunct2(post))),
      ]))),
    ]),
  )
}

