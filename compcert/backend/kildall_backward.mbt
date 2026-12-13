// The reversed flow graph and Backward_Dataflow_Solver from CompCert's
// backend/Kildall.v (v3.18), copyright INRIA. Distributed under the INRIA
// Non-Commercial License Agreement. Covers lines 798–1076 in full.
//
// As in the forward solver, BACKWARD_DATAFLOW_SOLVER is a predicate at
// one code payload type I. backward_dataflow_solver_satisfied packages
// its laws. The node set is instantiated at the reversed graph's list
// payload. The transfer function only needs to yield bottom at absent
// instructions for the solver that starts from exit points.
//
// successors_list_set and add_successors_iff describe updates to a
// predecessor list. predecessors_fold and exit_points_fold use fold_left
// over PTree elements in place of fold_rec. sequential_target and
// sequential_node_iff express the witness supplied by existsb_exists.
// The induction in reachable_exit_points uses the pos_to_num measure.

///|
let kildall_pred_tree = "Ptree_tree[List[Positive]]"

///|
let kildall_pred_graph =
  "kildall_make_predecessors(code, successors), (l : List[Positive]) => l"

///|
fn define_kildall_predecessors() -> Unit raise {
  let tree = kildall_pred_tree
  def("kildall_successors_list",
    "∀ pred : \{tree}, ∀ pc : Positive, kildall_successors_list(pred, pc) == (match ptree_get(pc, pred) { NONE => NIL; SOME(l) => l })")
  def("kildall_add_successors",
    (
      $|(kildall_add_successors : (\{tree}, Positive, List[Positive]) -> \{tree})(pred, from, NIL) == pred &&
      $|kildall_add_successors(pred, from, CONS(s, remaining)) ==
      $|  kildall_add_successors(ptree_set(s, CONS(from, kildall_successors_list(pred, s)), pred), from, remaining)
    ))
  def("kildall_make_predecessors",
    (
      $|\{kildall_code_args} kildall_make_predecessors(code, successors) ==
      $|  ptree_fold((pred : \{tree}) => (pc : Positive) => (instr : I) =>
      $|    kildall_add_successors(pred, pc, successors(instr)), code, ptree_empty)
    ))
}

///|
fn prove_kildall_predecessors() -> Unit raise {
  let tree = kildall_pred_tree
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let mem = @lists.thm("MEM")
  lemma("kildall_successors_list_set",
    (
      $|∀ pred : \{tree}, ∀ pc : Positive, ∀ l : List[Positive], ∀ s : Positive,
      $| kildall_successors_list(ptree_set(pc, l, pred), s) == (if s == pc { l } else { kildall_successors_list(pred, s) })
    ),
    seq([gens, rw([thm("kildall_successors_list"), thm("ptree_gsspec")]),
      @class.cond_cases_tac, rw([])]))
  let args = "∀ tolist : List[Positive], ∀ from : Positive, ∀ pred : \{tree}, ∀ n : Positive, ∀ s : Positive, "
  let before = "(MEM(n, kildall_successors_list(pred, s)) || (n == from && MEM(s, tolist)))"
  let after = "MEM(n, kildall_successors_list(kildall_add_successors(pred, from, tolist), s))"
  lemma("kildall_add_successors_iff", "\{args} \{after} == \{before}",
    seq([@lists.list_induct_tac, gens,
      kildall_asm_rw([thm("kildall_add_successors"), mem, thm("kildall_successors_list_set")]),
      @class.cond_cases_tac, rw([mem]), op_meson([])]))
  lemma("kildall_add_successors_correct", "\{args} \{before} → \{after}",
    rw([thm("kildall_add_successors_iff")]))
  let fold = "fold_left((pred : \{tree}) => (kv : (Positive, I)) => kildall_add_successors(pred, FST(kv), successors(SND(kv))), l, pred)"
  lemma("kildall_predecessors_fold",
    (
      $|∀ successors : (I) -> List[Positive], ∀ l : List[(Positive, I)], ∀ pred : \{tree}, ∀ n : Positive, ∀ instr : I, ∀ s : Positive,
      $| MEM(s, successors(instr)) && (MEM(n, kildall_successors_list(pred, s)) || MEM((n, instr), l)) →
      $| MEM(n, kildall_successors_list(\{fold}, s))
    ),
    seq([@tactics.gen_tac, @lists.list_induct_tac, gens,
      rw([thm("fold_left"), mem]),
      @tactics.disch_tac,
      @tactics.try_tac(@tactics.first_assum(h => @tactics.accept_tac(@bool.conjunct2(h)))),
      @tactics.first_x_assum(h => @tactics.match_mp_tac(h)),
      @tactics.exists_tac(@common.tm("(instr : I)")),
      rw([thm("kildall_add_successors_iff")]),
      op_meson([@pair.thm("FST"), @pair.thm("SND")])]))
  let edge = "\{kildall_code_args} ∀ n : Positive, ∀ instr : I, ∀ s : Positive, ptree_get(n, code) == SOME(instr) → MEM(s, successors(instr)) → "
  let pred = "kildall_make_predecessors(code, successors)"
  lemma("kildall_make_predecessors_correct_1", "\{edge} MEM(n, kildall_successors_list(\{pred}, s))",
    seq([gens, rw([thm("kildall_make_predecessors"), thm("ptree_fold_spec")]),
      @tactics.disch_tac, @tactics.disch_tac,
      @tactics.match_mp_tac(thm("kildall_predecessors_fold")),
      @tactics.exists_tac(@common.tm("(instr : I)")), op_meson([thm("ptree_elements_correct")])]))
  lemma("kildall_make_predecessors_correct_2", "\{edge} (∃ l : List[Positive], ptree_get(s, \{pred}) == SOME(l) && MEM(n, l))",
    seq([gens, @tactics.mp_tac(@bool.spec_all(thm("kildall_make_predecessors_correct_1"))),
      kildall_split("ptree_get((s : Positive), kildall_make_predecessors((code : Ptree_tree[I]), (successors : (I) -> List[Positive])))", "option"),
      kildall_asm_rw([thm("kildall_successors_list"), mem]), op_meson([])]))
  let reverse = ["kildall_make_predecessors((code : Ptree_tree[I]), (successors : (I) -> List[Positive]))", "(l : List[Positive]) => l"]
  lemma("kildall_reachable_predecessors",
    "\{kildall_code_args} ∀ p : Positive, ∀ q : Positive, kildall_reachable(code, successors, p, q) → kildall_reachable(\{kildall_pred_graph}, q, p)",
    seq([@tactics.gen_tac, @tactics.gen_tac, @tactics.match_mp_tac(thm("kildall_reachable_induct")),
      @tactics.mp_tac(kildall_spec_at(thm("kildall_reachable_right"), reverse)),
      @tactics.mp_tac(kildall_spec_at(@bool.gen_all(thm("kildall_reachable_rules")), reverse)),
      rw([]), op_meson([thm("kildall_make_predecessors_correct_2")])]))
}

///|
let kildall_reverse_nodes : String =
  "∀ empty : S, ∀ add : (Positive, S) -> S, " + kildall_pick_args +
  "∀ all_nodes : (\{kildall_pred_tree}) -> S, ∀ isin : (Positive, S) -> Bool, "

///|
let kildall_backward_args : String =
  kildall_lat_args + kildall_reverse_nodes + kildall_lat + " → " + kildall_ns + " → "

///|
let kildall_exit = "kildall_exit_points(empty, add, code, successors)"

///|
let kildall_backward_solve = "kildall_backward_fixpoint(beq, bot, lub, empty, add, pick, isin, code, successors, transf)"

///|
let kildall_backward_all = "kildall_backward_fixpoint_allnodes(beq, bot, lub, add, pick, all_nodes, code, successors, transf)"

///|
fn kildall_backward_solution(solver : String, all : Bool) -> String {
  let missing = if all { "" } else {
    "(∀ pc : Positive, ∀ a : A, ptree_get(pc, code) == NONE → eq(transf(pc, a), bot)) → "
  }
  (
    $|(\{kildall_graph_args} ∀ res : \{kildall_map}, ∀ n : Positive, ∀ instr : I, ∀ s : Positive,
    $| \{solver} == SOME(res) → ptree_get(n, code) == SOME(instr) → MEM(s, successors(instr)) →
    $| \{missing} ge(pmap_get(n, res), transf(s, pmap_get(s, res))))
  )
}

///|
fn define_kildall_backward() -> Unit raise {
  def("kildall_sequential_node",
    (
      $|\{kildall_code_args} ∀ pc : Positive, ∀ instr : I, kildall_sequential_node(code, successors, pc, instr) ==
      $|  EX((s : Positive) => match ptree_get(s, code) { NONE => F; SOME(i) => plt(s, pc) }, successors(instr))
    ))
  def("kildall_exit_points",
    (
      $|∀ empty : S, ∀ add : (Positive, S) -> S, \{kildall_code_args} \{kildall_exit} ==
      $|  ptree_fold((ep : S) => (pc : Positive) => (instr : I) =>
      $|    if kildall_sequential_node(code, successors, pc, instr) { ep } else { add(pc, ep) }, code, empty)
    ))
  def("kildall_backward_fixpoint",
    (
      $|∀ empty : S, ∀ isin : (Positive, S) -> Bool, \{kildall_step_args}
      $| \{kildall_backward_solve} == kildall_fixpoint_nodeset(beq, bot, lub, add, pick, isin,
      $|   \{kildall_pred_graph}, transf, \{kildall_exit})
    ))
  def("kildall_backward_fixpoint_allnodes",
    (
      $|∀ all_nodes : (\{kildall_pred_tree}) -> S, \{kildall_step_args}
      $| \{kildall_backward_all} == kildall_fixpoint_allnodes(beq, bot, lub, add, pick, all_nodes,
      $|   \{kildall_pred_graph}, transf)
    ))
  let solve = "(Ptree_tree[I], (I) -> List[Positive], (Positive, A) -> A) -> Option[\{kildall_map}]"
  def("kildall_backward_dataflow_solver",
    (
      $|\{kildall_lat_args} ∀ solve : \{solve}, ∀ solve_all : \{solve},
      $| kildall_backward_dataflow_solver(eq, beq, ge, bot, lub, solve, solve_all) ==
      $| (\{kildall_lat} &&
      $|  \{kildall_backward_solution("solve(code, successors, transf)", false)} &&
      $|  \{kildall_backward_solution("solve_all(code, successors, transf)", true)})
    ))
}

///|
let kildall_exit_args : String =
  kildall_reverse_nodes + kildall_ns + " → (" + kildall_code_args

///|
fn prove_kildall_exit_points() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ns_field = (h : @kernel.Thm, index : Int) => {
    let expanded = @simp.rewrite_rule(@list.List([thm("kildall_node_set")]))(h)
    @bool.conjuncts_rule(expanded).to_array()[index]
  }
  lemma("kildall_sequential_target",
    (
      $|∀ code : Ptree_tree[I], ∀ pc : Positive, ∀ s : Positive,
      $| (match ptree_get(s, code) { NONE => F; SOME(i) => plt(s, pc) }) ==
      $| (∃ i : I, ptree_get(s, code) == SOME(i) && plt(s, pc))
    ),
    seq([gens, kildall_split("ptree_get((s : Positive), (code : Ptree_tree[I]))", "option"),
      kildall_asm_rw([@ind_types.distinctness("option"), @ind_types.injectivity("option")]), op_meson([])]))
  lemma("kildall_sequential_node_iff",
    (
      $|\{kildall_code_args} ∀ pc : Positive, ∀ instr : I, kildall_sequential_node(code, successors, pc, instr) ==
      $| (∃ s : Positive, ∃ i : I, MEM(s, successors(instr)) && ptree_get(s, code) == SOME(i) && plt(s, pc))
    ),
    seq([rw([thm("kildall_sequential_node"), @equal.gsym(@lists.thm("EX_MEM")), thm("kildall_sequential_target")]), op_meson([])]))
  let fold = "fold_left((ep : S) => (kv : (Positive, I)) => if kildall_sequential_node(code, successors, FST(kv), SND(kv)) { ep } else { add(FST(kv), ep) }, l, ep)"
  let contains_node = "∃ i : I, MEM((n, i), l) && !kildall_sequential_node(code, successors, n, i)"
  lemma("kildall_exit_points_fold",
    (
      $|\{kildall_exit_args} ∀ l : List[(Positive, I)], ∀ ep : S, ∀ n : Positive,
      $| isin(n, \{fold}) == (isin(n, ep) || (\{contains_node})))
    ),
    seq([gens, kildall_assume("ns"), @tactics.gen_tac, @tactics.gen_tac,
      @lists.list_induct_tac, gens,
      kildall_asm_rw([thm("fold_left"), @lists.thm("MEM")]),
      @class.cond_cases_tac, @tactics.use_then("ns", h => rw([ns_field(h, 1)])),
      op_meson([@pair.thm("PAIR"), @pair.thm("FST"), @pair.thm("SND")])]))
  lemma("kildall_exit_points_charact",
    (
      $|\{kildall_exit_args} ∀ n : Positive,
      $| isin(n, \{kildall_exit}) == (∃ i : I, ptree_get(n, code) == SOME(i) && !kildall_sequential_node(code, successors, n, i)))
    ),
    seq([gens, @tactics.disch_then(h => rw([thm("kildall_exit_points"), thm("ptree_fold_spec"),
      @drule.match_mp(thm("kildall_exit_points_fold"))(h), ns_field(h, 0)])),
      op_meson([thm("ptree_elements_correct"), thm("ptree_elements_complete")])]))
  // A sequential node has a strictly smaller successor with code. Hence
  // even a loop with no return instruction reaches a worklist seed.
  let graph = ["(code : Ptree_tree[I])", "(successors : (I) -> List[Positive])"]
  let wf = @bool.ispec(@common.tm("pos_to_num"), @wf.thm("WF_MEASURE"))
  let induction = @simp.rewrite_rule(@list.List([@wf.thm("WF_IND")]))(wf)
  let reachable = kildall_spec_at(@bool.gen_all(thm("kildall_reachable_rules")), graph)
  let prefix = "\{kildall_exit_args} ∀ pc : Positive, ∀ i : I, ptree_get(pc, code) == SOME(i) → (∃ x : Positive, isin(x, \{kildall_exit}) && "
  lemma("kildall_reachable_exit_points",
    prefix + "kildall_reachable(code, successors, pc, x)))",
    seq([gens, kildall_assume("ns"), @tactics.gen_tac, @tactics.gen_tac,
      @tactics.match_mp_tac(induction),
      @tactics.x_gen_tac(@common.tm("(pc : Positive)")),
      rw([@wf.thm("MEASURE")]), kildall_assume("ih"), gens, kildall_assume("pc"),
      @tactics.thenl(@class.asm_cases_tac(@common.tm("kildall_sequential_node((code : Ptree_tree[I]), (successors : (I) -> List[Positive]), (pc : Positive), (i : I))")), @list.List([
        seq([@tactics.pop_assum(h => @tactics.mp_tac(h)), rw([thm("kildall_sequential_node_iff"), thm("plt")]),
          @tactics.strip_tac, op_meson([@bool.conjunct2(reachable)])]),
        seq([@tactics.exists_tac(@common.tm("(pc : Positive)")),
          @tactics.use_then("ns", h => rw([@drule.match_mp(thm("kildall_exit_points_charact"))(h), @bool.conjunct1(reachable)])),
          op_meson([])]),
      ])),
    ]))
  lemma("kildall_reachable_exit_points_predecessor",
    prefix + "kildall_reachable(\{kildall_pred_graph}, x, pc)))",
    seq([gens, @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(thm("kildall_reachable_exit_points"))(h))),
      op_meson([thm("kildall_reachable_predecessors")])]))
}

///|
fn prove_kildall_backward() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let structures = seq([gens, kildall_assume("lat"), kildall_assume("ns")])
  let with_structures = (name : String, take : @tactics.ThmTactic) =>
    @tactics.use_then("lat", lat => @tactics.use_then("ns", ns =>
      take(cminorgen_apply(name, [lat, ns]))))
  let graph = ["kildall_make_predecessors((code : Ptree_tree[I]), (successors : (I) -> List[Positive]))", "(l : List[Positive]) => l", "(transf : (Positive, A) -> A)"]
  let reverse = (name : String) => seq([
    rw([thm(name)]), structures, gens,
    kildall_assume("solved"), kildall_assume("at"), kildall_assume("edge"),
    @tactics.use_then("at", at => @tactics.use_then("edge", edge =>
      @tactics.strip_assume_tac(cminorgen_apply("kildall_make_predecessors_correct_2", [at, edge])))),
  ])
  let forward = (name : String, args : Array[String]) =>
    with_structures(name, law => @tactics.mp_tac(kildall_spec_at(law, graph + args)))
  lemma("kildall_backward_fixpoint_allnodes_solution",
    kildall_backward_args + kildall_backward_solution(kildall_backward_all, true),
    seq([reverse("kildall_backward_fixpoint_allnodes"),
      forward("kildall_fixpoint_allnodes_solution", ["(res : \{kildall_map})", "(s : Positive)"]),
      rw([]), op_meson([])]))
  lemma("kildall_backward_fixpoint_solution",
    kildall_backward_args + kildall_backward_solution(kildall_backward_solve, false),
    seq([reverse("kildall_backward_fixpoint"), kildall_assume("missing"),
      @tactics.thenl(kildall_split("ptree_get((s : Positive), (code : Ptree_tree[I]))", "option"), @list.List([
        seq([@tactics.use_then("lat", h => kildall_label_fields("law", @simp.rewrite_rule(@list.List([thm("semilattice")]))(h))),
          op_meson([])]),
        seq([@tactics.use_then("ns", h => @tactics.mp_tac(kildall_spec_at(
          @drule.match_mp(thm("kildall_reachable_exit_points_predecessor"))(h),
          ["(code : Ptree_tree[I])", "(successors : (I) -> List[Positive])", "(s : Positive)"]))),
          forward("kildall_fixpoint_nodeset_solution",
            ["kildall_exit_points((empty : S), (add : (Positive, S) -> S), (code : Ptree_tree[I]), (successors : (I) -> List[Positive]))",
             "(res : \{kildall_map})"]),
          rw([]), op_meson([])]),
      ])),
    ]))
  let solver = "(code : Ptree_tree[I]) => (successors : (I) -> List[Positive]) => (transf : (Positive, A) -> A) => "
  lemma("kildall_backward_dataflow_solver_satisfied",
    kildall_backward_args +
    "kildall_backward_dataflow_solver(eq, beq, ge, bot, lub, \{solver}\{kildall_backward_solve}, \{solver}\{kildall_backward_all})",
    seq([rw([thm("kildall_backward_dataflow_solver")]), structures,
      @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
        @tactics.use_then("lat", h => @tactics.accept_tac(h)),
        with_structures("kildall_backward_fixpoint_solution", h => @tactics.accept_tac(h)),
        with_structures("kildall_backward_fixpoint_allnodes_solution", h => @tactics.accept_tac(h)),
      ])),
    ]))
}
