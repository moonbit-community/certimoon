// CompCert's backend/Kildall.v (v3.18), by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. Covers NODE_SET, REACHABLE, DATAFLOW_SOLVER, Dataflow_Solver
// and the two heap-based node sets. Predecessor, BACKWARD_DATAFLOW_SOLVER,
// Backward_Dataflow_Solver, and the extended-basic-block solver and its
// signatures wait for their users.
//
// The functor takes the lattice and node-set operations it uses as
// leading arguments. NODE_SET and DATAFLOW_SOLVER are predicates at a
// fixed code payload type A, with their theorems polymorphic in A.
// The state retains the visited predicate used in Coq's proofs.
// kildall_update factors out adding a successor. optge_some_iff,
// step_left, step_right_cases and steps_preserve replace Coq inversions
// and repeated inductions. pmap_get_abstr_value and optge_abstr_some
// connect option order and abstract values. final_optge, final_solution,
// final_visited_solution and the update, propagation and steps invariant
// lemmas name intermediate facts in the fixpoint proofs. The node-set
// implementations share empty_spec, add_spec, all_nodes and its fold
// membership proof. The satisfaction theorems package each module's laws.

///|
let kildall_state = "Kildall_state[A, S]"

///|
let kildall_map = "(A, Ptree_tree[A])"

///|
let kildall_lat_args =
  "∀ eq : (A, A) -> Bool, ∀ beq : (A, A) -> Bool, ∀ ge : (A, A) -> Bool, ∀ bot : A, ∀ lub : (A, A) -> A, "

///|
let kildall_pick_args = "∀ pick : (S) -> Option[(Positive, S)], "

///|
let kildall_ns_args : String =
  "∀ empty : S, ∀ add : (Positive, S) -> S, " + kildall_pick_args +
  "∀ all_nodes : (Ptree_tree[I]) -> S, ∀ isin : (Positive, S) -> Bool, "

///|
let kildall_code_args =
  "∀ code : Ptree_tree[I], ∀ successors : (I) -> List[Positive], "

///|
let kildall_graph_args : String = kildall_code_args + "∀ transf : (Positive, A) -> A, "

///|
let kildall_step_args : String =
  "∀ beq : (A, A) -> Bool, ∀ bot : A, ∀ lub : (A, A) -> A, ∀ add : (Positive, S) -> S, " +
  kildall_pick_args + kildall_graph_args

///|
// Leave the module and section parameters schematic so the induction
// hypothesis keeps them fixed throughout the derivation.
#callsite(autofill(loc))
fn kildall_relation(name : String, clauses : String, loc~ : SourceLoc) -> Unit raise {
  let (rules, induction, cases) = @ind_defs.new_inductive_definition(@common.tm(clauses))
  record(name + "_rules", rules, "relation", loc~)
  record(name + "_induct", induction, "relation", listed=false, loc~)
  record(name + "_cases", cases, "relation", listed=false, loc~)
}

///|
fn define_kildall() -> Unit raise {
  let st = kildall_state
  let map = kildall_map
  def("kildall_node_set",
    (
      $|\{kildall_ns_args} kildall_node_set(empty, add, pick, all_nodes, isin) ==
      $|  ((∀ n : Positive, !isin(n, empty)) &&
      $|   (∀ n : Positive, ∀ n' : Positive, ∀ s : S, isin(n', add(n, s)) == (n == n' || isin(n', s))) &&
      $|   (∀ s : S, ∀ n : Positive, pick(s) == NONE → !isin(n, s)) &&
      $|   (∀ s : S, ∀ n : Positive, ∀ s' : S, pick(s) == SOME((n, s')) →
      $|      (∀ n' : Positive, isin(n', s) == (n == n' || isin(n', s')))) &&
      $|   (∀ code : Ptree_tree[I], ∀ n : Positive, ∀ instr : I,
      $|      ptree_get(n, code) == SOME(instr) → isin(n, all_nodes(code))))
    ))
  kildall_relation("kildall_reachable", (
    $|(∀ n : Positive, kildall_reachable((code : Ptree_tree[I]), (successors : (I) -> List[Positive]), n, n)) &&
    $|(∀ n1 : Positive, ∀ n2 : Positive, ∀ n3 : Positive, ∀ i : I,
    $| ptree_get(n1, code) == SOME(i) && MEM(n2, successors(i)) && kildall_reachable(code, successors, n2, n3) →
    $| kildall_reachable(code, successors, n1, n3))
  ))
  datatype("kildall_state",
    "enum Kildall_state { Kildall_Mkstate(Ptree_tree[A], S, (Positive) -> Bool) }")
  def("kildall_aval", "kildall_aval(Kildall_Mkstate(av, work, seen)) == av")
  def("kildall_worklist", "kildall_worklist(Kildall_Mkstate(av, work, seen)) == work")
  def("kildall_visited", "kildall_visited(Kildall_Mkstate(av, work, seen)) == seen")
  def("kildall_abstr_value",
    "∀ bot : A, ∀ n : Positive, ∀ s : \{st}, kildall_abstr_value(bot, n, s) == (match ptree_get(n, kildall_aval(s)) { NONE => bot; SOME(v) => v })")
  def("kildall_update",
    (
      $|∀ add : (Positive, S) -> S, ∀ s : \{st}, ∀ value : A, ∀ n : Positive,
      $| kildall_update(add, s, value, n) ==
      $| Kildall_Mkstate(ptree_set(n, value, kildall_aval(s)),
      $|   add(n, kildall_worklist(s)), (p : Positive) => p == n || kildall_visited(s)(p))
    ))
  def("kildall_propagate_succ",
    (
      $|∀ beq : (A, A) -> Bool, ∀ lub : (A, A) -> A, ∀ add : (Positive, S) -> S,
      $|∀ s : \{st}, ∀ out : A, ∀ n : Positive,
      $| kildall_propagate_succ(beq, lub, add, s, out, n) ==
      $| (match ptree_get(n, kildall_aval(s)) {
      $|   NONE => kildall_update(add, s, out, n);
      $|   SOME(old) => if beq(old, lub(old, out)) { s } else { kildall_update(add, s, lub(old, out), n) }
      $| })
    ))
  def("kildall_propagate_succ_list",
    (
      $|(kildall_propagate_succ_list : ((A, A) -> Bool, (A, A) -> A, (Positive, S) -> S, \{st}, A, List[Positive]) -> \{st})(beq, lub, add, s, out, NIL) == s &&
      $|kildall_propagate_succ_list(beq, lub, add, s, out, CONS(n, remaining)) ==
      $|  kildall_propagate_succ_list(beq, lub, add, kildall_propagate_succ(beq, lub, add, s, out, n), out, remaining)
    ))
  def("kildall_step",
    (
      $|\{kildall_step_args} ∀ s : \{st},
      $| kildall_step(beq, bot, lub, add, pick, code, successors, transf, s) ==
      $| (match pick(kildall_worklist(s)) {
      $|   NONE => INL((bot, kildall_aval(s)));
      $|   SOME((n, remaining)) => (match ptree_get(n, code) {
      $|     NONE => INR(Kildall_Mkstate(kildall_aval(s), remaining, kildall_visited(s)));
      $|     SOME(instr) => INR(kildall_propagate_succ_list(beq, lub, add,
      $|       Kildall_Mkstate(kildall_aval(s), remaining, kildall_visited(s)),
      $|       transf(n, kildall_abstr_value(bot, n, s)), successors(instr)))
      $|   })
      $| })
    ))
  let step = "kildall_step(beq, bot, lub, add, pick, code, successors, transf)"
  def("kildall_fixpoint_from",
    "\{kildall_step_args} ∀ start : \{st}, kildall_fixpoint_from(beq, bot, lub, add, pick, code, successors, transf, start) == primiter_iterate(\{step}, start)")
  def("kildall_start_state",
    (
      $|∀ empty : S, ∀ add : (Positive, S) -> S, ∀ enode : Positive, ∀ ev : A,
      $| kildall_start_state(empty, add, enode, ev) ==
      $| Kildall_Mkstate(ptree_set(enode, ev, ptree_empty), add(enode, empty), (n : Positive) => n == enode)
    ))
  def("kildall_start_state_nodeset",
    "∀ isin : (Positive, S) -> Bool, ∀ enodes : S, kildall_start_state_nodeset(isin, enodes) == Kildall_Mkstate((ptree_empty : Ptree_tree[A]), enodes, (n : Positive) => isin(n, enodes))")
  def("kildall_start_state_allnodes",
    "∀ all_nodes : (Ptree_tree[I]) -> S, ∀ code : Ptree_tree[I], kildall_start_state_allnodes(all_nodes, code) == Kildall_Mkstate((ptree_empty : Ptree_tree[A]), all_nodes(code), (n : Positive) => ∃ instr : I, ptree_get(n, code) == SOME(instr))")
  let from = "kildall_fixpoint_from(beq, bot, lub, add, pick, code, successors, transf"
  def("kildall_fixpoint",
    "∀ empty : S, \{kildall_step_args} ∀ ep : Positive, ∀ ev : A, kildall_fixpoint(beq, bot, lub, empty, add, pick, code, successors, transf, ep, ev) == \{from}, kildall_start_state(empty, add, ep, ev))")
  def("kildall_fixpoint_nodeset",
    "∀ isin : (Positive, S) -> Bool, \{kildall_step_args} ∀ enodes : S, kildall_fixpoint_nodeset(beq, bot, lub, add, pick, isin, code, successors, transf, enodes) == \{from}, kildall_start_state_nodeset(isin, enodes))")
  def("kildall_fixpoint_allnodes",
    "∀ all_nodes : (Ptree_tree[I]) -> S, \{kildall_step_args} kildall_fixpoint_allnodes(beq, bot, lub, add, pick, all_nodes, code, successors, transf) == \{from}, kildall_start_state_allnodes(all_nodes, code))")
  kildall_relation("kildall_optge", (
    $|(∀ l : A, ∀ l' : A, (ge : (A, A) -> Bool)(l, l') → kildall_optge(ge, SOME(l), SOME(l'))) &&
    $|(∀ ol : Option[A], kildall_optge(ge, ol, NONE))
  ))
  kildall_relation("kildall_steps", (
    $|(∀ s : \{st}, kildall_steps((step : (\{st}) -> Sum[\{map}, \{st}]), s, s)) &&
    $|(∀ s1 : \{st}, ∀ s2 : \{st}, ∀ s3 : \{st}, kildall_steps(step, s1, s2) && step(s2) == INR(s3) → kildall_steps(step, s1, s3))
  ))
  def("kildall_gs_stable",
    (
      $|∀ ge : (A, A) -> Bool, ∀ bot : A, ∀ isin : (Positive, S) -> Bool, \{kildall_graph_args} ∀ st : \{st},
      $| kildall_gs_stable(ge, bot, isin, code, successors, transf, st) ==
      $| (∀ n : Positive, kildall_visited(st)(n) →
      $|   isin(n, kildall_worklist(st)) ||
      $|   (∀ i : I, ∀ s : Positive, ptree_get(n, code) == SOME(i) → MEM(s, successors(i)) →
      $|     kildall_optge(ge, ptree_get(s, kildall_aval(st)), SOME(transf(n, kildall_abstr_value(bot, n, st))))))
    ))
  def("kildall_gs_defined",
    "∀ st : \{st}, kildall_gs_defined(st) == (∀ n : Positive, ∀ v : A, ptree_get(n, kildall_aval(st)) == SOME(v) → kildall_visited(st)(n))")
  def("kildall_good_state",
    "∀ ge : (A, A) -> Bool, ∀ bot : A, ∀ isin : (Positive, S) -> Bool, \{kildall_graph_args} ∀ st : \{st}, kildall_good_state(ge, bot, isin, code, successors, transf, st) == (kildall_gs_stable(ge, bot, isin, code, successors, transf, st) && kildall_gs_defined(st))")
  define_kildall_dataflow_solver()
}

///|
fn define_kildall_dataflow_solver() -> Unit raise {
  let map = kildall_map
  let solve = "((Ptree_tree[I], (I) -> List[Positive], (Positive, A) -> A, Positive, A) -> Option[\{map}])"
  def("kildall_dataflow_solver",
    (
      $|\{kildall_lat_args} ∀ solve : \{solve},
      $| kildall_dataflow_solver(eq, beq, ge, bot, lub, solve) ==
      $| (semilattice(eq, beq, ge, bot, lub) &&
      $|  (\{kildall_graph_args} ∀ ep : Positive, ∀ ev : A, ∀ res : \{map}, ∀ n : Positive, ∀ instr : I, ∀ s : Positive,
      $|   solve(code, successors, transf, ep, ev) == SOME(res) →
      $|   ptree_get(n, code) == SOME(instr) → MEM(s, successors(instr)) →
      $|   (∀ n : Positive, eq(transf(n, bot), bot)) → ge(pmap_get(s, res), transf(n, pmap_get(n, res)))) &&
      $|  (\{kildall_graph_args} ∀ ep : Positive, ∀ ev : A, ∀ res : \{map},
      $|   solve(code, successors, transf, ep, ev) == SOME(res) → ge(pmap_get(ep, res), ev)) &&
      $|  (\{kildall_graph_args} ∀ ep : Positive, ∀ ev : A, ∀ P : (A) -> Bool,
      $|   P(bot) → (∀ x : A, ∀ y : A, P(x) → P(y) → P(lub(x, y))) →
      $|   (∀ pc : Positive, ∀ instr : I, ∀ x : A, ptree_get(pc, code) == SOME(instr) → P(x) → P(transf(pc, x))) →
      $|   P(ev) → (∀ res : \{map}, ∀ pc : Positive,
      $|      solve(code, successors, transf, ep, ev) == SOME(res) → P(pmap_get(pc, res)))))
    ))
}
