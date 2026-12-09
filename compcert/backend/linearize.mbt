// CompCert's backend/Linearize.v (v3.18), by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. DS supplies the Boolean lattice and NodeSetForward operations
// to Kildall's generic solver. Nodeset is the shared pset. The untrusted
// enumerate_aux parameter is an explicit oracle argument. HOL equality
// replaces peq, and the definitions validate the oracle's answer as in Coq.

///|
let linearize_reach_map = "(Bool, Ptree_tree[Bool])"

///|
let linearize_oracle = "(Ltl_function, (Bool, Ptree_tree[Bool])) -> List[Positive]"

///|
let linearize_oracle_arg = "∀ enumerate_aux : \{linearize_oracle}, "

///|
let linearize_set = "Ptree_tree[Unit]"

///|
let linearize_transfer = "(pc : Positive) => (r : Bool) => r"

///|
fn define_linearize() -> Unit raise {
  let set = linearize_set
  let map = linearize_reach_map
  let oracle = linearize_oracle_arg
  def("linearize_reachable_aux",
    "∀ f : Ltl_function, linearize_reachable_aux(f) == kildall_fixpoint(lboolean_beq, lboolean_bot, lboolean_lub, pheap_empty, pheap_insert, kildall_nodeset_forward_pick, ltl_fn_code(f), ltl_successors_block, \{linearize_transfer}, ltl_fn_entrypoint(f), T)")
  def("linearize_reachable",
    "∀ f : Ltl_function, linearize_reachable(f) == (match linearize_reachable_aux(f) { NONE => pmap_init(T); SOME(rs) => rs })")
  let duplicate = @lib.coq_string("Linearize: duplicates in enumeration")
  let wrong = @lib.coq_string("Linearize: wrong enumeration")
  def("linearize_nodeset_of_list",
    (
      $|(linearize_nodeset_of_list : (List[Positive], \{set}) -> Res[\{set}])(NIL, s) == OK(s) &&
      $|linearize_nodeset_of_list(CONS(h, t), s) ==
      $|  (if pset_mem(h, s) { Error(msg(\{duplicate})) } else { linearize_nodeset_of_list(t, pset_add(h, s)) })
    ))
  def("linearize_check_reachable_aux",
    "∀ reach : \{map}, ∀ s : \{set}, ∀ ok : Bool, ∀ pc : Positive, ∀ bb : Ltl_bblock, linearize_check_reachable_aux(reach, s, ok, pc, bb) == (if pmap_get(pc, reach) { ok && pset_mem(pc, s) } else { ok })")
  def("linearize_check_reachable",
    "∀ f : Ltl_function, ∀ reach : \{map}, ∀ s : \{set}, linearize_check_reachable(f, reach, s) == ptree_fold(linearize_check_reachable_aux(reach, s), ltl_fn_code(f), T)")
  def("linearize_enumerate",
    (
      $|\{oracle} ∀ f : Ltl_function,
      $|linearize_enumerate(enumerate_aux, f) ==
      $|  ((reach : \{map}) =>
      $|  ((enum_nodes : List[Positive]) =>
      $|  bind(linearize_nodeset_of_list(enum_nodes, pset_empty), (s : \{set}) =>
      $|    if linearize_check_reachable(f, reach, s) { OK(enum_nodes) } else { Error(msg(\{wrong})) }))(enumerate_aux(f, reach)))(linearize_reachable(f))
    ))
  def("linearize_starts_with",
    (
      #|(linearize_starts_with : (Positive, Linear_code) -> Bool)(lbl, NIL) == F &&
      #|linearize_starts_with(lbl, CONS(i, k)) == (match i {
      #|  Linear_Llabel(lbl') => if lbl == lbl' { T } else { linearize_starts_with(lbl, k) };
      #|  other => F
      #|})
    ))
  def("linearize_add_branch",
    "∀ s : Positive, ∀ k : Linear_code, linearize_add_branch(s, k) == (if linearize_starts_with(s, k) { k } else { CONS(Linear_Lgoto(s), k) })")
  def("linearize_linearize_block",
    (
      #|(linearize_linearize_block : (Ltl_bblock, Linear_code) -> Linear_code)(NIL, k) == k &&
      #|linearize_linearize_block(CONS(i, b), k) == (match i {
      #|  Lop(op, args, res) => CONS(Linear_Lop(op, args, res), linearize_linearize_block(b, k));
      #|  Lload(chunk, addr, args, dst) => CONS(Linear_Lload(chunk, addr, args, dst), linearize_linearize_block(b, k));
      #|  Lgetstack(sl, ofs, ty, dst) => CONS(Linear_Lgetstack(sl, ofs, ty, dst), linearize_linearize_block(b, k));
      #|  Lsetstack(src, sl, ofs, ty) => CONS(Linear_Lsetstack(src, sl, ofs, ty), linearize_linearize_block(b, k));
      #|  Lstore(chunk, addr, args, src) => CONS(Linear_Lstore(chunk, addr, args, src), linearize_linearize_block(b, k));
      #|  Lcall(sg, ros) => CONS(Linear_Lcall(sg, ros), linearize_linearize_block(b, k));
      #|  Ltailcall(sg, ros) => CONS(Linear_Ltailcall(sg, ros), k);
      #|  Lbuiltin(ef, args, res) => CONS(Linear_Lbuiltin(ef, args, res), linearize_linearize_block(b, k));
      #|  Lbranch(s) => linearize_add_branch(s, k);
      #|  Lcond(cond, args, s1, s2) => if linearize_starts_with(s1, k) {
      #|    CONS(Linear_Lcond(negate_condition(cond), args, s2), linearize_add_branch(s1, k))
      #|  } else { CONS(Linear_Lcond(cond, args, s1), linearize_add_branch(s2, k)) };
      #|  Ljumptable(arg, tbl) => CONS(Linear_Ljumptable(arg, tbl), k);
      #|  Lreturn => CONS(Linear_Lreturn, k)
      #|})
    ))
  def("linearize_linearize_node",
    "∀ f : Ltl_function, ∀ pc : Positive, ∀ k : Linear_code, linearize_linearize_node(f, pc, k) == (match ptree_get(pc, ltl_fn_code(f)) { NONE => k; SOME(b) => CONS(Linear_Llabel(pc), linearize_linearize_block(b, k)) })")
  def("linearize_linearize_body",
    "∀ f : Ltl_function, ∀ enum_nodes : List[Positive], linearize_linearize_body(f, enum_nodes) == list_fold_right(linearize_linearize_node(f), enum_nodes, NIL)")
  def("linearize_transf_function",
    (
      $|\{oracle} ∀ f : Ltl_function,
      $|linearize_transf_function(enumerate_aux, f) ==
      $|  bind(linearize_enumerate(enumerate_aux, f), (enum_nodes : List[Positive]) =>
      $|    OK(Linear_Mkfunction(ltl_fn_sig(f), ltl_fn_stacksize(f),
      $|        linearize_add_branch(ltl_fn_entrypoint(f), linearize_linearize_body(f, enum_nodes)))))
    ))
  def("linearize_transf_fundef",
    "\{oracle} ∀ f : Ltl_fundef, linearize_transf_fundef(enumerate_aux, f) == transf_partial_fundef(linearize_transf_function(enumerate_aux), f)")
  def("linearize_transf_program",
    "\{oracle} ∀ p : Ltl_program, linearize_transf_program(enumerate_aux, p) == transform_partial_program(linearize_transf_fundef(enumerate_aux), p)")
}
