// CompCert v3.18, backend/Allocation.v lines 1143–1286 and
// backend/Allocproof.v lines 1694–1722. Copyright INRIA. Distributed
// under the INRIA Non-Commercial License Agreement. See LICENSE.
//
// LEq.eq is equality of membership. LEq.beq tests both inclusions.
// leq_beq_iff gives both directions of beq_correct. leq_semilattice
// packages the laws for the backward Kildall solver.
// Union folds add_equation over the first set. leq_union_iff proves
// its membership law, and the existing eqs_same theorem applies to the
// result, discharging the invariant on the two views of Coq's mkeqs.
// Errors form one top element. A join retains the leftmost error.

///|
fn define_allocation_leq() -> Unit raise {
  let cmp = "(Res[Allocation_eqs], Res[Allocation_eqs]) -> Bool"
  def("allocation_leq_eq", (
    $|(allocation_leq_eq : \{cmp})(OK(a), OK(b)) == (∀ q : Allocation_equation, MEM(q, a) == MEM(q, b)) &&
    #|allocation_leq_eq(OK(a), Error(m)) == F &&
    #|allocation_leq_eq(Error(m), OK(b)) == F &&
    #|allocation_leq_eq(Error(m), Error(n)) == T
  ))
  def("allocation_leq_beq", (
    $|(allocation_leq_beq : \{cmp})(OK(a), OK(b)) ==
    #|  (ALL((q : Allocation_equation) => MEM(q, b), a) && ALL((q : Allocation_equation) => MEM(q, a), b)) &&
    #|allocation_leq_beq(OK(a), Error(m)) == F &&
    #|allocation_leq_beq(Error(m), OK(b)) == F &&
    #|allocation_leq_beq(Error(m), Error(n)) == T
  ))
  def("allocation_leq_ge", (
    $|(allocation_leq_ge : \{cmp})(OK(a), OK(b)) == allocation_subset(b, a) &&
    #|allocation_leq_ge(OK(a), Error(m)) == F &&
    #|allocation_leq_ge(Error(m), y) == T
  ))
  def("allocation_leq_bot", "(allocation_leq_bot : Res[Allocation_eqs]) == OK(allocation_empty_eqs)")
  def("allocation_leq_lub", (
    #|(allocation_leq_lub : (Res[Allocation_eqs], Res[Allocation_eqs]) -> Res[Allocation_eqs])
    #|  (OK(a), OK(b)) == OK(ITLIST(allocation_add_equation, a, b)) &&
    #|allocation_leq_lub(OK(a), Error(m)) == Error(m) &&
    #|allocation_leq_lub(Error(m), y) == Error(m)
  ))
}

///|
fn define_allocation_analysis() -> Unit raise {
  define_allocation_leq()
  rec_def("allocation_successors_block_shape", thm("allocation_block_shape_recursion"), (
    #|(allocation_successors_block_shape : (Allocation_block_shape) -> List[Positive])(Alloc_BSnop(mv, s)) == [s] &&
    #|allocation_successors_block_shape(Alloc_BSmove(src, dst, mv, s)) == [s] &&
    #|allocation_successors_block_shape(Alloc_BSmakelong(src1, src2, dst, mv, s)) == [s] &&
    #|allocation_successors_block_shape(Alloc_BSlowlong(src, dst, mv, s)) == [s] &&
    #|allocation_successors_block_shape(Alloc_BShighlong(src, dst, mv, s)) == [s] &&
    #|allocation_successors_block_shape(Alloc_BSop(op, args, res, mv1, args', res', mv2, s)) == [s] &&
    #|allocation_successors_block_shape(Alloc_BSopdead(op, args, res, mv, s)) == [s] &&
    #|allocation_successors_block_shape(Alloc_BSload(chunk, addr, args, dst, mv1, args', dst', mv2, s)) == [s] &&
    #|allocation_successors_block_shape(Alloc_BSloaddead(chunk, addr, args, dst, mv, s)) == [s] &&
    #|allocation_successors_block_shape(Alloc_BSload2(addr, addr', args, dst, mv1, args1', dst1', mv2, args2', dst2', mv3, s)) == [s] &&
    #|allocation_successors_block_shape(Alloc_BSload2_1(addr, args, dst, mv1, args', dst', mv2, s)) == [s] &&
    #|allocation_successors_block_shape(Alloc_BSload2_2(addr, addr', args, dst, mv1, args', dst', mv2, s)) == [s] &&
    #|allocation_successors_block_shape(Alloc_BSstore(chunk, addr, args, src, mv1, args', src', s)) == [s] &&
    #|allocation_successors_block_shape(Alloc_BSstore2(addr, addr', args, src, mv1, args1', src1', mv2, args2', src2', s)) == [s] &&
    #|allocation_successors_block_shape(Alloc_BScall(sg, ros, args, res, mv1, ros', mv2, s)) == [s] &&
    #|allocation_successors_block_shape(Alloc_BStailcall(sg, ros, args, mv1, ros')) == NIL &&
    #|allocation_successors_block_shape(Alloc_BSbuiltin(ef, ba, br, mv1, ba', br', mv2, s)) == [s] &&
    #|allocation_successors_block_shape(Alloc_BScond(cond, args, mv, args', s1, s2)) == [s1, s2] &&
    #|allocation_successors_block_shape(Alloc_BSjumptable(arg, mv, arg', tbl)) == tbl &&
    #|allocation_successors_block_shape(Alloc_BSreturn(optarg, mv)) == NIL
  ))
  def("allocation_analyze", (
    $|∀ f : Rtl_function, ∀ env : \{cmty_te}, ∀ shapes : Ptree_tree[Allocation_block_shape],
    #| allocation_analyze(f, env, shapes) ==
    #|   kildall_backward_fixpoint_allnodes(allocation_leq_beq, allocation_leq_bot, allocation_leq_lub,
    #|     pheap_insert, kildall_nodeset_backward_pick, kildall_nodeset_all_nodes, shapes,
    #|     allocation_successors_block_shape, allocation_transfer(f, env, shapes))
  ))
}

///|
fn prove_allocation_leq() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ty = "Res[Allocation_eqs]"
  let x = "∀ x : \{ty}, "
  let xy = x + "∀ y : \{ty}, "
  let xyz = xy + "∀ z : \{ty}, "
  let single = seq([gens, cases_on("x", ty, "res")])
  let pair = seq([single, cases_on("y", ty, "res")])
  let triple = seq([pair, cases_on("z", ty, "res")])
  let eq = thm("allocation_leq_eq")
  let beq = thm("allocation_leq_beq")
  let ge = thm("allocation_leq_ge")
  let subset = thm("allocation_subset")
  lemma("allocation_leq_eq_refl", x + "allocation_leq_eq(x, x)",
    seq([single, rw([eq])]))
  lemma("allocation_leq_eq_sym", xy + "allocation_leq_eq(x, y) → allocation_leq_eq(y, x)",
    seq([pair, rw([eq]), op_meson([])]))
  lemma("allocation_leq_eq_trans", xyz +
    "allocation_leq_eq(x, y) → allocation_leq_eq(y, z) → allocation_leq_eq(x, z)",
    seq([triple, rw([eq]), op_meson([])]))
  lemma("allocation_leq_beq_iff", xy + "allocation_leq_beq(x, y) == allocation_leq_eq(x, y)",
    seq([pair, rw([eq, beq, @equal.gsym(@lists.thm("ALL_MEM"))]), op_meson([])]))
  lemma("allocation_leq_beq_correct", xy + "allocation_leq_beq(x, y) → allocation_leq_eq(x, y)",
    rw([thm("allocation_leq_beq_iff")]))
  lemma("allocation_leq_ge_refl", xy + "allocation_leq_eq(x, y) → allocation_leq_ge(x, y)",
    seq([pair, rw([eq, ge, subset]), op_meson([])]))
  lemma("allocation_leq_ge_trans", xyz +
    "allocation_leq_ge(x, y) → allocation_leq_ge(y, z) → allocation_leq_ge(x, z)",
    seq([triple, rw([ge, subset]), op_meson([])]))
  lemma("allocation_leq_ge_bot", x + "allocation_leq_ge(x, allocation_leq_bot)",
    seq([single, rw([ge, subset, thm("allocation_leq_bot"), thm("allocation_empty_eqs"), @lists.thm("MEM")])]))
  lemma("allocation_leq_union_iff", (
    #|∀ a : Allocation_eqs, ∀ b : Allocation_eqs, ∀ q : Allocation_equation,
    #| MEM(q, ITLIST(allocation_add_equation, a, b)) == (MEM(q, a) || MEM(q, b))
  ), seq([@lists.list_induct_tac,
    kildall_asm_rw([@lists.thm("ITLIST"), @lists.thm("MEM"), thm("allocation_add_iff")]), op_meson([])]))
  for (side, value) in [("left", "x"), ("right", "y")] {
    lemma("allocation_leq_ge_lub_" + side, xy +
      "allocation_leq_ge(allocation_leq_lub(x, y), \{value})",
      seq([pair, rw([ge, subset, thm("allocation_leq_lub"), thm("allocation_leq_union_iff")]), op_meson([])]))
  }
  let laws = ["eq_refl", "eq_sym", "eq_trans", "beq_correct", "ge_refl", "ge_trans", "ge_bot", "ge_lub_left", "ge_lub_right"]
  lemma("allocation_leq_semilattice", (
    #|semilattice(allocation_leq_eq, allocation_leq_beq, allocation_leq_ge, allocation_leq_bot, allocation_leq_lub)
  ), seq([
    rw([thm("semilattice")]),
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac),
      @list.List(laws.map(name => @tactics.match_accept_tac(thm("allocation_leq_" + name))))),
  ]))
}

///|
fn prove_allocation_analysis() -> Unit raise {
  prove_allocation_leq()
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let nodes = @kernel.inst_type(
    @list.List([(@kernel.type_of(@common.tm("(NIL : List[Positive])")), @kernel.mk_vartype("I"))]),
    thm("kildall_nodeset_backward"),
  )
  let backward = cminorgen_apply("kildall_backward_fixpoint_allnodes_solution", [
    thm("allocation_leq_semilattice"), nodes,
  ])
  let shapes = "(bsh : Ptree_tree[Allocation_block_shape])"
  let solution = kildall_spec_at(backward, [
    shapes, "allocation_successors_block_shape",
    "allocation_transfer((f : Rtl_function), (env : \{cmty_te}), \{shapes})",
  ])
  let success = @tactics.prove(@common.tm((
    #|∀ e : Allocation_eqs, ∀ y : Res[Allocation_eqs], allocation_leq_ge(OK(e), y) →
    #|  (∃ e' : Allocation_eqs, y == OK(e') && allocation_subset(e', e))
  )), seq([gens, cases_on("y", "Res[Allocation_eqs]", "res"), rw([thm("allocation_leq_ge")]), op_meson([])]))
  let args = (
    $|∀ f : Rtl_function, ∀ env : \{cmty_te}, ∀ bsh : Ptree_tree[Allocation_block_shape],
    #|∀ an : (Res[Allocation_eqs], Ptree_tree[Res[Allocation_eqs]]), ∀ pc : Positive,
    #|∀ bs : Allocation_block_shape, ∀ s : Positive, ∀ e : Allocation_eqs,
  )
  let edge = (
    #| allocation_analyze(f, env, bsh) == SOME(an) → ptree_get(pc, bsh) == SOME(bs) →
    #| MEM(s, allocation_successors_block_shape(bs)) → pmap_get(pc, an) == OK(e) →
  )
  let before = "allocation_transfer(f, env, bsh, s, pmap_get(s, an)) == OK(e')"
  lemma("allocation_analyze_successors", (
    $|\{args} \{edge} (∃ e' : Allocation_eqs, \{before} && allocation_subset(e', e))
  ), seq([gens, rw([thm("allocation_analyze")]), op_meson([solution, success])]))
  lemma("allocation_satisf_successors", (
    $|\{args} ∀ rs : \{rtlgen_rs}, ∀ ls : Ltl_locset, \{edge} allocation_satisf(rs, ls, e) →
    $|  (∃ e' : Allocation_eqs, \{before} && allocation_satisf(rs, ls, e'))
  ), seq([gens, op_meson([thm("allocation_analyze_successors"), thm("allocation_satisf_incr")])]))
}
