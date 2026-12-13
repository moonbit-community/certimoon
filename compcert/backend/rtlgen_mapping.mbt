// CompCert v3.18, backend/RTLgen.v, operations on mappings and
// optimized temporary generation. See rtlgen.mbt for the license.
// As in CminorSel, let variables are indexed by natural numbers.

///|
fn define_rtlgen_mapping() -> Unit raise {
  datatype("rtlgen_mapping",
    "enum Rtlgen_mapping { Rtlgen_Mkmapping(Ptree_tree[Positive], List[Positive]) }")
  def("rtlgen_map_vars",
    "(rtlgen_map_vars : (Rtlgen_mapping) -> Ptree_tree[Positive])(Rtlgen_Mkmapping(vars, lets)) == vars")
  def("rtlgen_map_letvars",
    "(rtlgen_map_letvars : (Rtlgen_mapping) -> List[Positive])(Rtlgen_Mkmapping(vars, lets)) == lets")
  def("rtlgen_init_mapping", "rtlgen_init_mapping == Rtlgen_Mkmapping(ptree_empty, NIL)")
  def("rtlgen_add_var", (
    #|∀ m : Rtlgen_mapping, ∀ id : Positive, ∀ s : Rtlgen_state, rtlgen_add_var(m, id, s) ==
    #|  rtlgen_bind(rtlgen_new_reg, (r : Positive) =>
    #|    rtlgen_ret((r, Rtlgen_Mkmapping(ptree_set(id, r, rtlgen_map_vars(m)), rtlgen_map_letvars(m)))), s)
  ))
  rec_def("rtlgen_add_vars", @ind_types.thm("list_RECURSION"), (
    #|(rtlgen_add_vars : (Rtlgen_mapping, List[Positive], Rtlgen_state) ->
    #|  Res[((List[Positive], Rtlgen_mapping), Rtlgen_state)])(m, NIL, s) == rtlgen_ret((NIL, m), s) &&
    #|rtlgen_add_vars(m, CONS(id, ids), s) ==
    #|  rtlgen_bind2(rtlgen_add_vars(m, ids), (rl : List[Positive]) => (m1 : Rtlgen_mapping) =>
    #|    rtlgen_bind2(rtlgen_add_var(m1, id), (r : Positive) => (m2 : Rtlgen_mapping) =>
    #|      rtlgen_ret((CONS(r, rl), m2))), s)
  ))
  let missing = @lib.coq_string("RTLgen: unbound variable ")
  def("rtlgen_find_var", (
    #|∀ m : Rtlgen_mapping, ∀ id : Positive, ∀ s : Rtlgen_state,
    #|rtlgen_find_var(m, id, s) == (match ptree_get(id, rtlgen_map_vars(m)) {
    $|  NONE => rtlgen_error([MSG(\{missing}), CTX(id)], s);
    #|  SOME(r) => rtlgen_ret(r, s)
    #|})
  ))
  def("rtlgen_add_letvar", (
    #|∀ m : Rtlgen_mapping, ∀ r : Positive, rtlgen_add_letvar(m, r) ==
    #|  Rtlgen_Mkmapping(rtlgen_map_vars(m), CONS(r, rtlgen_map_letvars(m)))
  ))
  def("rtlgen_find_letvar", (
    #|∀ m : Rtlgen_mapping, ∀ idx : Num, ∀ s : Rtlgen_state,
    #|rtlgen_find_letvar(m, idx, s) == (match list_nth_z(rtlgen_map_letvars(m), int_of_num(idx)) {
    $|  NONE => rtlgen_error(msg(\{@lib.coq_string("RTLgen: unbound let variable")}), s);
    #|  SOME(r) => rtlgen_ret(r, s)
    #|})
  ))
}

///|
fn define_rtlgen_allocation() -> Unit raise {
  def("rtlgen_alloc_reg", (
    #|∀ m : Rtlgen_mapping, ∀ a : Cminorsel_expr, ∀ s : Rtlgen_state, rtlgen_alloc_reg(m, a, s) ==
    #|  (match a {
    #|    CminorSel_Evar(id) => rtlgen_find_var(m, id, s);
    #|    CminorSel_Eletvar(n) => rtlgen_find_letvar(m, n, s);
    #|    other => rtlgen_new_reg(s)
    #|  })
  ))
  rec_def("rtlgen_alloc_regs", thm("cminorsel_expr_recursion"), (
    #|(rtlgen_alloc_regs : (Rtlgen_mapping, Cminorsel_exprlist, Rtlgen_state) ->
    #|  Res[(List[Positive], Rtlgen_state)])(m, CminorSel_Enil, s) == rtlgen_ret(NIL, s) &&
    #|rtlgen_alloc_regs(m, CminorSel_Econs(a, al), s) ==
    #|  rtlgen_bind(rtlgen_alloc_reg(m, a), (r : Positive) =>
    #|    rtlgen_bind(rtlgen_alloc_regs(m, al), (rl : List[Positive]) => rtlgen_ret(CONS(r, rl))), s)
  ))
  def("rtlgen_alloc_optreg", (
    #|∀ m : Rtlgen_mapping, ∀ dst : Option[Positive], ∀ s : Rtlgen_state, rtlgen_alloc_optreg(m, dst, s) ==
    #|  (match dst { SOME(id) => rtlgen_find_var(m, id, s); NONE => rtlgen_new_reg(s) })
  ))
}

///|
/// RTLgenspec.v, validity and freshness.
fn define_rtlgen_validity() -> Unit raise {
  def("rtlgen_reg_valid",
    "∀ r : Positive, ∀ s : Rtlgen_state, rtlgen_reg_valid(r, s) == plt(r, rtlgen_st_nextreg(s))")
  def("rtlgen_reg_fresh",
    "∀ r : Positive, ∀ s : Rtlgen_state, rtlgen_reg_fresh(r, s) == !plt(r, rtlgen_st_nextreg(s))")
  def("rtlgen_regs_valid", (
    #|∀ rl : List[Positive], ∀ s : Rtlgen_state, rtlgen_regs_valid(rl, s) ==
    #|  (∀ r : Positive, MEM(r, rl) → rtlgen_reg_valid(r, s))
  ))
  def("rtlgen_reg_in_map", (
    #|∀ m : Rtlgen_mapping, ∀ r : Positive, rtlgen_reg_in_map(m, r) ==
    #|  ((∃ id : Positive, ptree_get(id, rtlgen_map_vars(m)) == SOME(r)) || MEM(r, rtlgen_map_letvars(m)))
  ))
  def("rtlgen_map_valid", (
    #|∀ m : Rtlgen_mapping, ∀ s : Rtlgen_state, rtlgen_map_valid(m, s) ==
    #|  (∀ r : Positive, rtlgen_reg_in_map(m, r) → rtlgen_reg_valid(r, s))
  ))
}
