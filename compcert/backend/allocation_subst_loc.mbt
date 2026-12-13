// CompCert v3.18, backend/Allocation.v, location substitution and
// compatibility checks. See allocation.mbt for the license.
//
// All three substitutions validate the original overlap range before
// replacing it. Disjoint equations survive, each exact hit contributes
// one or two equations, and the location-ordered view removes duplicate
// results. No generated equation is processed again. The common image
// lemma replaces Allocproof.v's AVL-specific partial_fold_ind.

///|
fn define_allocation_subst_loc() -> Unit raise {
  def("allocation_subst_loc_map", (
    #|∀ dst : Loc, ∀ ok : (Allocation_equation) -> Bool,
    #|∀ image : (Allocation_equation) -> Allocation_eqs, ∀ e : Allocation_eqs,
    #|allocation_subst_loc_map(dst, ok, image, e) ==
    #|  (if ALL((q : Allocation_equation) => allocation_eloc(q) == dst && ok(q), allocation_equations_loc(dst, e)) {
    #|    SOME(allocation_eqs2(APPEND(
    #|      FILTER((q : Allocation_equation) => loc_diff(dst, allocation_eloc(q)), e),
    #|      ITLIST((q : Allocation_equation) => (acc : Allocation_eqs) => APPEND(image(q), acc),
    #|        allocation_equations_loc(dst, e), NIL))))
    #|  } else { NONE })
  ))
  def("allocation_subst_loc", (
    #|∀ l1 : Loc, ∀ l2 : Loc, ∀ e : Allocation_eqs,
    #|allocation_subst_loc(l1, l2, e) == allocation_subst_loc_map(l1,
    #|  (q : Allocation_equation) => T,
    #|  (q : Allocation_equation) => [Alloc_Eq(allocation_ekind(q), allocation_ereg(q), l2)], e)
  ))
  def("allocation_subst_loc_part", (
    #|∀ l1 : Loc, ∀ l2 : Loc, ∀ k : Allocation_equation_kind, ∀ e : Allocation_eqs,
    #|allocation_subst_loc_part(l1, l2, k, e) == allocation_subst_loc_map(l1,
    #|  (q : Allocation_equation) => allocation_ekind(q) == k,
    #|  (q : Allocation_equation) => [Alloc_Eq(Alloc_Full, allocation_ereg(q), l2)], e)
  ))
  def("allocation_subst_loc_pair", (
    #|∀ l1 : Loc, ∀ l2 : Loc, ∀ l2' : Loc, ∀ e : Allocation_eqs,
    #|allocation_subst_loc_pair(l1, l2, l2', e) == allocation_subst_loc_map(l1,
    #|  (q : Allocation_equation) => allocation_ekind(q) == Alloc_Full,
    #|  (q : Allocation_equation) => [Alloc_Eq(Alloc_High, allocation_ereg(q), l2),
    #|    Alloc_Eq(Alloc_Low, allocation_ereg(q), l2')], e)
  ))
  def("allocation_sel_type", (
    #|(allocation_sel_type : (Allocation_equation_kind, Typ) -> Typ)(Alloc_Full, ty) == ty &&
    #|allocation_sel_type(Alloc_Low, ty) == Tint && allocation_sel_type(Alloc_High, ty) == Tint
  ))
  let types = "∀ env : \{cmty_te}, ∀ l : Loc, ∀ e : Allocation_eqs, "
  def("allocation_loc_type_compat", types + (
    #|allocation_loc_type_compat(env, l, e) ==
    #|  ALL((q : Allocation_equation) => subtype(allocation_sel_type(allocation_ekind(q), env(allocation_ereg(q))),
    #|    loc_type(l)), allocation_equations_loc(l, e))
  ))
  def("allocation_long_type_compat", types + (
    #|allocation_long_type_compat(env, l, e) ==
    #|  ALL((q : Allocation_equation) => subtype(env(allocation_ereg(q)), Tlong), allocation_equations_loc(l, e))
  ))
  def("allocation_well_typed_move", types + (
    #|allocation_well_typed_move(env, l, e) ==
    #|  (match l { R(r) => T; S(sl, ofs, ty) => allocation_loc_type_compat(env, l, e) })
  ))
}
