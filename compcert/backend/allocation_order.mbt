// CompCert v3.18, backend/Allocation.v lines 376–516, 572–573, 583–589
// and backend/Allocproof.v lines 542–573 and 602–660, by Xavier Leroy.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. See LICENSE.
//
// The equation types use the Alloc_ constructors. Equality, its three
// laws and the equality tests use HOL equality. Compare is trichotomy.
// OrderedEqKind compares the positive indices directly. Pos.leb is ple.
// The location selectors test the strict inequalities ruled out by the
// two accepted cases of OrderedLoc.compare. The prime in OrderedEquation'
// follows the member name because HOL identifiers can end in a prime.
// equation_ext recovers record equality from the three projections.

///|
fn define_allocation_equation() -> Unit raise {
  datatype("allocation_equation_kind", "enum Allocation_equation_kind { Alloc_Full; Alloc_Low; Alloc_High }")
  datatype("allocation_equation", "enum Allocation_equation { Alloc_Eq(Allocation_equation_kind, Positive, Loc) }")
  for (name, field) in [("ekind", "k"), ("ereg", "r"), ("eloc", "l")] {
    def("allocation_" + name,
      "∀ k : Allocation_equation_kind, ∀ r : Positive, ∀ l : Loc, allocation_\{name}(Alloc_Eq(k, r, l)) == \{field}")
  }
}

///|
fn define_allocation_order() -> Unit raise {
  define_allocation_equation()
  def("allocation_indexedeqkind_index", (
    #|∀ k : Allocation_equation_kind, allocation_indexedeqkind_index(k) ==
    #| (match k { Alloc_Full => XH; Alloc_Low => XO(XH); Alloc_High => XI(XH) })
  ))
  def("allocation_orderedeqkind_lt", (
    #|∀ x : Allocation_equation_kind, ∀ y : Allocation_equation_kind,
    #| allocation_orderedeqkind_lt(x, y) == plt(allocation_indexedeqkind_index(x), allocation_indexedeqkind_index(y))
  ))
  def("allocation_orderedequation_lt", (
    #|∀ x : Allocation_equation, ∀ y : Allocation_equation, allocation_orderedequation_lt(x, y) ==
    #| (plt(allocation_ereg(x), allocation_ereg(y)) || (allocation_ereg(x) == allocation_ereg(y) &&
    #|  (orderedloc_lt(allocation_eloc(x), allocation_eloc(y)) || (allocation_eloc(x) == allocation_eloc(y) &&
    #|   allocation_orderedeqkind_lt(allocation_ekind(x), allocation_ekind(y))))))
  ))
  def("allocation_orderedequation_lt'", (
    #|∀ x : Allocation_equation, ∀ y : Allocation_equation, allocation_orderedequation_lt'(x, y) ==
    #| (orderedloc_lt(allocation_eloc(x), allocation_eloc(y)) || (allocation_eloc(x) == allocation_eloc(y) &&
    #|  (plt(allocation_ereg(x), allocation_ereg(y)) || (allocation_ereg(x) == allocation_ereg(y) &&
    #|   allocation_orderedeqkind_lt(allocation_ekind(x), allocation_ekind(y))))))
  ))
  def("allocation_select_reg_l",
    "∀ r : Positive, ∀ q : Allocation_equation, allocation_select_reg_l(r, q) == ple(r, allocation_ereg(q))")
  def("allocation_select_reg_h",
    "∀ r : Positive, ∀ q : Allocation_equation, allocation_select_reg_h(r, q) == ple(allocation_ereg(q), r)")
  def("allocation_select_loc_l",
    "∀ l : Loc, ∀ q : Allocation_equation, allocation_select_loc_l(l, q) == !orderedloc_lt(allocation_eloc(q), orderedloc_diff_low_bound(l))")
  def("allocation_select_loc_h",
    "∀ l : Loc, ∀ q : Allocation_equation, allocation_select_loc_h(l, q) == !orderedloc_lt(orderedloc_diff_high_bound(l), allocation_eloc(q))")
}

///|
fn prove_allocation_order() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let kind = "Allocation_equation_kind"
  let kinds = "∀ x : \{kind}, ∀ y : \{kind}, "
  lemma("allocation_indexedeqkind_index_inj",
    kinds + "allocation_indexedeqkind_index(x) == allocation_indexedeqkind_index(y) → x == y",
    seq([gens, cases_on("x", kind, "allocation_equation_kind"), cases_on("y", kind, "allocation_equation_kind"),
      rw([thm("allocation_indexedeqkind_index"), thm("positive_distinct"), @equal.gsym(thm("positive_distinct"))])]))
  let index_lt = thm("allocation_orderedeqkind_lt")
  lemma("allocation_orderedeqkind_lt_trans",
    kinds + "∀ z : \{kind}, allocation_orderedeqkind_lt(x, y) → allocation_orderedeqkind_lt(y, z) → allocation_orderedeqkind_lt(x, z)",
    seq([rw([index_lt]), op_meson([thm("Plt_trans")])]))
  lemma("allocation_orderedeqkind_lt_not_eq",
    kinds + "allocation_orderedeqkind_lt(x, y) → !(x == y)",
    seq([rw([index_lt]), op_meson([thm("Plt_strict")])]))
  let plt_compare = @tactics.prove(@common.tm((
    #|∀ p : Positive, ∀ q : Positive, plt(p, q) || p == q || plt(q, p)
  )), seq([rw([thm("plt")]), op_meson([@arith.thm("LT_CASES"), thm("pos_to_num_inj")])]))
  lemma("allocation_orderedeqkind_compare",
    kinds + "allocation_orderedeqkind_lt(x, y) || x == y || allocation_orderedeqkind_lt(y, x)",
    seq([rw([index_lt]), op_meson([plt_compare, thm("allocation_indexedeqkind_index_inj")])]))
  let equations = "∀ x : Allocation_equation, ∀ y : Allocation_equation, "
  lemma("allocation_equation_ext",
    equations + "allocation_ereg(x) == allocation_ereg(y) → allocation_eloc(x) == allocation_eloc(y) → allocation_ekind(x) == allocation_ekind(y) → x == y",
    seq([gens, cases_on("x", "Allocation_equation", "allocation_equation"),
      cases_on("y", "Allocation_equation", "allocation_equation"),
      rw([thm("allocation_ereg"), thm("allocation_eloc"), thm("allocation_ekind"), @ind_types.injectivity("allocation_equation")]),
      op_meson([])]))
  let trans = [thm("Plt_trans"), thm("orderedloc_lt_trans"), thm("allocation_orderedeqkind_lt_trans")]
  let strict = [thm("Plt_ne"), thm("orderedloc_lt_not_eq"), thm("allocation_orderedeqkind_lt_not_eq")]
  let compare = [plt_compare, thm("orderedloc_compare"), thm("allocation_orderedeqkind_compare"), thm("allocation_equation_ext")]
  for suffix in ["", "'"] {
    let prefix = "allocation_orderedequation"
    let lt = prefix + "_lt" + suffix
    let order = thm(lt)
    lemma(prefix + "_lt_trans" + suffix,
      equations + "∀ z : Allocation_equation, \{lt}(x, y) → \{lt}(y, z) → \{lt}(x, z)",
      seq([gens, rw([order]), @tactics.repeat_tac(@tactics.strip_tac), op_meson(trans)]))
    lemma(prefix + "_lt_not_eq" + suffix,
      equations + "\{lt}(x, y) → !(x == y)",
      seq([gens, rw([order]), op_meson(strict)]))
    lemma(prefix + "_compare" + suffix,
      equations + "\{lt}(x, y) || x == y || \{lt}(y, x)",
      seq([gens, rw([order]), op_meson(compare)]))
  }
  for (field, key, ty, order, laws) in [
    ("reg", "r", "Positive", "allocation_orderedequation_lt", [thm("Plt_Ple"), thm("Ple_trans")]),
    ("loc", "l", "Loc", "allocation_orderedequation_lt'", [thm("orderedloc_lt_trans")]),
  ] {
    for (side, args) in [("l", "q1, q2"), ("h", "q2, q1")] {
      let select = "allocation_select_" + field + "_" + side
      lemma(select + "_monotone", (
        $|∀ \{key} : \{ty}, ∀ q1 : Allocation_equation, ∀ q2 : Allocation_equation,
        $| (q1 == q2 || \{order}(\{args})) → \{select}(\{key}, q1) → \{select}(\{key}, q2)
      ), seq([gens, rw([thm(select), thm(order)]), op_meson(laws)]))
    }
  }
  let reg = "∀ r : Positive, ∀ q : Allocation_equation, "
  lemma("allocation_select_reg_charact",
    reg + "(allocation_select_reg_l(r, q) && allocation_select_reg_h(r, q)) == (allocation_ereg(q) == r)",
    seq([rw([thm("allocation_select_reg_l"), thm("allocation_select_reg_h"), thm("ple"), @arith.thm("LE_ANTISYM")]),
      op_meson([thm("pos_to_num_inj")])]))
  lemma("allocation_select_loc_charact", (
    #|∀ l : Loc, ∀ q : Allocation_equation,
    #| (!allocation_select_loc_l(l, q) || !allocation_select_loc_h(l, q)) == loc_diff(l, allocation_eloc(q))
  ), seq([rw([thm("allocation_select_loc_l"), thm("allocation_select_loc_h")]),
    op_meson([thm("orderedloc_outside_interval_diff"), thm("orderedloc_diff_outside_interval")])]))
}
