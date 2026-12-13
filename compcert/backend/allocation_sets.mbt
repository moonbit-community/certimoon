// CompCert v3.18, backend/Allocation.v, finite sets of equations.
// See allocation.mbt for the license. The HOL representation stores
// the equations once. Membership, inclusion and equality are extensional.
// The two ordered enumerations supply the views used for range folds.
// Their membership laws give the invariant of Coq's redundant AVL sets
// even for list inputs with duplicates.

///|
fn define_allocation_sets() -> Unit raise {
  @preterm.new_type_abbrev("allocation_eqs", @term_syntax.parse_type("List[Allocation_equation]"))
  def("allocation_empty_eqs", "(allocation_empty_eqs : Allocation_eqs) == NIL")
  def("allocation_subset", (
    #|∀ e1 : Allocation_eqs, ∀ e2 : Allocation_eqs, allocation_subset(e1, e2) ==
    #|  (∀ q : Allocation_equation, MEM(q, e1) → MEM(q, e2))
  ))
  def("allocation_add_equation", (
    #|∀ q : Allocation_equation, ∀ e : Allocation_eqs,
    #|allocation_add_equation(q, e) == (if MEM(q, e) { e } else { CONS(q, e) })
  ))
  def("allocation_remove_equation", (
    #|∀ q : Allocation_equation, ∀ e : Allocation_eqs,
    #|allocation_remove_equation(q, e) == FILTER((x : Allocation_equation) => !(x == q), e)
  ))
}

///|
fn prove_allocation_sets() -> Unit raise {
  let ctx = "∀ q : Allocation_equation, ∀ q' : Allocation_equation, ∀ e : Allocation_eqs, "
  lemma("allocation_add_iff", ctx + "MEM(q, allocation_add_equation(q', e)) == (q == q' || MEM(q, e))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac), rw([thm("allocation_add_equation")]),
      @class.cond_cases_tac, rw([@lists.thm("MEM")]), op_meson([]),
    ]))
  lemma("allocation_remove_iff", ctx + "MEM(q, allocation_remove_equation(q', e)) == (!(q == q') && MEM(q, e))",
    seq([rw([thm("allocation_remove_equation"), @lists.thm("MEM_FILTER")]), op_meson([])]))
}

///|
let allocation_order_ty : String = "(Allocation_equation, Allocation_equation) -> Bool"

///|
fn define_allocation_views() -> Unit raise {
  let lt = allocation_order_ty
  rec_def("allocation_insert", @ind_types.thm("list_RECURSION"), (
    $|(allocation_insert : (\{lt}, Allocation_equation, Allocation_eqs) -> Allocation_eqs)(lt, q, NIL) == CONS(q, NIL) &&
    #|allocation_insert(lt, q, CONS(h, t)) ==
    #|  (if q == h { CONS(h, t) }
    #|   else if lt(q, h) { CONS(q, CONS(h, t)) } else { CONS(h, allocation_insert(lt, q, t)) })
  ))
  def("allocation_elements", (
    $|∀ lt : \{lt}, ∀ e : Allocation_eqs, allocation_elements(lt, e) == ITLIST(allocation_insert(lt), e, NIL)
  ))
  for (view, prime) in [("eqs1", ""), ("eqs2", "'")] {
    def("allocation_" + view, (
      $|∀ e : Allocation_eqs, allocation_\{view}(e) == allocation_elements(allocation_orderedequation_lt\{prime}, e)
    ))
  }
  def("allocation_elements_between", (
    #|∀ lo : (Allocation_equation) -> Bool, ∀ hi : (Allocation_equation) -> Bool, ∀ e : Allocation_eqs,
    #|allocation_elements_between(lo, hi, e) == FILTER((q : Allocation_equation) => lo(q) && hi(q), e)
  ))
  for (kind, key, view) in [("reg", "Positive", "eqs1"), ("loc", "Loc", "eqs2")] {
    let select = "allocation_select_" + kind
    let hits = "allocation_equations_\{kind}(x, e)"
    let ctx = "∀ x : \{key}, ∀ e : Allocation_eqs, "
    def("allocation_equations_" + kind, ctx + (
      $|\{hits} == allocation_elements_between(\{select}_l(x), \{select}_h(x), allocation_\{view}(e))
    ))
    def("allocation_" + kind + "_unconstrained", ctx + (
      $|allocation_\{kind}_unconstrained(x, e) == (\{hits} == NIL)
    ))
  }
  def("allocation_reg_loc_unconstrained", (
    #|∀ r : Positive, ∀ l : Loc, ∀ e : Allocation_eqs, allocation_reg_loc_unconstrained(r, l, e) ==
    #|  (allocation_reg_unconstrained(r, e) && allocation_loc_unconstrained(l, e))
  ))
}

///|
fn prove_allocation_elements() -> Unit raise {
  let order = "∀ lt : \{allocation_order_ty}, "
  let q = "∀ q : Allocation_equation, "
  let e = "∀ e : Allocation_eqs, "
  let mem = @lists.thm("MEM")
  let pairwise = @lists.thm("PAIRWISE")
  let all = @equal.gsym(@lists.thm("ALL_MEM"))
  let insert = thm("allocation_insert")
  let elements = thm("allocation_elements")
  lemma("allocation_mem_insert", order + q + "∀ h : Allocation_equation, " + e + (
    #|MEM(q, allocation_insert(lt, h, e)) == (q == h || MEM(q, e))
  ), seq([
    @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @lists.list_induct_tac,
    rw([insert, mem]), @tactics.repeat_tac(@class.cond_cases_tac), rw([mem]), op_meson([]),
  ]))
  let mem_insert = thm("allocation_mem_insert")
  let cons = [elements, @lists.thm("ITLIST"), mem, mem_insert]
  lemma("allocation_mem_elements", order + q + e + "MEM(q, allocation_elements(lt, e)) == MEM(q, e)",
    seq([rw([elements]), @tactics.gen_tac, @tactics.gen_tac, @lists.list_induct_tac, kildall_asm_rw(cons)]))
  let laws = order + (
    #|(∀ x : Allocation_equation, ∀ y : Allocation_equation, ∀ z : Allocation_equation,
    #|  lt(x, y) → lt(y, z) → lt(x, z)) →
    #|(∀ x : Allocation_equation, ∀ y : Allocation_equation, lt(x, y) || x == y || lt(y, x)) →
  )
  let intro = seq([@tactics.gen_tac, @tactics.disch_tac, @tactics.disch_tac])
  lemma("allocation_insert_sorted", laws + "(" + q + e + (
    #|PAIRWISE(lt, e) → PAIRWISE(lt, allocation_insert(lt, q, e)))
  ), seq([
    intro, @tactics.gen_tac, @lists.list_induct_tac,
    rw([insert, pairwise, all, mem]), @tactics.repeat_tac(@class.cond_cases_tac),
    rw([pairwise, all, mem, mem_insert]), op_meson([]),
  ]))
  lemma("allocation_elements_sorted", laws + "(" + e + "PAIRWISE(lt, allocation_elements(lt, e)))", seq([
    @tactics.gen_tac, @tactics.disch_then(trans => @tactics.disch_then(compare => seq([
      rw([elements]), @lists.list_induct_tac, rw([pairwise, @lists.thm("ITLIST")]),
      @tactics.match_mp_tac(cminorgen_apply("allocation_insert_sorted", [trans, compare])),
      @tactics.first_assum(h => @tactics.accept_tac(h)),
    ]))),
  ]))
  lemma("allocation_sorted_norepet", order + (
    #|(∀ x : Allocation_equation, ∀ y : Allocation_equation, lt(x, y) → !(x == y)) →
    #|  (∀ e : Allocation_eqs, PAIRWISE(lt, e) → list_norepet(e))
  ), seq([
    @tactics.gen_tac, @tactics.disch_tac, @lists.list_induct_tac,
    rw([pairwise, all, thm("list_norepet_nil_iff"), thm("list_norepet_cons_iff")]), op_meson([]),
  ]))
}

///|
fn prove_allocation_views() -> Unit raise {
  let q = "∀ q : Allocation_equation, "
  let e = "∀ e : Allocation_eqs, "
  let irrefl = thm("allocation_sorted_norepet")
  for (view, prime) in [("eqs1", ""), ("eqs2", "'")] {
    let name = "allocation_" + view
    let base = "allocation_orderedequation"
    let rel = base + "_lt" + prime
    let sorted = cminorgen_apply("allocation_elements_sorted", [thm(base + "_lt_trans" + prime), thm(base + "_compare" + prime)])
    lemma(name + "_sorted", e + "PAIRWISE(\{rel}, \{name}(e))", rw([thm(name), sorted]))
    lemma(name + "_norepet", e + "list_norepet(\{name}(e))",
      seq([@tactics.gen_tac, @tactics.match_mp_tac(@drule.match_mp(irrefl)(thm(base + "_lt_not_eq" + prime))), rw([thm(name + "_sorted")])]))
    lemma(name + "_iff", q + e + "MEM(q, \{name}(e)) == MEM(q, e)",
      rw([thm(name), thm("allocation_mem_elements")]))
  }
  lemma("allocation_eqs_same", e + q + "MEM(q, allocation_eqs2(e)) == MEM(q, allocation_eqs1(e))",
    rw([thm("allocation_eqs1_iff"), thm("allocation_eqs2_iff")]))
}

///|
// A location range includes partial overlaps as well as exact matches.
// In particular a double-width slot can start one word before the query.
fn prove_allocation_ranges() -> Unit raise {
  let nil = @tactics.prove(@common.tm((
    #|∀ e : Allocation_eqs, (e == NIL) == (∀ q : Allocation_equation, !MEM(q, e))
  )), seq([@lists.list_induct_tac, rw([@lists.thm("NOT_CONS_NIL"), @lists.thm("MEM")]), op_meson([])]))
  let q = "∀ q : Allocation_equation, "
  let e = "∀ e : Allocation_eqs, "
  let reg = "!(allocation_ereg(q) == r)"
  let loc = "loc_diff(l, allocation_eloc(q))"
  let between = thm("allocation_elements_between")
  lemma("allocation_in_elements_between", (
    #|∀ lo : (Allocation_equation) -> Bool, ∀ hi : (Allocation_equation) -> Bool,
    #|∀ e : Allocation_eqs, ∀ q : Allocation_equation,
    #|MEM(q, allocation_elements_between(lo, hi, e)) == ((lo(q) && hi(q)) && MEM(q, e))
  ), rw([between, @lists.thm("MEM_FILTER")]))
  for (kind, binder, key, view, outside) in [
    ("reg", "∀ r : Positive, ", "r", "eqs1", reg),
    ("loc", "∀ l : Loc, ", "l", "eqs2", loc),
  ] {
    let ctx = binder + e
    let subset = "allocation_equations_" + kind
    let free = "allocation_" + kind + "_unconstrained"
    let charact = thm("allocation_select_" + kind + "_charact")
    lemma(subset + "_iff", ctx + q +
      "MEM(q, \{subset}(\{key}, e)) == (MEM(q, e) && !(\{outside}))",
      seq([rw([thm(subset), thm("allocation_in_elements_between"), thm("allocation_" + view + "_iff")]),
        op_meson([charact])]))
    lemma(free + "_iff", ctx + "\{free}(\{key}, e) == (\{q} MEM(q, e) → \{outside})",
      seq([rw([thm(free), nil, thm(subset + "_iff")]), op_meson([])]))
    lemma(free + "_sound", ctx + q + "\{free}(\{key}, e) → MEM(q, e) → \{outside}",
      seq([rw([thm(free + "_iff")]), op_meson([])]))
  }
  lemma("allocation_reg_loc_unconstrained_sound", "∀ r : Positive, ∀ l : Loc, " + e + q +
    "allocation_reg_loc_unconstrained(r, l, e) → MEM(q, e) → \{reg} && \{loc}",
    seq([rw([thm("allocation_reg_loc_unconstrained")]),
      op_meson([thm("allocation_reg_unconstrained_sound"), thm("allocation_loc_unconstrained_sound")])]))
}
