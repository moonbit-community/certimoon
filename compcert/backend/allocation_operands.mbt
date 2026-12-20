// CompCert v3.18, backend/Allocation.v and backend/Allocproof.v.
// See allocation.mbt for the license. On RV64 adding argument and
// result equations rejects Twolong. The two val_longofwords_eq lemmas
// for 32-bit targets are therefore unnecessary. Removing equations
// retains the upstream check that split destinations must be distinct.

///|
fn define_allocation_operands() -> Unit raise {
  def("allocation_sel_val", (
    #|(allocation_sel_val : (Allocation_equation_kind, Val) -> Val)(Alloc_Full, v) == v &&
    #|allocation_sel_val(Alloc_Low, v) == val_loword(v) &&
    #|allocation_sel_val(Alloc_High, v) == val_hiword(v)
  ))
  def("allocation_satisf", (
    $|∀ rs : \{rtlgen_rs}, ∀ ls : Ltl_locset, ∀ e : Allocation_eqs,
    #|allocation_satisf(rs, ls, e) ==
    #|  (∀ q : Allocation_equation, MEM(q, e) →
    #|    val_lessdef(allocation_sel_val(allocation_ekind(q), pmap_get(allocation_ereg(q), rs)), ls(allocation_eloc(q))))
  ))
  rec_def("allocation_add_equations", @ind_types.thm("list_RECURSION"), (
    #|(allocation_add_equations : (List[Positive], List[Mreg], Allocation_eqs) -> Option[Allocation_eqs])
    #|  (NIL, ml, e) == (if ml == NIL { SOME(e) } else { NONE }) &&
    #|allocation_add_equations(CONS(r, rl), ml, e) ==
    #|  (match ml {
    #|    NIL => NONE;
    #|    CONS(m, ms) => allocation_add_equations(rl, ms, allocation_add_equation(Alloc_Eq(Alloc_Full, r, R(m)), e))
    #|  })
  ))
  rec_def("allocation_add_equations_args", @ind_types.thm("list_RECURSION"), (
    #|(allocation_add_equations_args :
    #|  (List[Positive], List[Typ], List[Rpair[Loc]], Allocation_eqs) -> Option[Allocation_eqs])
    #|  (NIL, tyl, ll, e) == (if tyl == NIL && ll == NIL { SOME(e) } else { NONE }) &&
    #|allocation_add_equations_args(CONS(r, rl), tyl, ll, e) ==
    #|  (match tyl {
    #|    NIL => NONE;
    #|    CONS(ty, ts) => match ll {
    #|      CONS(One(l), rest) => allocation_add_equations_args(rl, ts, rest, allocation_add_equation(Alloc_Eq(Alloc_Full, r, l), e));
    #|      other => NONE
    #|    }
    #|  })
  ))
  def("allocation_add_equations_res", (
    #|∀ r : Positive, ∀ ty : Typ, ∀ p : Rpair[Mreg], ∀ e : Allocation_eqs,
    #|allocation_add_equations_res(r, ty, p, e) ==
    #|  (match p { One(m) => SOME(allocation_add_equation(Alloc_Eq(Alloc_Full, r, R(m)), e)); Twolong(hi, lo) => NONE })
  ))
  def("allocation_remove_equations_res", (
    #|∀ r : Positive, ∀ p : Rpair[Mreg], ∀ e : Allocation_eqs,
    #|allocation_remove_equations_res(r, p, e) ==
    #|  (match p {
    #|    One(m) => SOME(allocation_remove_equation(Alloc_Eq(Alloc_Full, r, R(m)), e));
    #|    Twolong(hi, lo) => if lo == hi { NONE } else {
    #|      SOME(allocation_remove_equation(Alloc_Eq(Alloc_Low, r, R(lo)),
    #|        allocation_remove_equation(Alloc_Eq(Alloc_High, r, R(hi)), e)))
    #|    }
    #|  })
  ))
  def("allocation_add_equation_ros", (
    #|∀ ros : Sum[Positive, Positive], ∀ mos : Sum[Mreg, Positive], ∀ e : Allocation_eqs,
    #|allocation_add_equation_ros(ros, mos, e) ==
    #|  (match (ros, mos) {
    #|    (INL(r), INL(m)) => SOME(allocation_add_equation(Alloc_Eq(Alloc_Full, r, R(m)), e));
    #|    (INR(id), INR(id')) => if id == id' { SOME(e) } else { NONE };
    #|    other => NONE
    #|  })
  ))
}

///|
fn prove_allocation_satisf() -> Unit raise {
  let ctx = "∀ rs : \{rtlgen_rs}, ∀ ls : Ltl_locset, "
  let sat = thm("allocation_satisf")
  let sel = thm("allocation_sel_val")
  lemma("allocation_empty_eqs_satisf", ctx + "allocation_satisf(rs, ls, allocation_empty_eqs)",
    rw([sat, thm("allocation_empty_eqs"), @lists.thm("MEM")]))
  lemma("allocation_satisf_incr", ctx + (
    #|∀ e1 : Allocation_eqs, ∀ e2 : Allocation_eqs, allocation_satisf(rs, ls, e2) →
    #|  allocation_subset(e1, e2) → allocation_satisf(rs, ls, e1)
  ), seq([rw([sat, thm("allocation_subset")]), op_meson([])]))
  let undef = @tactics.prove(@common.tm(
    "∀ k : Allocation_equation_kind, allocation_sel_val(k, Vundef) == Vundef"), seq([
      @tactics.gen_tac, cases_on("k", "Allocation_equation_kind", "allocation_equation_kind"),
      rw([sel, thm("val_loword"), thm("val_hiword")]),
    ]))
  lemma("allocation_satisf_undef_reg", ctx + (
    #|∀ e : Allocation_eqs, ∀ r : Positive, allocation_satisf(rs, ls, e) →
    #|  allocation_satisf(pmap_set(r, Vundef, rs), ls, e)
  ), seq([
    rw([sat, thm("pmap_gsspec")]), @tactics.repeat_tac(@tactics.strip_tac), @class.cond_cases_tac,
    rw([undef, thm("val_lessdef_rules")]), op_meson([]),
  ]))
  let single = ctx + "∀ q : Allocation_equation, ∀ e : Allocation_eqs, "
  let less = "val_lessdef(allocation_sel_val(allocation_ekind(q), pmap_get(allocation_ereg(q), rs)), ls(allocation_eloc(q)))"
  let added = "allocation_satisf(rs, ls, allocation_add_equation(q, e))"
  lemma("allocation_add_equation_spec", single + "\{added} == (allocation_satisf(rs, ls, e) && \{less})",
    seq([rw([sat, thm("allocation_add_iff")]), op_meson([])]))
  let spec = thm("allocation_add_equation_spec")
  lemma("allocation_add_equation_lessdef", single + "\{added} → \{less}", seq([rw([spec]), op_meson([])]))
  lemma("allocation_add_equation_satisf", single + "\{added} → allocation_satisf(rs, ls, e)", seq([rw([spec]), op_meson([])]))
  lemma("allocation_remove_equation_satisf", single +
    "allocation_satisf(rs, ls, e) → allocation_satisf(rs, ls, allocation_remove_equation(q, e))",
    seq([rw([sat, thm("allocation_remove_iff")]), op_meson([])]))
}

///|
// On this target each accepted operand adds exactly one Full equation.
// For both lists, induction gives an equivalence for satisfaction of
// the whole result. Its projections are the two upstream lemmas.
fn prove_allocation_operands() -> Unit raise {
  prove_allocation_satisf()
  let states = "∀ rs : \{rtlgen_rs}, ∀ ls : Ltl_locset, "
  let eqs = "∀ e : Allocation_eqs, ∀ e' : Allocation_eqs, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let opt = [@ind_types.injectivity("option"), @ind_types.distinctness("option")]
  let full = [thm("allocation_add_equation_spec"), thm("allocation_ekind"), thm("allocation_ereg"),
    thm("allocation_eloc"), thm("allocation_sel_val")]
  let lists = opt + [@ind_types.distinctness("list"), @lists.thm("MAP"), thm("ltl_reglist"),
    thm("val_lessdef_list_nil"), thm("val_lessdef_list_cons"), thm("locmap_getpair")]
  let regs = "MAP((r : Positive) => pmap_get(r, rs), rl)"
  let step = @tactics.disch_then(ok => @tactics.first_assum(ih =>
    rw([@drule.match_mp(ih)(ok), @equal.gsym(@theorems.thm("CONJ_ASSOC"))] + full + lists)))
  let args = seq([cases_on("ll", "List[Rpair[Loc]]", "list"), cases_on("tyl", "List[Typ]", "list")])
  let locs = "MAP((p : Rpair[Loc]) => locmap_getpair(p, ls), ll)"
  for (suffix, params, actual, values, split, head, typed) in [
    ("", "∀ ml : List[Mreg], ", "ml", "ltl_reglist(ls, ml)",
      cases_on("ml", "List[Mreg]", "list"), @tactics.all_tac, ""),
    ("_args", "∀ tyl : List[Typ], ∀ ll : List[Rpair[Loc]], ", "tyl, ll", locs,
      args, cases_on("a0", "Rpair[Loc]", "rpair"), "val_has_type_list(\{regs}, tyl) → "),
  ] {
    let name = "allocation_add_equations" + suffix
    let ctx = states + "∀ rl : List[Positive], " + params + eqs + "\{name}(rl, \{actual}, e) == SOME(e') → "
    let less = "val_lessdef_list(\{regs}, \{values})"
    let reduce = seq([gens, split, rw([thm(name)] + lists)])
    lemma(name + "_spec", ctx + "allocation_satisf(rs, ls, e') == (allocation_satisf(rs, ls, e) && \{less})",
      seq([
        @tactics.gen_tac, @tactics.gen_tac,
        @tactics.thenl(@lists.list_induct_tac, @list.List([
          seq([reduce, @tactics.disch_then(eq => rw([eq]))]),
          seq([reduce, head, rw(lists), step]),
        ])),
      ]))
    let project = seq([
      gens, @tactics.disch_then(ok => rw([@drule.match_mp(thm(name + "_spec"))(ok)])), op_meson([]),
    ])
    let premise = ctx + "allocation_satisf(rs, ls, e') → "
    lemma(name + "_satisf", premise + "allocation_satisf(rs, ls, e)", project)
    lemma(name + "_lessdef", premise + typed + less, project)
  }
  lemma("allocation_add_equation_ros_satisf", states +
    "∀ ros : Sum[Positive, Positive], ∀ mos : Sum[Mreg, Positive], " + eqs + (
      #|allocation_add_equation_ros(ros, mos, e) == SOME(e') →
      #|  allocation_satisf(rs, ls, e') → allocation_satisf(rs, ls, e)
    ), seq([
      gens, cases_on("ros", "Sum[Positive, Positive]", "sum"), cases_on("mos", "Sum[Mreg, Positive]", "sum"),
      rw([thm("allocation_add_equation_ros")]), @tactics.try_tac(@class.cond_cases_tac),
      rw(opt), @tactics.disch_tac, subst_vars(), op_meson([thm("allocation_add_equation_satisf")]),
    ]))
  let result = cases_on("p", "Rpair[Mreg]", "rpair")
  lemma("allocation_remove_equation_res_satisf", states + "∀ r : Positive, ∀ p : Rpair[Mreg], " + eqs + (
    #|allocation_remove_equations_res(r, p, e) == SOME(e') →
    #|  allocation_satisf(rs, ls, e) → allocation_satisf(rs, ls, e')
  ), seq([
    gens, result, rw([thm("allocation_remove_equations_res")]), @tactics.try_tac(@class.cond_cases_tac),
    rw(opt), @tactics.disch_tac, subst_vars(), op_meson([thm("allocation_remove_equation_satisf")]),
  ]))
  lemma("allocation_add_equations_res_lessdef", "∀ r : Positive, ∀ ty : Typ, ∀ p : Rpair[Mreg], " + eqs + states + (
    #|allocation_add_equations_res(r, ty, p, e) == SOME(e') → allocation_satisf(rs, ls, e') →
    #|  val_has_type(pmap_get(r, rs), ty) → val_lessdef(pmap_get(r, rs), locmap_getpair(map_rpair(R, p), ls))
  ), seq([
    gens, result, rw([thm("allocation_add_equations_res"), thm("locmap_getpair"), thm("map_rpair")] + opt),
    @tactics.disch_then(eq => rw([@equal.sym(eq)] + full)), op_meson([]),
  ]))
}
