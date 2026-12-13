// CompCert v3.18, backend/Allocation.v and backend/Allocproof.v.
// See allocation.mbt for the license. can_undef and can_undef_except
// use ALL over the destroyed registers. The latter permits one write
// destination to be clobbered before the final move stores its value.

///|
fn define_allocation_undef() -> Unit raise {
  def("allocation_can_undef", (
    #|∀ ml : List[Mreg], ∀ e : Allocation_eqs, allocation_can_undef(ml, e) ==
    #|  ALL((m : Mreg) => allocation_loc_unconstrained(R(m), e), ml)
  ))
  def("allocation_can_undef_except", (
    #|∀ l : Loc, ∀ ml : List[Mreg], ∀ e : Allocation_eqs, allocation_can_undef_except(l, ml, e) ==
    #|  ALL((m : Mreg) => l == R(m) || allocation_loc_unconstrained(R(m), e), ml)
  ))
  def("allocation_transfer_use_def", (
    #|∀ args : List[Positive], ∀ res : Positive, ∀ args' : List[Mreg], ∀ res' : Mreg,
    #|∀ und : List[Mreg], ∀ e : Allocation_eqs,
    #|allocation_transfer_use_def(args, res, args', res', und, e) ==
    #|  ((e1 : Allocation_eqs) =>
    #|    if allocation_reg_loc_unconstrained(res, R(res'), e1) && allocation_can_undef(und, e1) {
    #|      allocation_add_equations(args, args', e1)
    #|    } else { NONE })(allocation_remove_equation(Alloc_Eq(Alloc_Full, res, R(res')), e))
  ))
}

///|
fn prove_allocation_undef() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let ctx = "∀ e : Allocation_eqs, ∀ ml : List[Mreg], ∀ q : Allocation_equation, "
  let states = "∀ rs : \{rtlgen_rs}, ∀ ls : Ltl_locset, "
  let disjoint = "loc_notin(allocation_eloc(q), MAP(R, ml))"
  let sym = thm("loc_diff_sym")
  let rules = [@equal.gsym(@lists.thm("ALL_MEM")), thm("loc_notin_iff"),
    @lists.thm("MEM_MAP"), thm("allocation_loc_unconstrained_iff")]
  lemma("allocation_can_undef_sound", ctx + "allocation_can_undef(ml, e) → MEM(q, e) → \{disjoint}",
    seq([rw([thm("allocation_can_undef")] + rules), strip, subst_vars(), op_meson([sym])]))
  lemma("allocation_undef_regs_outside", (
    #|∀ ml : List[Mreg], ∀ ls : Ltl_locset, ∀ l : Loc,
    #|loc_notin(l, MAP(R, ml)) → ltl_undef_regs(ml, ls, l) == ls(l)
  ), seq([
    @lists.list_induct_tac, rw([thm("ltl_undef_regs"), @lists.thm("MAP"), thm("loc_notin")]),
    strip, op_meson([thm("locmap_gso"), sym]),
  ]))
  let outside = thm("allocation_undef_regs_outside")
  let sat = thm("allocation_satisf")
  lemma("allocation_can_undef_satisf", "∀ ml : List[Mreg], ∀ e : Allocation_eqs, " + states + (
    #|allocation_can_undef(ml, e) → allocation_satisf(rs, ls, e) →
    #|  allocation_satisf(rs, ltl_undef_regs(ml, ls), e)
  ), seq([rw([sat]), strip, op_meson([outside, thm("allocation_can_undef_sound")])]))
  lemma("allocation_can_undef_except_sound", "∀ lx : Loc, " + ctx +
    "allocation_can_undef_except(lx, ml, e) → MEM(q, e) → loc_diff(allocation_eloc(q), lx) → \{disjoint}",
    seq([rw([thm("allocation_can_undef_except")] + rules), strip, subst_vars(), op_meson([sym])]))
  let parallel = @simp.rewrite_rule(@list.List([thm("allocation_sel_val")]))(
    @bool.spec(@common.tm("Alloc_Full"), thm("allocation_parallel_assignment_satisf")))
  lemma("allocation_transfer_use_def_satisf", (
    #|∀ args : List[Positive], ∀ res : Positive, ∀ args' : List[Mreg], ∀ res' : Mreg,
    $|∀ und : List[Mreg], ∀ e : Allocation_eqs, ∀ e' : Allocation_eqs, \{states}
    #|allocation_transfer_use_def(args, res, args', res', und, e) == SOME(e') →
    #|  allocation_satisf(rs, ls, e') →
    #|  val_lessdef_list(MAP((r : Positive) => pmap_get(r, rs), args), ltl_reglist(ls, args')) &&
    #|    (∀ v : Val, ∀ v' : Val, val_lessdef(v, v') →
    #|      allocation_satisf(pmap_set(res, v, rs), locmap_set(R(res'), v', ltl_undef_regs(und, ls)), e))
  ), seq([
    gens, rw([thm("allocation_transfer_use_def")]), @class.cond_cases_tac, rw([@ind_types.distinctness("option")]),
    @tactics.disch_then(ok => rw([@drule.match_mp(thm("allocation_add_equations_spec"))(ok)])),
    strip, op_meson([parallel, thm("allocation_can_undef_satisf")]),
  ]))
}

///|
// Undefining temporary registers immediately before a move has no
// effect on the destination. For every disjoint location mentioned by
// an equation, can_undef_except rules out the temporary registers.
fn prove_allocation_subst_undef() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let same = @tactics.prove(@common.tm((
    #|∀ ml : List[Mreg], ∀ ls : Ltl_locset, ∀ dst : Loc, ∀ v : Val, ∀ l : Loc,
    #|(loc_diff(l, dst) → loc_notin(l, MAP(R, ml))) →
    #|  locmap_set(dst, v, ltl_undef_regs(ml, ls), l) == locmap_set(dst, v, ls, l)
  )), seq([
    gens, @tactics.disch_tac, rw([thm("locmap_set")]), @tactics.repeat_tac(@class.cond_cases_tac),
    op_meson([thm("loc_diff_sym"), thm("allocation_undef_regs_outside")]),
  ]))
  lemma("allocation_subst_loc_undef_satisf", (
    $|∀ env : \{cmty_te}, ∀ src : Loc, ∀ dst : Loc, ∀ rs : \{rtlgen_rs}, ∀ ls : Ltl_locset,
    #|∀ ml : List[Mreg], ∀ e : Allocation_eqs, ∀ e' : Allocation_eqs,
    #|allocation_subst_loc(dst, src, e) == SOME(e') → allocation_well_typed_move(env, dst, e) →
    #|  allocation_can_undef_except(dst, ml, e) → rtltyping_wt_regset(env, rs) → allocation_satisf(rs, ls, e') →
    #|  allocation_satisf(rs, locmap_set(dst, ls(src), ltl_undef_regs(ml, ls)), e)
  ), seq([
    gens, @tactics.disch_then(run => @tactics.disch_then(typed => @tactics.disch_then(ok =>
      @tactics.disch_then(wt => @tactics.disch_then(sat => {
        let simple = cminorgen_apply("allocation_subst_loc_satisf", [run, typed, wt, sat])
        let defn = @list.List([thm("allocation_satisf")])
        let holds = @simp.rewrite_rule(defn)(simple)
        seq([
          @simp.rewrite_tac(defn), @tactics.gen_tac, @tactics.disch_then(mem => {
            let outside = cminorgen_apply("allocation_can_undef_except_sound", [ok, mem])
            rw([@drule.match_mp(same)(outside), @drule.match_mp(holds)(mem)])
          }),
        ])
      }))))),
  ]))
}
