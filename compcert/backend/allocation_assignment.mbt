// CompCert v3.18, backend/Allocproof.v, unconstrained writes and parallel
// assignment. See allocation.mbt for the license. First update the
// unconstrained components of both states, then restore the equations
// removed for the destination. A split result restores two constraints.

///|
fn prove_allocation_assignment() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let states = "∀ rs : \{rtlgen_rs}, ∀ ls : Ltl_locset, "
  let e = "∀ e : Allocation_eqs, "
  let sat = thm("allocation_satisf")
  let free = thm("allocation_reg_unconstrained_iff")
  let apart = thm("allocation_loc_unconstrained_iff")
  lemma("allocation_reg_unconstrained_satisf", "∀ r : Positive, " + e + states + (
    #|∀ v : Val, allocation_reg_unconstrained(r, e) → allocation_satisf(rs, ls, e) →
    #|  allocation_satisf(pmap_set(r, v, rs), ls, e)
  ), seq([rw([sat, free, thm("pmap_gsspec")]), strip, @class.cond_cases_tac, op_meson([])]))
  let keep_reg = @tactics.prove(@common.tm(states + e + (
    #|∀ r : Positive, ∀ v : Val, allocation_reg_unconstrained(r, e) && allocation_satisf(rs, ls, e) →
    #|  allocation_satisf(pmap_set(r, v, rs), ls, e)
  )), op_meson([thm("allocation_reg_unconstrained_satisf")]))
  let keep_loc = @tactics.prove(@common.tm(states + e + (
    #|∀ l : Loc, ∀ v : Val, allocation_loc_unconstrained(l, e) && allocation_satisf(rs, ls, e) →
    #|  allocation_satisf(rs, locmap_set(l, v, ls), e)
  )), seq([rw([sat, apart]), strip, op_meson([thm("locmap_gso")])]))
  let restore = @tactics.prove(@common.tm("∀ q : Allocation_equation, " + states + e + (
    #|allocation_satisf(rs, ls, allocation_remove_equation(q, e)) &&
    #|  val_lessdef(allocation_sel_val(allocation_ekind(q), pmap_get(allocation_ereg(q), rs)), ls(allocation_eloc(q))) →
    #|allocation_satisf(rs, ls, e)
  )), seq([
    gens, rw([sat, thm("allocation_remove_iff")]),
    @tactics.disch_then(h => {
      let (other, same) = @bool.conj_pair(h)
      seq([
        @tactics.x_gen_tac(@common.tm("(x : Allocation_equation)")), @tactics.disch_tac,
        @tactics.thenl(@class.asm_cases_tac(@common.tm("(x : Allocation_equation) == (q : Allocation_equation)")),
          @list.List([
            @simp.asm_rewrite_tac(@list.List([same])),
            seq([@tactics.match_mp_tac(other), @simp.asm_rewrite_tac(@list.List([]))]),
          ])),
      ])
    }),
  ]))
  let keep = seq([
    @tactics.repeat_tac(@tactics.first(@list.List([
      @tactics.match_mp_tac(keep_loc), @tactics.match_mp_tac(keep_reg), @tactics.conj_tac,
    ]))),
    @simp.asm_rewrite_tac(@list.List([])),
  ])
  let result = @simp.asm_simp_tac(@list.List([
    thm("allocation_ekind"), thm("allocation_ereg"), thm("allocation_eloc"), thm("allocation_sel_val"),
    thm("pmap_gss"), thm("locmap_gss_reg"), thm("locmap_gso"), thm("loc_diff"),
    thm("loword_lessdef"), thm("hiword_lessdef"),
  ]))
  let put = (q : String, rest : @tactics.Tactic) => seq([
    @tactics.match_mp_tac(@bool.spec(@common.tm(q), restore)),
    @tactics.thenl(@tactics.conj_tac, @list.List([rest, result])),
  ])
  let dest = "∀ k : Allocation_equation_kind, ∀ r : Positive, ∀ mr : Mreg, "
  let single = put("Alloc_Eq(k, r, R(mr))", keep)
  lemma("allocation_loc_unconstrained_satisf", states + dest + e + (
    #|∀ v : Val, allocation_satisf(rs, ls, allocation_remove_equation(Alloc_Eq(k, r, R(mr)), e)) →
    #|  allocation_loc_unconstrained(R(mr), allocation_remove_equation(Alloc_Eq(k, r, R(mr)), e)) →
    #|  val_lessdef(allocation_sel_val(k, pmap_get(r, rs)), v) →
    #|  allocation_satisf(rs, locmap_set(R(mr), v, ls), e)
  ), seq([strip, single]))
  lemma("allocation_parallel_assignment_satisf", dest + e + states + (
    #|∀ v : Val, ∀ v' : Val, val_lessdef(allocation_sel_val(k, v), v') →
    #|  allocation_reg_loc_unconstrained(r, R(mr), allocation_remove_equation(Alloc_Eq(k, r, R(mr)), e)) →
    #|  allocation_satisf(rs, ls, allocation_remove_equation(Alloc_Eq(k, r, R(mr)), e)) →
    #|  allocation_satisf(pmap_set(r, v, rs), locmap_set(R(mr), v', ls), e)
  ), seq([rw([thm("allocation_reg_loc_unconstrained")]), strip, single]))
  let one = put("Alloc_Eq(Alloc_Full, r, R(a))", keep)
  let two = put("Alloc_Eq(Alloc_High, r, R(a0))", put("Alloc_Eq(Alloc_Low, r, R(a1))", keep))
  let setup = seq([
    rw([thm("allocation_remove_equations_res"), thm("regs_of_rpair"), @lists.thm("MAP"),
      @lists.thm("ALL"), thm("locmap_setpair")]),
    @tactics.try_tac(@class.cond_cases_tac),
    rw([@ind_types.injectivity("option"), @ind_types.distinctness("option")]),
    @tactics.disch_tac, subst_vars(), strip,
  ])
  lemma("allocation_parallel_assignment_satisf_2", states + (
    #|∀ r : Positive, ∀ p : Rpair[Mreg], ∀ e : Allocation_eqs, ∀ e' : Allocation_eqs, ∀ v : Val, ∀ v' : Val,
    #|allocation_remove_equations_res(r, p, e) == SOME(e') →
    #|  allocation_satisf(rs, ls, e') → allocation_reg_unconstrained(r, e') →
    #|  ALL((l : Loc) => allocation_loc_unconstrained(l, e'), MAP(R, regs_of_rpair(p))) →
    #|  val_lessdef(v, v') → allocation_satisf(pmap_set(r, v, rs), locmap_setpair(p, v', ls), e)
  ), seq([
    gens, @tactics.thenl(cases_on("p", "Rpair[Mreg]", "rpair"), @list.List([
      seq([setup, one]), seq([setup, two]),
    ])),
  ]))
}
