// CompCert v3.18, backend/Allocation.v and backend/Allocproof.v.
// See allocation.mbt for the license.
//
// The register-range fold takes the image of the original equations.
// Each matching equation keeps its location and receives a new register,
// optionally also a new kind. A second match can only be an identity
// substitution. eqs1 coalesces equal images, including collisions with
// unchanged equations.

///|
fn define_allocation_subst_reg() -> Unit raise {
  def("allocation_subst_reg", (
    #|∀ r1 : Positive, ∀ r2 : Positive, ∀ e : Allocation_eqs,
    #|allocation_subst_reg(r1, r2, e) == allocation_eqs1(MAP((q : Allocation_equation) =>
    #|  if allocation_ereg(q) == r1 { Alloc_Eq(allocation_ekind(q), r2, allocation_eloc(q)) }
    #|  else { q }, e))
  ))
  def("allocation_subst_reg_kind", (
    #|∀ r1 : Positive, ∀ k1 : Allocation_equation_kind, ∀ r2 : Positive, ∀ k2 : Allocation_equation_kind,
    #|∀ e : Allocation_eqs, allocation_subst_reg_kind(r1, k1, r2, k2, e) ==
    #|  allocation_eqs1(MAP((q : Allocation_equation) =>
    #|    if allocation_ereg(q) == r1 && allocation_ekind(q) == k1 { Alloc_Eq(k2, r2, allocation_eloc(q)) }
    #|    else { q }, e))
  ))
}

///|
fn prove_allocation_subst_reg() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let query = "∀ q : Allocation_equation, ∀ e : Allocation_eqs, "
  let reg = "∀ r1 : Positive, ∀ r2 : Positive, "
  let kind = (
    #|∀ r1 : Positive, ∀ k1 : Allocation_equation_kind, ∀ r2 : Positive, ∀ k2 : Allocation_equation_kind,
  )
  let whole = "allocation_subst_reg(r1, r2, e)"
  let part = "allocation_subst_reg_kind(r1, k1, r2, k2, e)"
  let map = [thm("allocation_eqs1_iff"), @lists.thm("MEM_MAP")]
  lemma("allocation_subst_reg_iff", reg + query + (
    $|MEM(q, \{whole}) == (∃ p : Allocation_equation, MEM(p, e) &&
    #|  q == (if allocation_ereg(p) == r1 { Alloc_Eq(allocation_ekind(p), r2, allocation_eloc(p)) }
    #|        else { p }))
  ), rw([thm("allocation_subst_reg")] + map))
  lemma("allocation_subst_reg_kind_iff", kind + query + (
    $|MEM(q, \{part}) == (∃ p : Allocation_equation, MEM(p, e) &&
    #|  q == (if allocation_ereg(p) == r1 && allocation_ekind(p) == k1 { Alloc_Eq(k2, r2, allocation_eloc(p)) }
    #|        else { p }))
  ), rw([thm("allocation_subst_reg_kind")] + map))
  let tm = @common.tm
  let q = tm("(q : Allocation_equation)")
  let witness = (name : String) => seq([
    rw([thm(name + "_iff")]), @tactics.exists_tac(q), @simp.asm_rewrite_tac(@list.List([])),
  ])
  lemma("allocation_in_subst_reg", reg + query + (
    #|MEM(q, e) →
    $|  (allocation_ereg(q) == r1 && MEM(Alloc_Eq(allocation_ekind(q), r2, allocation_eloc(q)), \{whole}) ||
    $|   !(allocation_ereg(q) == r1) && MEM(q, \{whole}))
  ), seq([
    gens, @tactics.disch_tac, @class.asm_cases_tac(tm("allocation_ereg((q : Allocation_equation)) == (r1 : Positive)")),
    @simp.asm_rewrite_tac(@list.List([])), witness("allocation_subst_reg"),
  ]))
  let matches = tm((
    #|allocation_ereg((q : Allocation_equation)) == (r1 : Positive) &&
    #|allocation_ekind(q) == (k1 : Allocation_equation_kind)
  ))
  lemma("allocation_in_subst_reg_kind", kind + query + (
    #|MEM(q, e) →
    #|  ((allocation_ereg(q), allocation_ekind(q)) == (r1, k1) &&
    $|    MEM(Alloc_Eq(k2, r2, allocation_eloc(q)), \{part}) || MEM(q, \{part}))
  ), seq([
    gens, @tactics.disch_tac, @tactics.thenl(@class.asm_cases_tac(matches), @list.List([
      seq([@tactics.disj1_tac, rw([@pair.thm("PAIR_EQ")]), @simp.asm_rewrite_tac(@list.List([]))]),
      @tactics.disj2_tac,
    ])), witness("allocation_subst_reg_kind"),
  ]))

  let sat = thm("allocation_satisf")
  let check = @simp.rewrite_rule(@list.List([sat]))
  let update = [sat, thm("pmap_gsspec")]
  let project = [thm("allocation_ereg"), thm("allocation_ekind"), thm("allocation_eloc"), thm("allocation_sel_val")]
  let args = "∀ dst : Positive, ∀ rs : \{rtlgen_rs}, ∀ ls : Ltl_locset, ∀ e : Allocation_eqs, "
  let result = (v : String) => "allocation_satisf(pmap_set(dst, \{v}, rs), ls, e)"
  let dst = tm("(dst : Positive)")
  let src = tm("(src : Positive)")
  let copy = @bool.specl(@list.List([dst, src]), thm("allocation_in_subst_reg"))
  lemma("allocation_subst_reg_satisf", "∀ src : Positive, " + args +
    "allocation_satisf(rs, ls, allocation_subst_reg(dst, src, e)) → " + result("pmap_get(src, rs)"),
    seq([
      gens, @tactics.disch_then(valid => seq([
        rw(update), @tactics.gen_tac,
        @tactics.disch_then(mem => @tactics.disj_cases_then(branch => seq([
          @tactics.mp_tac(@drule.match_mp(check(valid))(@bool.conjunct2(branch))),
          rw([@bool.conjunct1(branch)] + project),
        ]))(@drule.match_mp(copy)(mem))),
      ])),
    ]))
  let subst = (r : String, k1 : String, k2 : String) => @bool.specl(@list.List([
    dst, tm("Alloc_" + k1), tm("(\{r} : Positive)"), tm("Alloc_" + k2),
  ]), thm("allocation_in_subst_reg_kind"))
  // An equation surviving both substitutions cannot mention dst.
  // This includes a rewritten equation if src and dst are the same.
  let unchanged = (free : @kernel.Thm, valid : @kernel.Thm, mem : @kernel.Thm) => rw([
    cminorgen_apply("allocation_reg_unconstrained_sound", [free, mem]),
    @drule.match_mp(check(valid))(mem),
  ])
  let changed = (valid : @kernel.Thm, key : @kernel.Thm, mem : @kernel.Thm, laws : Array[@kernel.Thm]) => {
    let fields = @simp.rewrite_rule(@list.List([@pair.thm("PAIR_EQ")]))(key)
    seq([
      @tactics.mp_tac(@drule.match_mp(check(valid))(mem)),
      rw([@bool.conjunct1(fields), @bool.conjunct2(fields)] + project), op_meson(laws),
    ])
  }
  let pre = (e : String) => "allocation_reg_unconstrained(dst, \{e}) → allocation_satisf(rs, ls, \{e}) → "
  for (part, word, op) in [("Low", "loword", "lowlong"), ("High", "hiword", "highlong")] {
    let replace = subst("src", "Full", part)
    let e1 = "allocation_subst_reg_kind(dst, Alloc_Full, src, Alloc_\{part}, e)"
    lemma("allocation_subst_reg_kind_satisf_" + op, "∀ src : Positive, " + args + pre(e1) +
      result("val_\{word}(pmap_get(src, rs))"), seq([
        gens, @tactics.disch_then(free => @tactics.disch_then(valid => seq([
          rw(update), @tactics.gen_tac, @tactics.disch_then(mem => @tactics.disj_cases_then2(
            hit => changed(valid, @bool.conjunct1(hit), @bool.conjunct2(hit), []),
            miss => unchanged(free, valid, miss),
          )(@drule.match_mp(replace)(mem))),
        ]))),
      ]))
  }
  // longofwords returns Vundef on non-integers, so these consequences
  // also cover values without the expected integer type.
  let half = (side : String) => @tactics.prove(tm((
    #|∀ hi : Val, ∀ lo : Val, ∀ v : Val,
    $|val_lessdef(\{side}, v) → val_lessdef(val_\{side}word(val_longofwords(hi, lo)), v)
  )), seq([
    gens, cases_on("hi", "Val", "val"), cases_on("lo", "Val", "val"),
    rw([thm("val_longofwords"), thm("val_\{side}word"), thm("int64_\{side}_ofwords"), thm("val_lessdef_rules")]),
  ]))
  let hi = half("hi")
  let lo = half("lo")
  let high = subst("src1", "High", "Full")
  let low = subst("src2", "Low", "Full")
  let e1 = "allocation_subst_reg_kind(dst, Alloc_High, src1, Alloc_Full, e)"
  let e2 = "allocation_subst_reg_kind(dst, Alloc_Low, src2, Alloc_Full, \{e1})"
  let same = @simp.rewrite_rule(@list.List(project + [
    @pair.thm("PAIR_EQ"), @ind_types.distinctness("allocation_equation_kind"),
  ]))
  lemma("allocation_subst_reg_kind_satisf_makelong", "∀ src1 : Positive, ∀ src2 : Positive, " +
    args + pre(e2) + result("val_longofwords(pmap_get(src1, rs), pmap_get(src2, rs))"), seq([
      gens, @tactics.disch_then(free => @tactics.disch_then(valid => seq([
        rw(update), @tactics.gen_tac, @tactics.disch_then(mem => @tactics.disj_cases_then2(
          hit => {
            // A newly inserted Full equation survives the Low substitution.
            let kept = same(@drule.match_mp(low)(@bool.conjunct2(hit)))
            changed(valid, @bool.conjunct1(hit), kept, [hi])
          },
          other => @tactics.disj_cases_then2(
            hit => changed(valid, @bool.conjunct1(hit), @bool.conjunct2(hit), [lo]),
            miss => unchanged(free, valid, miss),
          )(@drule.match_mp(low)(other)),
        )(@drule.match_mp(high)(mem))),
      ]))),
    ]))
}
