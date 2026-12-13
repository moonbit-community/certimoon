// CompCert v3.18, backend/Allocation.v, compat_left, compat_left2 and
// compat_entry, and backend/Allocproof.v. See allocation.mbt for the
// license. compat_param handles one element of the parameter lists.
// Its alternatives use the same register range as reg_unconstrained.

///|
fn define_allocation_entry() -> Unit raise {
  def("allocation_compat_left", (
    #|∀ r : Positive, ∀ l : Loc, ∀ e : Allocation_eqs, allocation_compat_left(r, l, e) ==
    #|  ALL((q : Allocation_equation) => allocation_ekind(q) == Alloc_Full && allocation_eloc(q) == l,
    #|    allocation_equations_reg(r, e))
  ))
  def("allocation_compat_left2", (
    #|∀ r : Positive, ∀ hi : Loc, ∀ lo : Loc, ∀ e : Allocation_eqs, allocation_compat_left2(r, hi, lo, e) ==
    #|  ALL((q : Allocation_equation) =>
    #|      (allocation_ekind(q) == Alloc_High && allocation_eloc(q) == hi) ||
    #|      (allocation_ekind(q) == Alloc_Low && allocation_eloc(q) == lo),
    #|    allocation_equations_reg(r, e))
  ))
  def("allocation_compat_param", (
    #|∀ r : Positive, ∀ p : Rpair[Loc], ∀ e : Allocation_eqs, allocation_compat_param(r, p, e) ==
    #|  (match p { One(l) => allocation_compat_left(r, l, e);
    #|             Twolong(hi, lo) => allocation_compat_left2(r, hi, lo, e) })
  ))
  rec_def("allocation_compat_entry", @ind_types.thm("list_RECURSION"), (
    #|(allocation_compat_entry : (List[Positive], List[Rpair[Loc]], Allocation_eqs) -> Bool)(NIL, ll, e) == (ll == NIL) &&
    #|allocation_compat_entry(CONS(r, rl), ll, e) ==
    #|  (match ll { NIL => F;
    #|    CONS(p, ps) => allocation_compat_param(r, p, e) && allocation_compat_entry(rl, ps, e) })
  ))
}

///|
fn prove_allocation_entry() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let rules = [@equal.gsym(@lists.thm("ALL_MEM")), thm("allocation_equations_reg_iff")]
  lemma("allocation_compat_left_sound", (
    #|∀ r : Positive, ∀ l : Loc, ∀ e : Allocation_eqs, ∀ q : Allocation_equation,
    #|allocation_compat_left(r, l, e) → MEM(q, e) → allocation_ereg(q) == r →
    #|  allocation_ekind(q) == Alloc_Full && allocation_eloc(q) == l
  ), seq([rw([thm("allocation_compat_left")] + rules), op_meson([])]))
  lemma("allocation_compat_left2_sound", (
    #|∀ r : Positive, ∀ hi : Loc, ∀ lo : Loc, ∀ e : Allocation_eqs, ∀ q : Allocation_equation,
    #|allocation_compat_left2(r, hi, lo, e) → MEM(q, e) → allocation_ereg(q) == r →
    #|  (allocation_ekind(q) == Alloc_High && allocation_eloc(q) == hi) ||
    #|  (allocation_ekind(q) == Alloc_Low && allocation_eloc(q) == lo)
  ), seq([rw([thm("allocation_compat_left2")] + rules), op_meson([])]))
  let sel = thm("allocation_sel_val")
  let parts : Array[@kernel.Thm] = []
  for (word, part) in [("hiword", "hi"), ("loword", "lo")] {
    parts.push(@tactics.prove(@common.tm((
      #|∀ v : Val, ∀ hi : Val, ∀ lo : Val, val_lessdef(v, val_longofwords(hi, lo)) →
      $|  val_lessdef(val_\{word}(v), \{part})
    )), op_meson([thm(word + "_lessdef"), thm("allocation_val_" + word + "_longofwords"), thm("lessdef_trans")])))
  }
  let sat = thm("allocation_satisf")
  let assign = @tactics.prove(@common.tm((
    #|∀ r : Positive, ∀ p : Rpair[Loc], ∀ e : Allocation_eqs,
    $|∀ v : Val, ∀ rs : \{rtlgen_rs}, ∀ ls : Ltl_locset,
    #|allocation_compat_param(r, p, e) → val_lessdef(v, locmap_getpair(p, ls)) →
    #|  allocation_satisf(rs, ls, e) → allocation_satisf(pmap_set(r, v, rs), ls, e)
  )), seq([
    gens, cases_on("p", "Rpair[Loc]", "rpair"),
    rw([sat, thm("pmap_gsspec"), thm("allocation_compat_param"), thm("locmap_getpair")]),
    @tactics.disch_then(compat => @tactics.disch_then(less => seq([
      @tactics.disch_tac, @tactics.x_gen_tac(@common.tm("(q : Allocation_equation)")),
      @tactics.disch_then(mem => @tactics.thenl(@class.cond_cases_tac, @list.List([
        @tactics.pop_assum(eq => {
          let rule = @drule.match_mp(thm("allocation_compat_left_sound"))(compat) catch {
            _ => @drule.match_mp(thm("allocation_compat_left2_sound"))(compat)
          }
          seq([@tactics.strip_assume_tac(@bool.mp(@drule.match_mp(rule)(mem), eq)),
            @simp.asm_rewrite_tac(@list.List([sel, less])), op_meson(parts + [less])])
        }),
        op_meson([mem]),
      ]))),
    ]))),
  ]))
  let undef = @tactics.prove(@common.tm("∀ k : Allocation_equation_kind, allocation_sel_val(k, Vundef) == Vundef"),
    seq([gens, cases_on("k", "Allocation_equation_kind", "allocation_equation_kind"),
      rw([sel, thm("val_hiword"), thm("val_loword")])]))
  let entry = thm("allocation_compat_entry")
  let init = thm("rtl_init_regs")
  lemma("allocation_compat_entry_satisf", (
    #|∀ rl : List[Positive], ∀ ll : List[Rpair[Loc]], ∀ e : Allocation_eqs, allocation_compat_entry(rl, ll, e) →
    #|  (∀ vl : List[Val], ∀ ls : Ltl_locset,
    #|    val_lessdef_list(vl, MAP((p : Rpair[Loc]) => locmap_getpair(p, ls), ll)) →
    #|    allocation_satisf(rtl_init_regs(vl, rl), ls, e))
  ), @tactics.thenl(@lists.list_induct_tac, @list.List([
    rw([init, sat, thm("pmap_gi"), undef, thm("val_lessdef_rules")]),
    seq([
      gens, cases_on("ll", "List[Rpair[Loc]]", "list"), rw([entry, @lists.thm("MAP")]),
      @tactics.strip_tac, gens, cases_on("vl", "List[Val]", "list"),
      rw([thm("val_lessdef_list_nil"), thm("val_lessdef_list_cons"), @lists.thm("NOT_CONS_NIL"), init]),
      strip, op_meson([assign]),
    ]),
  ])))
}
