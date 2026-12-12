// CompCert's common/Events.v (v3.18), event observations under a
// memory injection and the specialization to one global environment.

///|
fn prove_event_symbol_injections() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let mi = "(Positive) -> Option[(Positive, Int)]"
  let f = "∀ f : \{mi}, "
  let ge = "∀ ge1 : Senv, ∀ ge2 : Senv, "
  let sy = "symbols_inject(f, ge1, ge2)"
  let ss = thm("symbols_inject")
  let pair = @pair.thm("PAIR_EQ")
  let inj = @ind_types.injectivity("option")
  let opt = @ind_types.cases("option")
  let _ = lemma(
    "meminj_preserves_globals_symbols",
    "∀ ge : Genv[F, V], " + f + "meminj_preserves_globals(ge, f) → symbols_inject(f, genv_to_senv(ge), genv_to_senv(ge))",
    seq([
      rw([thm("meminj_preserves_globals"), ss, thm("genv_to_senv_fields")]), gens, @tactics.disch_then(h => {
        let fields = @bool.conjuncts_rule(h).to_array()
        @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
          seq([strip(), event_forward(fields[0], 1), event_result_equalities([inj, pair]), asm_rw([])]),
          meson([fields[0]]),
          seq([gens, @tactics.disch_tac, rw([thm("genv_block_is_volatile")]),
            @tactics.strip_assume_tac(@bool.ispec(tm("genv_find_var_info((ge : Genv[F, V]), (b1 : Positive))"), opt)),
            @tactics.strip_assume_tac(@bool.ispec(tm("genv_find_var_info((ge : Genv[F, V]), (b2 : Positive))"), opt)),
            asm_rw([]), meson([fields[1], fields[2], pair, inj, @ind_types.distinctness("option")])]),
        ]))
      }),
    ]),
  )
  let inv = ["int", "long", "float", "single", "ptr"].map(s => thm("val_inject_" + s + "_l"))
  let valr = thm("val_inject_rules")
  let evr = thm("eventval_match_rules")
  let cs = thm("eventval_match_cases")
  let zero = thm("val_integers_add_repr_zero")
  let lhs = "(f, ge1, ge2)"
  let one = lemma(
    "eventval_match_inject",
    f + ge + "\{sy} → (∀ ev : Eventval, ∀ ty : Typ, ∀ v1 : Val, ∀ v2 : Val, eventval_match(ge1, ev, ty, v1) → val_inject(f, v1, v2) → eventval_match(ge2, ev, ty, v2))",
    seq([gens, @tactics.disch_then(h => {
      let fields = @bool.conjuncts_rule(@simp.rewrite_rule(ths([ss]))(h)).to_array()
      seq([gens, @tactics.disch_then(he => @tactics.strip_assume_tac(@simp.rewrite_rule(ths([cs]))(he))),
        subst_vars(), rw(inv), strip(), subst_vars(), @tactics.try_tac(event_forward(fields[1], 2)),
        subst_vars(), rw([zero]), meson([evr, fields[0]])])
    })]),
  )
  let _ = lemma(
    "eventval_match_inject_2",
    f + ge + "\{sy} → (∀ ev : Eventval, ∀ ty : Typ, ∀ v1 : Val, eventval_match(ge1, ev, ty, v1) → (∃ v2 : Val, eventval_match(ge2, ev, ty, v2) && val_inject(f, v1, v2)))",
    seq([gens, @tactics.disch_then(h => {
      let fields = @bool.conjuncts_rule(@simp.rewrite_rule(ths([ss]))(h)).to_array()
      seq([gens, @tactics.disch_then(he => @tactics.strip_assume_tac(@simp.rewrite_rule(ths([cs]))(he))),
        subst_vars(), @tactics.try_tac(event_forward(fields[2], 2)), meson([evr, valr, zero, fields[0]])])
    })]),
  )
  let list = lemma(
    "val_inject_list_cons_l",
    f + "∀ h : Val, ∀ t : List[Val], ∀ ys : List[Val], val_inject_list(f, CONS(h, t), ys) == (∃ h' : Val, ∃ t' : List[Val], ys == CONS(h', t') && val_inject(f, h, h') && val_inject_list(f, t, t'))",
    seq([gens, @tactics.struct_cases_tac(@bool.ispec(tm("(ys : List[Val])"), @ind_types.cases("list"))),
      rw([thm("val_inject_list_nil"), thm("val_inject_list_cons"), @ind_types.injectivity("list"), @ind_types.distinctness("list"), @equal.gsym(@ind_types.distinctness("list"))]), meson([])]),
  )
  let lists = thm("eventval_list_match_rules")
  let general = lemma(
    "eventval_list_match_inject_induct",
    "∀ ge1 : Senv, ∀ evl : List[Eventval], ∀ tyl : List[Typ], ∀ vl1 : List[Val], eventval_list_match(ge1, evl, tyl, vl1) → (\{f}∀ ge2 : Senv, ∀ vl2 : List[Val], symbols_inject\{lhs} → val_inject_list(f, vl1, vl2) → eventval_list_match(ge2, evl, tyl, vl2))",
    seq([@tactics.match_mp_tac(thm("eventval_list_match_induct")), rw([list, thm("val_inject_list_nil")]),
      strip(), subst_vars(), meson([lists, one])]),
  )
  let _ = lemma(
    "eventval_list_match_inject",
    f + ge + "\{sy} → (∀ evl : List[Eventval], ∀ tyl : List[Typ], ∀ vl1 : List[Val], eventval_list_match(ge1, evl, tyl, vl1) → (∀ vl2 : List[Val], val_inject_list(f, vl1, vl2) → eventval_list_match(ge2, evl, tyl, vl2)))",
    meson([general]),
  )
  let _ = lemma("inject_separated_refl", f + "∀ m1 : Mem, ∀ m2 : Mem, inject_separated(f, f, m1, m2)", seq([rw([thm("inject_separated")]), meson([@ind_types.distinctness("option")])]))
}
