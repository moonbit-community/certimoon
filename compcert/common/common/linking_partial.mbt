// CompCert's common/Linking.v (v3.18), lines 491–530 and 548–559.
// match_transf_globvar and match_transf_globdefs name the record and list
// inversions inside match_transform_partial_program2. Its context-order
// argument needs only reflexivity at the supplied compilation unit.

///|
fn prove_linking_partial() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let bind_ok = thm("bind_inversion")
  let rinj = @ind_types.injectivity("res")
  let rdist = @ind_types.distinctness("res")
  let invert_bind = @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(bind_ok)(h)))
  let vars = "∀ rv : (V, W) -> Bool, ∀ tv : (Positive, V) -> Res[W], "
  let var_ok = "(∀ i : Positive, ∀ v : V, ∀ w : W, tv(i, v) == OK(w) → rv(v, w))"
  let globvar = lemma(
    "match_transf_globvar",
    vars + "∀ id : Positive, ∀ g : Globvar[V], ∀ tg : Globvar[W], transf_globvar(tv, id, g) == OK(tg) → \{var_ok} → match_globvar(rv, g, tg)",
    seq([
      gens, @tactics.struct_cases_tac(@bool.ispec(tm("(g : Globvar[V])"), @ind_types.cases("globvar"))),
      rw([thm("transf_globvar"), thm("gvar_info"), thm("gvar_init"), thm("gvar_readonly"), thm("gvar_volatile")]),
      invert_bind, rw([rinj]), strip(), subst_vars(), @tactics.match_mp_tac(thm("match_globvar_rules")), meson([]),
    ]),
  )
  let args = "∀ le : (C, C) -> Bool, ∀ rf : (C, A, B) -> Bool, ∀ rv : (V, W) -> Bool, ∀ tf : (Positive, A) -> Res[B], ∀ tv : (Positive, V) -> Res[W], ∀ ctx : C, "
  let fun_ok = "(∀ i : Positive, ∀ f : A, ∀ g : B, tf(i, f) == OK(g) → rf(ctx, f, g))"
  let all_defs = "∀ l : List[(Positive, Globdef[A, V])], ∀ tl : List[(Positive, Globdef[B, W])], "
  let matching = "((ig1 : (Positive, Globdef[A, V])) => (ig2 : (Positive, Globdef[B, W])) => match_ident_globdef(le, rf, rv, ctx, ig1, ig2))"
  let glob_rule = thm("match_globdef_rules")
  let result_cases = (s : String) =>
    @tactics.strip_assume_tac(@bool.ispec(tm(s), @ind_types.cases("res")))
  let cons = (get_result : String, head : @tactics.Tactic) => seq([
    rw([thm("transf_globdefs")]), result_cases(get_result), asm_rw([rdist]),
    invert_bind, rw([rinj]), strip(), subst_vars(), @tactics.match_mp_tac(@bool.conjunct2(thm("list_forall2_rules"))),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([rw([thm("match_ident_globdef"), @pair.thm("FST"), @pair.thm("SND")]), head]),
      seq([@tactics.first_assum(@tactics.match_mp_tac), asm_rw([])]),
    ])),
  ])
  let transformed = lemma(
    "match_transf_globdefs",
    args + "le(ctx, ctx) → \{fun_ok} → \{var_ok} → (\{all_defs}transf_globdefs(tf, tv, l) == OK(tl) → list_forall2(\{matching}, l, tl))",
    seq([
      gens, @tactics.disch_tac, @tactics.disch_tac, @tactics.disch_tac,
      @tactics.thenl(@lists.list_induct_tac, @list.List([
        seq([rw([thm("transf_globdefs"), rinj, thm("list_forall2_nil_l")]), meson([])]),
        seq([
          @tactics.gen_tac,
          @tactics.struct_cases_tac(@bool.ispec(tm("(h : (Positive, Globdef[A, V]))"), @pair.thm("PAIR_SURJECTIVE"))),
          @tactics.thenl(
            @tactics.struct_cases_tac(@bool.ispec(tm("(y : Globdef[A, V])"), @ind_types.cases("globdef"))),
            @list.List([
              cons("(tf((x : Positive), (a : A)) : Res[B])", seq([
                @tactics.match_mp_tac(@bool.conjunct1(glob_rule)), @tactics.exists_tac(tm("(ctx : C)")), asm_rw([]), meson([]),
              ])),
              cons("transf_globvar((tv : (Positive, V) -> Res[W]), x, (a : Globvar[V]))", seq([
                @tactics.match_mp_tac(@bool.conjunct2(glob_rule)),
                @tactics.first_assum(h => @tactics.match_mp_tac(@drule.match_mp(globvar)(h))), asm_rw([]),
              ])),
            ]),
          ),
        ]),
      ])),
    ]),
  )
  let pg = "∀ p : Program[A, V], ∀ tp : Program[B, W], "
  let partial = lemma(
    "match_transform_partial_program2",
    args + pg + "le(ctx, ctx) → transform_partial_program2(tf, tv, p) == OK(tp) → \{fun_ok} → \{var_ok} → match_program_gen(le, rf, rv, ctx, p, tp)",
    seq([
      gens, @tactics.disch_tac, rw([thm("transform_partial_program2")]), invert_bind,
      rw([rinj]), strip(), subst_vars(),
      rw([thm("match_program_gen"), thm("prog_defs"), thm("prog_main"), thm("prog_public")]),
      @tactics.first_assum(h1 => @tactics.first_assum(h2 => @tactics.first_assum(h3 =>
        @tactics.match_mp_tac(@drule.match_mp(@drule.match_mp(@drule.match_mp(transformed)(h1))(h2))(h3)),
      ))), asm_rw([]),
    ]),
  )
  let linkers = "∀ lf : Linker[A], ∀ lv : Linker[V], "
  let eqv = "((x : V) => (y : V) => x == y)"
  let pgv = "∀ p : Program[A, V], ∀ tp : Program[B, V], "
  let apply_partial = @tactics.match_mp_tac(@simp.rewrite_rule(ths([@theorems.thm("IMP_IMP")]))(partial))
  let contextual = lemma(
    "match_transform_partial_program_contextual",
    linkers + "∀ rf : (Program[A, V], A, B) -> Bool, ∀ tr : (A) -> Res[B], " + pgv + "transform_partial_program(tr, p) == OK(tp) → (∀ f : A, ∀ g : B, tr(f) == OK(g) → rf(p, f, g)) → match_program(lf, lv, rf, \{eqv}, p, tp)",
    seq([
      gens, rw([thm("transform_partial_program"), thm("match_program")]), @tactics.disch_tac, @tactics.disch_tac,
      apply_partial,
      @tactics.exists_tac(tm("(id : Positive) => (f : A) => (tr(f) : Res[B])")),
      @tactics.exists_tac(tm("(id : Positive) => (v : V) => OK(v)")),
      asm_rw([thm("linkorder_program_refl"), rinj]),
    ]),
  )
  let _ = lemma(
    "match_transform_partial_program",
    linkers + "∀ tr : (A) -> Res[B], " + pgv + "transform_partial_program(tr, p) == OK(tp) → match_program(lf, lv, (cu : Program[A, V]) => (f : A) => (g : B) => tr(f) == OK(g), \{eqv}, p, tp)",
    seq([
      gens, @tactics.disch_tac, @tactics.match_mp_tac(@simp.rewrite_rule(ths([@theorems.thm("IMP_IMP")]))(contextual)),
      @tactics.exists_tac(tm("(tr : (A) -> Res[B])")), asm_rw([]),
    ]),
  )
}
