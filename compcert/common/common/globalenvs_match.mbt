// CompCert's common/Globalenvs.v (v3.18), MATCH_GENVS, MATCH_PROGRAMS
// and TRANSFORM_TOTAL, for lookups and the symbol environment. The
// relation record match_genvs is the conjunction of its three fields.
// The inversion lemmas expose Coq's inv steps on match_globdef, and
// genv_match_volatile is the third conjunct of senv_match.

///|
fn define_genv_match() -> Unit raise {
  let _ = def(
    "genv_match_genvs",
    "∀ rel : (Globdef[A, V], Globdef[B, W]) -> Bool, ∀ ge1 : Genv[A, V], ∀ ge2 : Genv[B, W], genv_match_genvs(rel, ge1, ge2) == (genv_next(ge2) == genv_next(ge1) && (∀ id : Positive, ptree_get(id, genv_symb(ge2)) == ptree_get(id, genv_symb(ge1))) && (∀ b : Positive, option_rel(rel, ptree_get(b, genv_defs(ge1)), ptree_get(b, genv_defs(ge2)))))",
  )
}

///|
fn prove_genv_match() -> Unit raise {
  let mg = thm("genv_match_genvs")
  let add = thm("genv_add_global_fields")
  let pairs = [@pair.thm("FST"), @pair.thm("SND")]
  let rel = "∀ rel : (Globdef[A, V], Globdef[B, W]) -> Bool, "
  let ges = "∀ ge1 : Genv[A, V], ∀ ge2 : Genv[B, W], "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let opt = thm("option_rel_rules")
  let one = lemma(
    "genv_add_global_match",
    rel + ges + "∀ id : Positive, ∀ g1 : Globdef[A, V], ∀ g2 : Globdef[B, W], genv_match_genvs(rel, ge1, ge2) → rel(g1, g2) → genv_match_genvs(rel, genv_add_global(ge1, (id, g1)), genv_add_global(ge2, (id, g2)))",
    seq([rw([mg, add, thm("ptree_gsspec")] + pairs), strip(), asm_rw([]), @class.cond_cases_tac, asm_simp([opt])]),
  )
  let keyed = "((x : (Positive, Globdef[A, V])) => (y : (Positive, Globdef[B, W])) => FST(x) == FST(y) && rel(SND(x), SND(y)))"
  let many = lemma(
    "genv_add_globals_match",
    rel + "∀ gl1 : List[(Positive, Globdef[A, V])], ∀ gl2 : List[(Positive, Globdef[B, W])], list_forall2(\{keyed}, gl1, gl2) → (\{ges}genv_match_genvs(rel, ge1, ge2) → genv_match_genvs(rel, genv_add_globals(ge1, gl1), genv_add_globals(ge2, gl2)))",
    seq([
      rw([thm("genv_add_globals")]), @tactics.gen_tac, @tactics.match_mp_tac(thm("list_forall2_induct_at")),
      rw([thm("fold_left")]), gens,
      @tactics.struct_cases_tac(@bool.ispec(tm("(x : (Positive, Globdef[A, V]))"), @pair.thm("PAIR_SURJECTIVE"))),
      @tactics.struct_cases_tac(@bool.ispec(tm("(y : (Positive, Globdef[B, W]))"), @pair.thm("PAIR_SURJECTIVE"))),
      rw(pairs), strip(), subst_vars(),
      @tactics.first_assum(@tactics.match_mp_tac), meson([one]),
    ]),
  )
  let args = "∀ le : (C, C) -> Bool, ∀ rf : (C, A, B) -> Bool, ∀ rv : (V, W) -> Bool, ∀ ctx : C, "
  let pr = args + "∀ p : Program[A, V], ∀ tp : Program[B, W], match_program_gen(le, rf, rv, ctx, p, tp) → "
  let md = "((g1 : Globdef[A, V]) => (g2 : Globdef[B, W]) => match_globdef(le, rf, rv, ctx, g1, g2))"
  let envs = "genv_match_genvs(\{md}, genv_globalenv(p), genv_globalenv(tp))"
  let match_envs = lemma(
    "genv_globalenvs_match", pr + envs,
    seq([
      rw([thm("match_program_gen"), thm("match_ident_globdef"), thm("genv_globalenv")]), strip(),
      @tactics.first_assum(h => @tactics.match_mp_tac(@drule.match_mp(many)(h))),
      rw([mg, thm("genv_empty_genv_fields"), thm("ptree_gempty"), opt]),
    ]),
  )
  let field = (facts : Array[@kernel.Thm]) => seq([
    gens, @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(match_envs)(h))),
    rw([mg] + facts), meson([]),
  ])
  let def2 = lemma(
    "genv_find_def_match_2",
    pr + "(∀ b : Positive, option_rel(\{md}, genv_find_def(genv_globalenv(p), b), genv_find_def(genv_globalenv(tp), b)))",
    field([thm("genv_find_def")]),
  )
  let symbol = lemma(
    "genv_find_symbol_match",
    pr + "(∀ s : Positive, genv_find_symbol(genv_globalenv(tp), s) == genv_find_symbol(genv_globalenv(p), s))",
    field([thm("genv_find_symbol")]),
  )
  let optinv = thm("option_rel_cases")
  let diin = @ind_types.injectivity("option")
  let distinct = @ind_types.distinctness("option")
  let find = lemma(
    "genv_find_def_match",
    pr + "(∀ b : Positive, ∀ g : Globdef[A, V], genv_find_def(genv_globalenv(p), b) == SOME(g) → (∃ tg : Globdef[B, W], genv_find_def(genv_globalenv(tp), b) == SOME(tg) && match_globdef(le, rf, rv, ctx, g, tg)))",
    seq([
      gens, @tactics.disch_then(h => seq([
        strip(), @tactics.mp_tac(@bool.ispec(tm("(b : Positive)"), @drule.match_mp(def2)(h))),
        asm_rw([optinv, diin, distinct, @equal.gsym(distinct)]), meson([]),
      ])),
    ]),
  )
  let mgd = thm("match_globdef_cases")
  let gd = @ind_types.distinctness("globdef")
  let ginj = @ind_types.injectivity("globdef")
  let invert = seq([gens, @simp.once_rewrite_tac(ths([mgd])), rw([gd, @equal.gsym(gd), ginj]), meson([])])
  let fun_l = lemma(
    "match_globdef_fun_l",
    args + "∀ f : A, ∀ tg : Globdef[B, W], match_globdef(le, rf, rv, ctx, Gfun(f), tg) == (∃ cu : C, ∃ tf : B, tg == Gfun(tf) && rf(cu, f, tf) && le(cu, ctx))", invert,
  )
  let var_l = lemma(
    "match_globdef_var_l",
    args + "∀ v : Globvar[V], ∀ tg : Globdef[B, W], match_globdef(le, rf, rv, ctx, Gvar(v), tg) == (∃ tv : Globvar[W], tg == Gvar(tv) && match_globvar(rv, v, tv))", invert,
  )
  let of_def = (iff : @kernel.Thm, inv : @kernel.Thm) => seq([
    gens, @tactics.disch_then(h => seq([
      gens, rw([iff]), @tactics.disch_then(h1 => @tactics.mp_tac(@drule.match_mp(@drule.match_mp(find)(h))(h1))),
      rw([inv]), meson([]),
    ])),
  ])
  let ptr = lemma(
    "genv_find_funct_ptr_match",
    pr + "(∀ b : Positive, ∀ f : A, genv_find_funct_ptr(genv_globalenv(p), b) == SOME(f) → (∃ cu : C, ∃ tf : B, genv_find_funct_ptr(genv_globalenv(tp), b) == SOME(tf) && rf(cu, f, tf) && le(cu, ctx)))",
    of_def(thm("genv_find_funct_ptr_iff"), fun_l),
  )
  let _ = lemma(
    "genv_find_var_info_match",
    pr + "(∀ b : Positive, ∀ v : Globvar[V], genv_find_var_info(genv_globalenv(p), b) == SOME(v) → (∃ tv : Globvar[W], genv_find_var_info(genv_globalenv(tp), b) == SOME(tv) && match_globvar(rv, v, tv)))",
    of_def(thm("genv_find_var_info_iff"), var_l),
  )
  let funptr = thm("genv_find_funct_find_funct_ptr")
  let funct = lemma(
    "genv_find_funct_match",
    pr + "(∀ v : Val, ∀ f : A, genv_find_funct(genv_globalenv(p), v) == SOME(f) → (∃ cu : C, ∃ tf : B, genv_find_funct(genv_globalenv(tp), v) == SOME(tf) && rf(cu, f, tf) && le(cu, ctx)))",
    seq([
      gens, @tactics.disch_then(h => seq([
        gens, @tactics.disch_then(hv => seq([@tactics.assume_tac(hv), @tactics.strip_assume_tac(@drule.match_mp(thm("genv_find_funct_inv"))(hv))])),
        subst_vars(), rw([funptr]),
        @tactics.first_assum(hv => @tactics.accept_tac(@drule.match_mp(@drule.match_mp(ptr)(h))(@simp.rewrite_rule(ths([funptr]))(hv)))),
      ])),
    ]),
  )
  let volatile_eq = lemma(
    "genv_match_volatile",
    args + ges + "∀ b : Positive, option_rel(\{md}, genv_find_def(ge1, b), genv_find_def(ge2, b)) → (genv_block_is_volatile(ge2, b) == genv_block_is_volatile(ge1, b))",
    seq([
      rw([optinv, mgd, thm("match_globvar_cases")]), strip(), subst_vars(),
      asm_rw([thm("genv_block_is_volatile"), thm("genv_find_var_info"), thm("gvar_volatile")]),
    ]),
  )
  let se = lemma(
    "genv_senv_match",
    pr + "senv_equiv(genv_to_senv(genv_globalenv(p)), genv_to_senv(genv_globalenv(tp)))",
    seq([
      gens, @tactics.disch_then(h => seq([
        rw([thm("senv_equiv"), thm("genv_to_senv_fields"), thm("genv_public_symbol"), thm("genv_globalenv_public"),
          @drule.match_mp(symbol)(h), @drule.match_mp(thm("match_program_public"))(h)]),
        @tactics.gen_tac, @tactics.accept_tac(@drule.match_mp(volatile_eq)(@bool.ispec(tm("(b : Positive)"), @drule.match_mp(def2)(h)))),
      ])),
    ]),
  )
  let total = "∀ lf : Linker[A], ∀ lv : Linker[V], ∀ tr : (A) -> B, ∀ p : Program[A, V], ∀ tp : Program[B, V], match_program(lf, lv, (cu : Program[A, V]) => (f : A) => (tf : B) => tf == tr(f), (v : V) => (tv : V) => v == tv, p, tp) → "
  let by_match = (rule : @kernel.Thm) => seq([
    gens, @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(rule)(@simp.rewrite_rule(ths([thm("match_program")]))(h)))),
    meson([]),
  ])
  let _ = lemma("genv_find_funct_ptr_transf", total + "(∀ b : Positive, ∀ f : A, genv_find_funct_ptr(genv_globalenv(p), b) == SOME(f) → genv_find_funct_ptr(genv_globalenv(tp), b) == SOME(tr(f)))", by_match(ptr))
  let _ = lemma("genv_find_funct_transf", total + "(∀ v : Val, ∀ f : A, genv_find_funct(genv_globalenv(p), v) == SOME(f) → genv_find_funct(genv_globalenv(tp), v) == SOME(tr(f)))", by_match(funct))
  let _ = lemma("genv_find_symbol_transf", total + "(∀ s : Positive, genv_find_symbol(genv_globalenv(tp), s) == genv_find_symbol(genv_globalenv(p), s))", by_match(symbol))
  let _ = lemma("genv_senv_transf", total + "senv_equiv(genv_to_senv(genv_globalenv(p)), genv_to_senv(genv_globalenv(tp)))", by_match(se))
}
