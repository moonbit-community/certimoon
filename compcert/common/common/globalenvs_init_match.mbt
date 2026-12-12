// CompCert's common/Globalenvs.v (v3.18), initialization in
// MATCH_PROGRAMS and TRANSFORM_TOTAL. Identical symbol lookups give
// identical initialization results, including failure. The match and
// transf theorems use CompCert's original successful-result statements.

///|
fn prove_genv_init_match() -> Unit raise {
  let ge = "∀ ge1 : Genv[A, V], ∀ ge2 : Genv[B, W], "
  let sym = "(∀ s : Positive, genv_find_symbol(ge2, s) == genv_find_symbol(ge1, s))"
  let loc = "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let datum = lemma(
    "genv_store_init_data_symbols",
    ge + sym + " → (∀ i : Init_data, \{loc}genv_store_init_data(ge2, m, b, ofs, i) == genv_store_init_data(ge1, m, b, ofs, i))",
    seq([gens, @tactics.disch_then(h => rw([thm("genv_store_init_data"), h]))]),
  )
  let il = thm("genv_store_init_data_list")
  let stores = lemma(
    "genv_store_init_data_list_symbols",
    ge + sym + " → (∀ il : List[Init_data], \{loc}genv_store_init_data_list(ge2, m, b, ofs, il) == genv_store_init_data_list(ge1, m, b, ofs, il))",
    seq([
      gens, @tactics.disch_then(h => seq([@lists.list_induct_tac, asm_rw([il, @drule.match_mp(datum)(h)])])),
    ]),
  )
  let rel = "∀ le : (C, C) -> Bool, ∀ rf : (C, A, B) -> Bool, ∀ rv : (V, W) -> Bool, ∀ ctx : C, "
  let matched = "((ig1 : (Positive, Globdef[A, V])) => (ig2 : (Positive, Globdef[B, W])) => match_ident_globdef(le, rf, rv, ctx, ig1, ig2))"
  let one = lemma(
    "genv_alloc_global_match",
    rel + ge + sym + " → (∀ ig1 : (Positive, Globdef[A, V]), ∀ ig2 : (Positive, Globdef[B, W]), match_ident_globdef(le, rf, rv, ctx, ig1, ig2) → (∀ m : Mem, genv_alloc_global(ge2, m, ig2) == genv_alloc_global(ge1, m, ig1)))",
    seq([
      gens, @tactics.disch_then(h => seq([
        rw([thm("match_ident_globdef"), thm("match_globdef_cases"), thm("match_globvar_cases")]),
        strip(), subst_vars(),
        asm_rw([thm("genv_alloc_global"), thm("gvar_init"), thm("genv_perm_globvar"), thm("gvar_readonly"), thm("gvar_volatile"), @drule.match_mp(stores)(h)]),
      ])),
    ]),
  )
  let all = lemma(
    "genv_alloc_globals_symbols",
    rel + ge + sym + " → (∀ gl1 : List[(Positive, Globdef[A, V])], ∀ gl2 : List[(Positive, Globdef[B, W])], list_forall2(\{matched}, gl1, gl2) → (∀ m : Mem, genv_alloc_globals(ge2, m, gl2) == genv_alloc_globals(ge1, m, gl1)))",
    seq([
      gens, @tactics.disch_then(h => seq([
        @tactics.match_mp_tac(thm("list_forall2_induct_at")), rw([thm("genv_alloc_globals")]), strip(),
        @tactics.first_assum(hg => asm_rw([@drule.match_mp(@drule.match_mp(one)(h))(hg)])),
      ])),
    ]),
  )
  let pr = rel + "∀ p : Program[A, V], ∀ tp : Program[B, W], match_program_gen(le, rf, rv, ctx, p, tp) → "
  let symbols = thm("genv_find_symbol_match")
  let _ = lemma(
    "genv_store_init_data_list_match",
    pr + "(∀ il : List[Init_data], \{loc}∀ m1 : Mem, genv_store_init_data_list(genv_globalenv(p), m, b, ofs, il) == SOME(m1) → genv_store_init_data_list(genv_globalenv(tp), m, b, ofs, il) == SOME(m1))",
    seq([gens, @tactics.disch_then(h => rw([@drule.match_mp(stores)(@drule.match_mp(symbols)(h))]))]),
  )
  let allocs = lemma(
    "genv_alloc_globals_match",
    pr + "(∀ gl1 : List[(Positive, Globdef[A, V])], ∀ gl2 : List[(Positive, Globdef[B, W])], list_forall2(\{matched}, gl1, gl2) → (∀ m : Mem, ∀ m1 : Mem, genv_alloc_globals(genv_globalenv(p), m, gl1) == SOME(m1) → genv_alloc_globals(genv_globalenv(tp), m, gl2) == SOME(m1)))",
    seq([
      gens, @tactics.disch_then(h => seq([
        gens, @tactics.disch_then(hg => rw([@drule.match_mp(@drule.match_mp(all)(@drule.match_mp(symbols)(h)))(hg)])),
      ])),
    ]),
  )
  let success = "(∀ m : Mem, genv_init_mem(p) == SOME(m) → genv_init_mem(tp) == SOME(m))"
  let init = lemma(
    "genv_init_mem_match", pr + success,
    seq([
      gens, @tactics.disch_then(h => seq([
        rw([thm("genv_init_mem")]),
        @tactics.accept_tac(@bool.ispec(tm("mem_empty"), @drule.match_mp(@drule.match_mp(allocs)(h))(@bool.conjunct1(@simp.rewrite_rule(ths([thm("match_program_gen")]))(h))))),
      ])),
    ]),
  )
  let total = "∀ lf : Linker[A], ∀ lv : Linker[V], ∀ tr : (A) -> B, ∀ p : Program[A, V], ∀ tp : Program[B, V], match_program(lf, lv, (cu : Program[A, V]) => (f : A) => (tf : B) => tf == tr(f), (v : V) => (tv : V) => v == tv, p, tp) → "
  let _ = lemma(
    "genv_init_mem_transf", total + success,
    seq([gens, @tactics.disch_then(h => @tactics.accept_tac(@drule.match_mp(init)(@simp.rewrite_rule(ths([thm("match_program")]))(h))))]),
  )
}
