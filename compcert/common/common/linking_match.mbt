// CompCert's common/Linking.v (v3.18), sections MATCH_PROGRAM_GENERIC
// and the transformation lemmas. The generic context passes its order
// as a relation; match_program specializes it to linkorder_program.
// Both the compilation-unit witness for a function and the exact list of
// definitions are retained, including private names and duplicate keys.
// Coq's decoration of typeclass arguments is explicit in HOL.

///|
fn define_linking_match() -> Unit raise {
  let _ = inductive("match_globvar", [("match_globvar", "((V, W) -> Bool, Globvar[V], Globvar[W]) -> Bool")], [
    "rv(i1, i2) → match_globvar(rv, Mkglobvar(i1, init, ro, vo), Mkglobvar(i2, init, ro, vo))",
  ])
  let _ = inductive("match_globdef", [("match_globdef", "((C, C) -> Bool, (C, A, B) -> Bool, (V, W) -> Bool, C, Globdef[A, V], Globdef[B, W]) -> Bool")], [
    "le(cu, ctx) && rf(cu, f1, f2) → match_globdef(le, rf, rv, ctx, Gfun(f1), Gfun(f2))",
    "match_globvar(rv, v1, v2) → match_globdef(le, rf, rv, ctx, Gvar(v1), Gvar(v2))",
  ])
  let r = "∀ le : (C, C) -> Bool, ∀ rf : (C, A, B) -> Bool, ∀ rv : (V, W) -> Bool, ∀ ctx : C, "
  let _ = def(
    "match_ident_globdef",
    r + "∀ ig1 : (Positive, Globdef[A, V]), ∀ ig2 : (Positive, Globdef[B, W]), match_ident_globdef(le, rf, rv, ctx, ig1, ig2) == (FST(ig1) == FST(ig2) && match_globdef(le, rf, rv, ctx, SND(ig1), SND(ig2)))",
  )
  let _ = def(
    "match_program_gen",
    r + "∀ p1 : Program[A, V], ∀ p2 : Program[B, W], match_program_gen(le, rf, rv, ctx, p1, p2) == (list_forall2((ig1 : (Positive, Globdef[A, V])) => (ig2 : (Positive, Globdef[B, W])) => match_ident_globdef(le, rf, rv, ctx, ig1, ig2), prog_defs(p1), prog_defs(p2)) && prog_main(p2) == prog_main(p1) && prog_public(p2) == prog_public(p1))",
  )
  let _ = def(
    "match_program",
    "∀ lf : Linker[A], ∀ lv : Linker[V], ∀ rf : (Program[A, V], A, B) -> Bool, ∀ rv : (V, W) -> Bool, ∀ p1 : Program[A, V], ∀ p2 : Program[B, W], match_program(lf, lv, rf, rv, p1, p2) == match_program_gen((cu : Program[A, V]) => (ctx : Program[A, V]) => linkorder_program(lf, lv, cu, ctx), rf, rv, p1, p1, p2)",
  )
}

///|
fn prove_linking_match() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let gen = thm("match_program_gen")
  let pr = thm("match_program")
  let match_ctx = "∀ le : (C, C) -> Bool, ∀ rf : (C, A, B) -> Bool, ∀ rv : (V, W) -> Bool, ∀ ctx : C, ∀ p1 : Program[A, V], ∀ p2 : Program[B, W], match_program_gen(le, rf, rv, ctx, p1, p2) → "
  let _ = lemma(
    "match_program_defmap",
    match_ctx + "(∀ id : Positive, option_rel((g1 : Globdef[A, V]) => (g2 : Globdef[B, W]) => match_globdef(le, rf, rv, ctx, g1, g2), ptree_get(id, prog_defmap(p1)), ptree_get(id, prog_defmap(p2))))",
    seq([
      rw([gen, thm("prog_defmap"), thm("match_ident_globdef")]),
      strip(), @tactics.match_mp_tac(thm("ptree_of_list_related")), asm_rw([]),
    ]),
  )
  let _ = lemma("match_program_gen_main", match_ctx + "prog_main(p2) == prog_main(p1)", seq([rw([gen]), meson([])]))
  let _ = lemma("match_program_public", match_ctx + "prog_public(p2) == prog_public(p1)", seq([rw([gen]), meson([])]))
  let lk = "∀ lf : Linker[A], ∀ lv : Linker[V], "
  let _ = lemma(
    "match_program_main",
    lk + "∀ rf : (Program[A, V], A, B) -> Bool, ∀ rv : (V, W) -> Bool, ∀ p1 : Program[A, V], ∀ p2 : Program[B, W], match_program(lf, lv, rf, rv, p1, p2) → prog_main(p2) == prog_main(p1)",
    seq([rw([pr, gen]), meson([])]),
  )
  let eqv = "((x : V) => (y : V) => x == y)"
  let ctx = lemma(
    "match_transform_program_contextual",
    lk + "∀ rf : (Program[A, V], A, B) -> Bool, ∀ transf : (A) -> B, ∀ p : Program[A, V], (∀ f : A, rf(p, f, transf(f))) → match_program(lf, lv, rf, \{eqv}, p, transform_program(transf, p))",
    seq([
      gens, @tactics.disch_tac,
      rw([pr, gen, thm("transform_program"), thm("prog_defs"), thm("prog_main"), thm("prog_public")]),
      @tactics.spec_tac(tm("prog_defs((p : Program[A, V]))"), tm("(gl : List[(Positive, Globdef[A, V])])")),
      @lists.list_induct_tac, asm_rw([@lists.thm("MAP"), thm("list_forall2_nil_l")]),
      @tactics.match_mp_tac(@bool.conjunct2(thm("list_forall2_rules"))), asm_rw([]),
      @tactics.struct_cases_tac(@bool.ispec(tm("(h : (Positive, Globdef[A, V]))"), @pair.thm("PAIR_SURJECTIVE"))),
      @tactics.struct_cases_tac(@bool.ispec(tm("(y : Globdef[A, V])"), @ind_types.cases("globdef"))),
      rw([thm("match_ident_globdef"), thm("transform_program_globdef"), @pair.thm("FST"), @pair.thm("SND")]),
      @tactics.first(@list.List([
        seq([
          @tactics.match_mp_tac(@bool.conjunct1(thm("match_globdef_rules"))),
          @tactics.exists_tac(tm("(p : Program[A, V])")), asm_rw([thm("linkorder_program_refl")]),
        ]),
        seq([
          @tactics.match_mp_tac(@bool.conjunct2(thm("match_globdef_rules"))),
          @tactics.struct_cases_tac(@bool.ispec(tm("(a : Globvar[V])"), @ind_types.cases("globvar"))),
          @tactics.match_mp_tac(thm("match_globvar_rules")), rw([]),
        ]),
      ])),
    ]),
  )
  let _ = lemma(
    "match_transform_program",
    lk + "∀ transf : (A) -> B, ∀ p : Program[A, V], match_program(lf, lv, (cu : Program[A, V]) => (f : A) => (tf : B) => tf == transf(f), \{eqv}, p, transform_program(transf, p))",
    seq([gens, @tactics.match_mp_tac(ctx), rw([])]),
  )
}
