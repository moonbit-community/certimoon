// CompCert's common/Linking.v (v3.18), the Linker class and the orders on
// global definitions and programs. A Linker[A] is the subtype of pairs of
// an operation and a relation satisfying the three Coq proof fields. The
// typeclass arguments become ordinary HOL arguments. linkorder_program
// names the order that Coq defines inline in its Linker_prog instance.
// The fundef and unit instances are in linking_instances.mbt. Program
// matching and the total and partial transformation proofs are in
// linking_match.mbt and linking_partial.mbt. The executable linkers for
// initializers, variables, global definitions and whole programs, and
// their success/commutation theorems, are outside the Renumber slice.
// The separate-compilation sections LINK_MATCH_PROGRAM, LINK_LIST,
// LINK_LIST_MATCH and composition of multiple passes are likewise unused.
//
// Not ported, for these reasons (this list covers all of Linking.v, whose
// port spans the linking*.mbt files): link_prog_inv, link_prog_succeeds,
// prog_defmap_elements, match_program_implies, link_match_globvar,
// link_match_globdef, match_globdef_linkorder, link_match_program,
// link_transf_partial_fundef, link_list_linkorder, link_list_match,
// nlist_forall2_identity, nlist_forall2_compose_inv and
// link_list_compose_passes.

///|
fn define_linking() -> Unit raise {
  let rep = "(((A, A) -> Option[A]), ((A, A) -> Bool))"
  let wf = def(
    "linker_wf",
    "∀ d : \{rep}, linker_wf(d) == ((∀ x : A, SND(d)(x, x)) && (∀ x : A, ∀ y : A, ∀ z : A, SND(d)(x, y) → SND(d)(y, z) → SND(d)(x, z)) && (∀ x : A, ∀ y : A, ∀ z : A, FST(d)(x, y) == SOME(z) → SND(d)(x, z) && SND(d)(y, z)))",
  )
  let exists = @tactics.prove(
    tm("∃ d : \{rep}, linker_wf(d)"),
    seq([
      @tactics.exists_tac(tm("(((x : A) => (y : A) => (NONE : Option[A])), ((x : A) => (y : A) => T))")),
      rw([wf, @pair.thm("FST"), @pair.thm("SND")]),
    ]),
  )
  let tybij = @class.new_type_definition("linker", ("mk_linker", "dest_linker"), exists)
  record("linker_tybij", tybij, kind="datatype")
  let _ = def("link", "∀ l : Linker[A], ∀ x : A, ∀ y : A, link(l, x, y) == FST(dest_linker(l))(x, y)")
  let _ = def("linkorder", "∀ l : Linker[A], ∀ x : A, ∀ y : A, linkorder(l, x, y) == SND(dest_linker(l))(x, y)")
  let _ = inductive("linkorder_fundef", [("linkorder_fundef", "(Fundef[A], Fundef[A]) -> Bool")], [
    "linkorder_fundef(fd, fd)",
    "linkorder_fundef(External(EF_external(id, sg)), Internal(f))",
  ])
  let _ = inductive("linkorder_varinit", [("linkorder_varinit", "(List[Init_data], List[Init_data]) -> Bool")], [
    "linkorder_varinit(il, il)",
    "linkorder_varinit(NIL, il)",
    "!(il == NIL) && init_data_list_size(il) == sz → linkorder_varinit(CONS(Init_space(sz), NIL), il)",
  ])
  let _ = inductive("linkorder_vardef", [("linkorder_vardef", "(Linker[V], Globvar[V], Globvar[V]) -> Bool")], [
    "linkorder(lv, a, b) && linkorder_varinit(i, j) → linkorder_vardef(lv, Mkglobvar(a, i, ro, vo), Mkglobvar(b, j, ro, vo))",
  ])
  let _ = inductive("linkorder_def", [("linkorder_def", "(Linker[A], Linker[V], Globdef[A, V], Globdef[A, V]) -> Bool")], [
    "linkorder(lf, f1, f2) → linkorder_def(lf, lv, Gfun(f1), Gfun(f2))",
    "linkorder_vardef(lv, v1, v2) → linkorder_def(lf, lv, Gvar(v1), Gvar(v2))",
  ])
  let _ = def(
    "linkorder_program",
    "∀ lf : Linker[A], ∀ lv : Linker[V], ∀ p1 : Program[A, V], ∀ p2 : Program[A, V], linkorder_program(lf, lv, p1, p2) == (prog_main(p1) == prog_main(p2) && (∀ id : Positive, MEM(id, prog_public(p1)) → MEM(id, prog_public(p2))) && (∀ id : Positive, ∀ gd1 : Globdef[A, V], ptree_get(id, prog_defmap(p1)) == SOME(gd1) → (∃ gd2 : Globdef[A, V], ptree_get(id, prog_defmap(p2)) == SOME(gd2) && linkorder_def(lf, lv, gd1, gd2) && (!MEM(id, prog_public(p2)) → gd2 == gd1))))",
  )
}

///|
fn prove_linking() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let wf = lemma(
    "linker_wf_fields", "∀ l : Linker[A], linker_wf(dest_linker(l))",
    meson([thm("linker_tybij")]),
  )
  let fields = @simp.rewrite_rule(ths([thm("linker_wf")]))(wf)
  let l = "∀ l : Linker[A], ∀ x : A, "
  let refl = lemma("linkorder_refl", l + "linkorder(l, x, x)", seq([rw([thm("linkorder")]), meson([fields])]))
  let _ = lemma(
    "linkorder_trans", l + "∀ y : A, ∀ z : A, linkorder(l, x, y) → linkorder(l, y, z) → linkorder(l, x, z)",
    seq([rw([thm("linkorder")]), meson([fields])]),
  )
  let _ = lemma(
    "link_linkorder", l + "∀ y : A, ∀ z : A, link(l, x, y) == SOME(z) → linkorder(l, x, z) && linkorder(l, y, z)",
    seq([rw([thm("link"), thm("linkorder")]), meson([fields])]),
  )
  let cases_on = (v : String, ty : String, name : String) =>
    @tactics.struct_cases_tac(@bool.ispec(tm("(\{v} : \{ty})"), @ind_types.cases(name)))
  let vr = lemma(
    "linkorder_vardef_refl",
    "∀ lv : Linker[V], ∀ v : Globvar[V], linkorder_vardef(lv, v, v)",
    seq([gens, cases_on("v", "Globvar[V]", "globvar"), meson([thm("linkorder_vardef_rules"), refl, thm("linkorder_varinit_rules")])]),
  )
  let dr = lemma(
    "linkorder_def_refl",
    "∀ lf : Linker[A], ∀ lv : Linker[V], ∀ gd : Globdef[A, V], linkorder_def(lf, lv, gd, gd)",
    seq([gens, cases_on("gd", "Globdef[A, V]", "globdef"), meson([thm("linkorder_def_rules"), refl, vr])]),
  )
  let _ = lemma(
    "linkorder_program_refl",
    "∀ lf : Linker[A], ∀ lv : Linker[V], ∀ p : Program[A, V], linkorder_program(lf, lv, p, p)",
    seq([rw([thm("linkorder_program")]), meson([dr])]),
  )
  let _ = lemma(
    "prog_defmap_linkorder",
    "∀ lf : Linker[A], ∀ lv : Linker[V], ∀ p1 : Program[A, V], ∀ p2 : Program[A, V], ∀ id : Positive, ∀ gd1 : Globdef[A, V], linkorder_program(lf, lv, p1, p2) → ptree_get(id, prog_defmap(p1)) == SOME(gd1) → (∃ gd2 : Globdef[A, V], ptree_get(id, prog_defmap(p2)) == SOME(gd2) && linkorder_def(lf, lv, gd1, gd2))",
    seq([rw([thm("linkorder_program")]), meson([])]),
  )
}
