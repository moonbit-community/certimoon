// CompCert v3.18, Selection.v and Selectionproof.v. See selection.mbt
// for the license. Only external declarations marked EF_runtime are
// candidates for the arithmetic helper functions.

///|
let selection_globdef : String = "Globdef[Cminor_fundef, Unit]"

///|
fn define_selection_lookup() -> Unit raise {
  let gd = selection_globdef
  let map = selection_defmap
  def("selection_globdef_of_interest", (
    $|∀ gd : \{gd}, selection_globdef_of_interest(gd) == (match gd {
    #|  Gfun(External(EF_runtime(name, sg))) => T;
    #|  other => F
    #|})
  ))
  def("selection_record_globdefs", (
    $|∀ dm : \{map}, selection_record_globdefs(dm) ==
    $|  ptree_fold((m : \{map}) => (id : Positive) => (gd : \{gd}) =>
    #|    if selection_globdef_of_interest(gd) { ptree_set(id, gd, m) } else { m }, dm, ptree_empty)
  ))
  def("selection_lookup_helper_aux", (
    #|∀ name : List[Char], ∀ sg : Signature, ∀ acc : Option[Positive],
    $|∀ id : Positive, ∀ gd : \{gd}, selection_lookup_helper_aux(name, sg, acc, id, gd) == (match gd {
    #|  Gfun(External(EF_runtime(name', sg'))) =>
    #|    (if name == name' && sg == sg' { SOME(id) } else { acc });
    #|  other => acc
    #|})
  ))
  let missing = @lib.coq_string(": missing or incorrect declaration")
  def("selection_lookup_helper", (
    $|∀ globs : \{map}, ∀ name : List[Char], ∀ sg : Signature,
    #|selection_lookup_helper(globs, name, sg) ==
    #|  (match ptree_fold(selection_lookup_helper_aux(name, sg), globs, NONE) {
    #|    SOME(id) => OK(id);
    $|    NONE => Error([MSG(name), MSG(\{missing})])
    #|  })
  ))
}

///|
fn prove_selection_lookup() -> Unit raise {
  let tm = @common.tm
  let gd = selection_globdef
  let map = selection_defmap
  let pair = "(Positive, \{gd})"
  let runtime = "Gfun(External(EF_runtime(name, sg)))"
  let name = "∀ name : List[Char], ∀ sg : Signature, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let some = @ind_types.injectivity("option")
  let none = @ind_types.distinctness("option")
  let fold_spec = thm("ptree_fold_spec")
  let complete = thm("ptree_elements_complete")
  // Both folds can return a binding only if it came from the initial
  // accumulator or from one of the entries in ptree_elements.
  let split = @tactics.struct_cases_tac(@bool.ispec(tm("(h : \{pair})"), @pair.thm("PAIR_SURJECTIVE")))
  let found = (body : String, step : @tactics.Tactic) => @tactics.prove(
    tm("∀ l : List[\{pair}], " + body), seq([
      @lists.list_induct_tac, rw([thm("fold_left"), @lists.thm("MEM")]),
      gens, split, rw([@pair.thm("FST"), @pair.thm("SND")]),
      @tactics.disch_then(h => @tactics.first_assum(ih => @tactics.mp_tac(@drule.match_mp(ih)(h)))),
      step,
    ]))
  let record = found((
    $|∀ id : Positive, ∀ gd : \{gd}, ∀ acc : \{map},
    $|ptree_get(id, fold_left((m : \{map}) => (p : \{pair}) =>
    #|  if selection_globdef_of_interest(SND(p)) { ptree_set(FST(p), SND(p), m) } else { m }, l, acc)) == SOME(gd) →
    #|  ptree_get(id, acc) == SOME(gd) || MEM((id, gd), l)
  ), seq([
    @class.cond_cases_tac, rw([thm("ptree_gsspec"), @pair.thm("PAIR_EQ")]),
    @tactics.try_tac(@class.cond_cases_tac), @simp.asm_rewrite_tac(@list.List([some])), op_meson([]),
  ]))
  lemma("selection_record_globdefs_sound", (
    $|∀ dm : \{map}, ∀ id : Positive, ∀ gd : \{gd},
    #|ptree_get(id, selection_record_globdefs(dm)) == SOME(gd) → ptree_get(id, dm) == SOME(gd)
  ), seq([
    gens, rw([thm("selection_record_globdefs"), fold_spec]),
    @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(record)(h))),
    rw([thm("ptree_gempty"), none]), op_meson([complete]),
  ]))
  let hit = @tactics.prove(tm(name + (
    $|∀ acc : Option[Positive], ∀ k : Positive, ∀ gd : \{gd}, ∀ id : Positive,
    #|selection_lookup_helper_aux(name, sg, acc, k, gd) == SOME(id) →
    $|  acc == SOME(id) || (id, \{runtime}) == (k, gd)
  )), seq([
    gens, rw([thm("selection_lookup_helper_aux")]),
    selectop_match([
      seq([@class.cond_cases_tac, rw([some, @pair.thm("PAIR_EQ")]), op_meson([])]),
      op_meson([]),
    ]),
  ]))
  let lookup = found(name + (
    #|∀ id : Positive, ∀ acc : Option[Positive],
    $|fold_left((a : Option[Positive]) => (p : \{pair}) =>
    #|  selection_lookup_helper_aux(name, sg, a, FST(p), SND(p)), l, acc) == SOME(id) →
    $|  acc == SOME(id) || MEM((id, \{runtime}), l)
  ), op_meson([hit]))
  let result = tm((
    #|ptree_fold(selection_lookup_helper_aux((name : List[Char]), (sg : Signature)),
    $|  (globs : \{map}), NONE)
  ))
  lemma("selection_lookup_helper_correct_1", "∀ globs : \{map}, " + name + (
    #|∀ id : Positive, selection_lookup_helper(globs, name, sg) == OK(id) →
    $|  ptree_get(id, globs) == SOME(\{runtime})
  ), seq([
    gens, rw([thm("selection_lookup_helper")]),
    @tactics.struct_cases_then(h => seq([@tactics.subst1_tac(h), @tactics.assume_tac(h)]))(
      @bool.ispec(result, @ind_types.cases("option"))),
    rw([@ind_types.distinctness("res"), @ind_types.injectivity("res")]),
    @tactics.disch_tac, subst_vars(),
    @tactics.pop_assum(h => @tactics.mp_tac(@drule.match_mp(lookup)(
      @simp.rewrite_rule(@list.List([fold_spec]))(h)))),
    rw([none]), op_meson([complete]),
  ]))
  lemma("selection_lookup_helper_correct", "∀ dm : \{map}, " + name + (
    #|∀ id : Positive, selection_lookup_helper(selection_record_globdefs(dm), name, sg) == OK(id) →
    $|  ptree_get(id, dm) == SOME(\{runtime})
  ), op_meson([thm("selection_lookup_helper_correct_1"), thm("selection_record_globdefs_sound")]))
}
