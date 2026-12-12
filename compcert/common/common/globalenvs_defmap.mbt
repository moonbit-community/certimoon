// CompCert's common/Globalenvs.v (v3.18), find_def_symbol. The step and
// induction lemmas below name the invariant REC in the Coq proof. The
// two folds update the program map and environment in the same order,
// so the statement also holds for repeated names in prog_defs.

///|
fn prove_genv_defmap() -> Unit raise {
  let mty = "Ptree_tree[Globdef[F, V]]"
  let bindings = "∀ m : \{mty}, ∀ ge : Genv[F, V], ∀ id : Positive, ∀ g : Globdef[F, V], "
  let agrees = (m : String, ge : String) =>
    "((ptree_get(id, \{m}) == SOME(g)) == (∃ b : Positive, genv_find_symbol(\{ge}, id) == SOME(b) && genv_find_def(\{ge}, b) == SOME(g)))"
  let put = "((m : \{mty}) => (ig : (Positive, Globdef[F, V])) => ptree_set(FST(ig), SND(ig), m))"
  let project = [thm("genv_find_symbol"), thm("genv_find_def")]
  let option = [@ind_types.distinctness("option"), @ind_types.injectivity("option"), @theorems.thm("UNWIND_THM1")]
  let step = lemma(
    "genv_find_def_symbol_step",
    bindings + "∀ ig : (Positive, Globdef[F, V]), \{agrees("m", "ge")} → \{agrees("ptree_set(FST(ig), SND(ig), m)", "genv_add_global(ge, ig)")}",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac), rw(project + [thm("genv_add_global_fields"), thm("ptree_gsspec")]),
      @class.asm_cases_tac(tm("(id : Positive) == FST((ig : (Positive, Globdef[F, V])))")),
      asm_rw(option),
      @tactics.strip_assume_tac(@bool.ispec(tm("ptree_get(id, genv_symb((ge : Genv[F, V])))"), @ind_types.cases("option"))),
      asm_rw(option),
      have("!((a : Positive) == genv_next((ge : Genv[F, V])))", meson([thm("genv_symb_range"), thm("Plt_ne")])),
      asm_rw([]),
    ]),
  )
  let aux = lemma(
    "genv_find_def_symbol_rec",
    "∀ l : List[(Positive, Globdef[F, V])], " + bindings + "\{agrees("m", "ge")} → \{agrees("fold_left(" + put + ", l, m)", "genv_add_globals(ge, l)")}",
    seq([
      rw([thm("genv_add_globals")]), @lists.list_induct_tac, rw([thm("fold_left")]),
      strip(), @tactics.first_assum(@tactics.match_mp_tac), @tactics.match_mp_tac(step), asm_rw([]),
    ]),
  )
  let symbol = lemma(
    "genv_find_def_symbol",
    "∀ p : Program[F, V], ∀ id : Positive, ∀ g : Globdef[F, V], \{agrees("prog_defmap(p)", "genv_globalenv(p)")}",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac), rw([thm("prog_defmap"), thm("ptree_of_list"), thm("genv_globalenv")]),
      @tactics.match_mp_tac(aux), rw(project + [thm("genv_empty_genv_fields"), thm("ptree_gempty")] + option),
    ]),
  )
  let _ = lemma(
    "genv_find_symbol_exists",
    "∀ p : Program[F, V], ∀ id : Positive, ∀ g : Globdef[F, V], MEM((id, g), prog_defs(p)) → (∃ b : Positive, genv_find_symbol(genv_globalenv(p), id) == SOME(b))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac), @tactics.disch_tac,
      have("MEM(id, prog_defs_names((p : Program[F, V])))", seq([
        rw([thm("prog_defs_names"), @lists.thm("MEM_MAP")]), @tactics.exists_tac(tm("((id : Positive), (g : Globdef[F, V]))")),
        asm_rw([@pair.thm("FST")]),
      ])),
      meson([thm("prog_defmap_dom"), symbol]),
    ]),
  )
}
