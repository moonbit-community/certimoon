// CompCert v3.18, Selectionproof.v, wt_prog and helper_functions_preserved.
// See selection.mbt for the license.

///|
fn prove_selection_program_properties() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let program = [thm("selection_match_prog"), thm("match_program")]
  let fundef = [thm("selection_match_fundef"), thm("selection_sel_fundef"), thm("transf_partial_fundef")]
  // Every source function is checked, including a definition shadowed
  // by a later declaration of the same name in prog_defmap.
  let in_left = @tactics.prove(@common.tm((
    #|∀ r : (A, B) -> Bool, ∀ l : List[A], ∀ l' : List[B], list_forall2(r, l, l') →
    #|  (∀ x : A, MEM(x, l) → (∃ y : B, MEM(y, l') && r(x, y)))
  )), seq([
    @tactics.match_mp_tac(thm("list_forall2_induct")), rw([@lists.thm("MEM")]), op_meson([]),
  ]))
  let typed = @tactics.prove(@common.tm(selection_options + (
    #|∀ src : Cminor_program, ∀ fd : Cminor_fundef, ∀ tfd : Cminorsel_fundef,
    $|selection_match_fundef(\{selection_flags}, src, fd, tfd) → cminortyping_wt_fundef(fd)
  )), seq([
    gens, cases_on("fd", "Cminor_fundef", "fundef"), rw(fundef + [thm("cminortyping_wt_fundef")]),
    @tactics.disch_then(@tactics.choose_then(h =>
      cminorgen_binds(1, @bool.conjunct2(h), (xs, _) => {
        let fields = @drule.match_mp(thm("selection_sel_function_inv"))(xs[0])
        op_meson([@bool.conjunct1(fields), thm("cminortyping_type_function_sound")])
      }))),
  ]))
  let ctx = selection_prog_params + selection_prog + " → "
  lemma("selection_wt_prog", ctx + "cminortyping_wt_program(p)", seq([
    gens, rw(program + [thm("match_program_gen"), thm("cminortyping_wt_program")]),
    @tactics.disch_then(h => {
      let left = @drule.match_mp(in_left)(@bool.conjunct1(h))
      seq([
        gens, @tactics.disch_then(mem => {
          let matched = @drule.match_mp(left)(mem)
          let fns = @simp.rewrite_rule(@list.List([
            thm("match_ident_globdef"), @pair.thm("SND"), thm("match_globdef_fun_l"),
          ]))(matched)
          seq([@tactics.strip_assume_tac(fns), op_meson([typed])])
        }),
      ])
    }),
  ]))
  // Runtime helpers are external functions. Invert the relation on the
  // two definition maps, where the last declaration determines lookup.
  lemma("selection_helper_functions_preserved", ctx + (
    #|(∀ hf : Selection_helpers, selection_helper_functions_declared(p, hf) →
    #|  selection_helper_functions_declared(tp, hf))
  ), seq([
    gens, rw(program), @tactics.disch_then(h => {
      let defs = @drule.match_mp(thm("match_program_defmap"))(h)
      seq([
        gens, @tactics.disch_then(hf => @tactics.match_mp_tac(
          @drule.match_mp(thm("selection_helper_functions_declared_mono"))(hf))),
        gens, rw([thm("selection_helper_declared")]),
        @tactics.disch_then(get => {
          let pair = @bool.spec(@common.tm("(id : Positive)"), defs)
          let some = @simp.rewrite_rule(@list.List([
            get, thm("option_rel_cases"), @ind_types.injectivity("option"), @ind_types.distinctness("option"),
          ]))(pair)
          seq([
            @tactics.strip_assume_tac(some), subst_vars(),
            @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List(fundef + [
              thm("match_globdef_fun_l"), @ind_types.injectivity("res"),
            ]))),
            op_meson([]),
          ])
        }),
      ])
    }),
  ]))
}
