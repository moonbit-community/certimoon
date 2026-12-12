// CompCert v3.18, backend/Selection.v and Selectionproof.v.
// See selection.mbt for the license. The RV64 translation checks all
// helper declarations before processing any functions. Each linked
// compilation unit has its own definition map and helper witnesses.

///|
let selection_flags : String = "reloc, size, heuristic, compile"

///|
let selection_prog_params : String = selection_call_params + "∀ tp : Cminorsel_program, "

///|
let selection_prog : String = "selection_match_prog(\{selection_flags}, p, tp)"

///|
fn define_selection_program() -> Unit raise {
  let opts = selection_flags
  def("selection_sel_program", selection_call_params + (
    $|selection_sel_program(\{opts}, p) ==
    #|  bind(selection_get_helpers(prog_defmap(p)), (hf : Selection_helpers) =>
    $|    transform_partial_program(selection_sel_fundef(\{opts}, prog_defmap(p)), p))
  ))
  def("selection_match_fundef", selection_options + (
    #|∀ src : Cminor_program, ∀ fd : Cminor_fundef, ∀ tfd : Cminorsel_fundef,
    $|selection_match_fundef(\{opts}, src, fd, tfd) ==
    #|  (∃ hf : Selection_helpers, selection_helper_functions_declared(src, hf) &&
    $|    selection_sel_fundef(\{opts}, prog_defmap(src), fd) == OK(tfd))
  ))
  def("selection_match_prog", selection_prog_params + (
    $|\{selection_prog} == match_program(linker_fundef, linker_unit,
    $|  selection_match_fundef(\{opts}), (x : Unit) => (y : Unit) => x == y, p, tp)
  ))
}

///|
fn prove_selection_program() -> Unit raise {
  let opts = selection_flags
  let matched = thm("selection_match_prog")
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ctx = selection_prog_params + selection_prog + " → "
  lemma("selection_transf_program_match", selection_prog_params +
    "selection_sel_program(\{opts}, p) == OK(tp) → \{selection_prog}", seq([
      gens, rw([thm("selection_sel_program"), matched]),
      @tactics.disch_then(h => cminorgen_binds(1, h, (xs, tr) => {
        let helpers = @drule.match_mp(thm("selection_get_helpers_correct"))(xs[0])
        let program = @drule.match_mp(thm("match_transform_partial_program_contextual"))(tr)
        seq([
          @tactics.match_mp_tac(program), rw([thm("selection_match_fundef")]),
          gens, @tactics.disch_tac, op_meson([helpers]),
        ])
      })),
    ]))
  let unfold = rw([matched, thm("match_program")])
  for (name, rule, result) in [
    ("symbols_preserved", "genv_find_symbol_match",
      "∀ id : Positive, genv_find_symbol(genv_globalenv(tp), id) == genv_find_symbol(genv_globalenv(p), id)"),
    ("senv_preserved", "genv_senv_match",
      "senv_equiv(genv_to_senv(genv_globalenv(p)), genv_to_senv(genv_globalenv(tp)))"),
  ] {
    lemma("selection_" + name, ctx + "(" + result + ")", seq([
      unfold, gens, @tactics.disch_then(h => @tactics.match_accept_tac(@drule.match_mp(thm(rule))(h))),
    ]))
  }
  for (name, lookup, ty) in [
    ("function_ptr_translated", "genv_find_funct_ptr", "Positive"),
    ("functions_translated", "genv_find_funct", "Val"),
  ] {
    lemma("selection_" + name, ctx + (
      $|(∀ x : \{ty}, ∀ fd : Cminor_fundef, \{lookup}(genv_globalenv(p), x) == SOME(fd) →
      #|  (∃ src : Cminor_program, ∃ tfd : Cminorsel_fundef,
      $|    \{lookup}(genv_globalenv(tp), x) == SOME(tfd) &&
      $|    selection_match_fundef(\{opts}, src, fd, tfd) &&
      #|    linkorder_program(linker_fundef, linker_unit, src, p)))
    ), seq([
      unfold, gens, @tactics.disch_then(h => {
        let translate = @drule.match_mp(thm(lookup + "_match"))(h)
        @tactics.match_accept_tac(@equal.conv_rule(@equal.depth_conv(@equal.beta_conv), translate))
      }),
    ]))
  }
  lemma("selection_match_fundef_sig", selection_options + (
    #|∀ src : Cminor_program, ∀ fd : Cminor_fundef, ∀ tfd : Cminorsel_fundef,
    $|selection_match_fundef(\{opts}, src, fd, tfd) → cminorsel_funsig(tfd) == cminor_funsig(fd)
  ), seq([
    gens, rw([thm("selection_match_fundef")]), @tactics.strip_tac,
    op_meson([thm("selection_sig_fundef_translated")]),
  ]))
}
