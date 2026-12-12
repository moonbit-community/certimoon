// CompCert v3.18, Selection.v and Selectionproof.v, selection of a
// function body. See selection.mbt for the license. The known_id set
// already lives in Cminortyping. Native RV64 operations do not inspect
// the split-long helper record. Program-level helper lookup is separate.

///|
let selection_function_params : String = selection_options + "∀ dm : \{selection_defmap}, "

///|
let selection_function_args : String = "reloc, size, heuristic, compile, dm"

///|
fn define_selection_function() -> Unit raise {
  let args = selection_function_args
  def("selection_sel_function", selection_function_params + (
    #|∀ f : Cminor_function,
    $|selection_sel_function(\{args}, f) ==
    $|  bind(cminortyping_type_function(f), (env : \{cmty_te}) =>
    $|  bind(selection_sel_stmt(\{args}, cminortyping_known_id(f), env, cminor_fn_body(f), CminorSel_Sskip),
    #|    (body : Cminorsel_stmt) =>
    #|      OK(CminorSel_Mkfunction(cminor_fn_sig(f), cminor_fn_params(f), cminor_fn_vars(f),
    #|        cminor_fn_stackspace(f), body))))
  ))
  def("selection_sel_fundef", selection_function_params +
    "∀ fd : Cminor_fundef, selection_sel_fundef(\{args}, fd) == " +
    "transf_partial_fundef(selection_sel_function(\{args}), fd)")
}

///|
fn prove_selection_function() -> Unit raise {
  let args = selection_function_args
  let ctx = selection_function_params +
    "∀ f : Cminor_function, ∀ tf : Cminorsel_function, selection_sel_function(\{args}, f) == OK(tf) → "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let inv = "selection_sel_function_inv"
  lemma(inv, ctx + (
    $|(∃ env : \{cmty_te}, cminortyping_type_function(f) == OK(env) &&
    $|  selection_sel_stmt(\{args}, cminortyping_known_id(f), env, cminor_fn_body(f), CminorSel_Sskip) ==
    #|    OK(cminorsel_fn_body(tf))) &&
    #|cminorsel_fn_sig(tf) == cminor_fn_sig(f) && cminorsel_fn_params(tf) == cminor_fn_params(f) &&
    #|cminorsel_fn_vars(tf) == cminor_fn_vars(f) && cminorsel_fn_stackspace(tf) == cminor_fn_stackspace(f)
  ), seq([
    gens, rw([thm("selection_sel_function")]), @tactics.disch_then(h =>
      cminorgen_binds(2, h, (_, result) => {
        let eq = @simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))(result)
        seq([rw([@equal.sym(eq), thm("cminorsel_fn_body"), thm("cminorsel_fn_sig"),
          thm("cminorsel_fn_params"), thm("cminorsel_fn_vars"), thm("cminorsel_fn_stackspace")]), op_meson([])])
      })),
  ]))
  for field in ["sig", "stackspace"] {
    lemma("selection_" + field + "_function_translated",
      ctx + "cminorsel_fn_\{field}(tf) == cminor_fn_\{field}(f)", seq([
        gens, @tactics.disch_then(h => op_meson([@drule.match_mp(thm(inv))(h)])),
      ]))
  }
  let defs = [thm("selection_sel_fundef"), thm("transf_partial_fundef")]
  let fields = [thm("cminorsel_funsig"), thm("cminor_funsig")]
  let ok = @ind_types.injectivity("res")
  lemma("selection_sig_fundef_translated", selection_function_params + (
    #|∀ fd : Cminor_fundef, ∀ tfd : Cminorsel_fundef,
    $|selection_sel_fundef(\{args}, fd) == OK(tfd) → cminorsel_funsig(tfd) == cminor_funsig(fd)
  ), seq([
    gens, @tactics.thenl(cases_on("fd", "Cminor_fundef", "fundef"), @list.List([
      seq([rw(defs), @tactics.disch_then(h => cminorgen_binds(1, h, (xs, eq) => {
        let out = @simp.rewrite_rule(@list.List([ok]))(eq)
        let sig_eq = @drule.match_mp(thm("selection_sig_function_translated"))(xs[0])
        rw([@equal.sym(out), sig_eq] + fields)
      }))]),
      seq([rw(defs + [ok]), @tactics.disch_then(h => rw([@equal.sym(h)] + fields))]),
    ])),
  ]))
}
