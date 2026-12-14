// CompCert v3.18, backend/Stackingproof.v, unfold_transf_function through
// size_no_overflow. See stacking_program.mbt for the license.

///|
fn prove_stacking_unfold() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ok = "∀ f : Linear_function, ∀ tf : Mach_function, stacking_transf_function(f) == OK(tf) → "
  let fe = "stacklayout_make_env(bounds_function_bounds(f))"
  let output = (
    $|tf == Mach_Mkfunction(linear_fn_sig(f), stacking_transl_body(f, \{fe}), fe_size(\{fe}),
    $|  integers_repr(fe_ofs_link(\{fe})), integers_repr(fe_ofs_retaddr(\{fe})))
  )
  let typed = "lineartyping_wt_function(f)"
  let fits = "fe_size(\{fe}) <= two_power_nat(64) - int_of_num(1)"
  let distinct = @ind_types.distinctness("res")
  let checked = @tactics.prove(@common.tm(ok + output + " && " + typed + " && " + fits), seq([
    gens, rw([thm("stacking_transf_function")]), @tactics.repeat_tac(@class.cond_cases_tac),
    rw([distinct, @equal.gsym(distinct), @ind_types.injectivity("res")]),
    op_meson([@int.int_arith(@common.tm("∀ x : Int, ∀ y : Int, !(x < y) → y <= x"))]),
  ]))
  for i, item in [
    ("stacking_unfold_transf_function", output),
    ("stacking_transf_function_well_typed", typed),
    ("stacking_size_no_overflow", fits),
  ] {
    lemma(item.0, ok + item.1, seq([
      gens, @tactics.disch_then(h =>
        @tactics.accept_tac(@bool.conjuncts_rule(@drule.match_mp(checked)(h)).to_array()[i])),
    ]))
  }
}
