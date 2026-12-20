// CompCert v3.18, backend/RTLgenproof.v. See rtlgen.mbt for the license.
// The branch predictor is fixed across compilation units. Matching a
// function does not need the unit witnessing its link order.

///|
let rtlgen_prog_params : String =
  "∀ likely : \{rtlgen_likely}, ∀ p : Cminorsel_program, ∀ tp : Program[Fundef[Rtl_function], Unit], "

///|
let rtlgen_prog : String = "rtlgen_match_prog(likely, p, tp)"

///|
fn prove_rtlgen_signature() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ok = @ind_types.injectivity("res")
  let defs = [thm("rtlgen_transl_fundef"), thm("transf_partial_fundef")]
  let signatures = [thm("cminorsel_funsig"), thm("rtl_funsig")]
  lemma("rtlgen_sig_transl_function", (
    $|∀ likely : \{rtlgen_likely}, ∀ f : Cminorsel_fundef, ∀ tf : Fundef[Rtl_function],
    #|rtlgen_transl_fundef(likely, f) == OK(tf) → rtl_funsig(tf) == cminorsel_funsig(f)
  ), seq([
    gens, @tactics.thenl(cases_on("f", "Cminorsel_fundef", "fundef"), @list.List([
      seq([
        rw(defs), @tactics.disch_then(h => cminorgen_binds(1, h, (xs, internal) => {
          let simple = @simp.rewrite_rule(@list.List([ok]))
          let run = @simp.rewrite_rule(@list.List([thm("rtlgen_transl_function")]))(xs[0])
          cminorgen_binds(1, run, (_, body) =>
            rw([@equal.sym(simple(internal)), @equal.sym(simple(body)), thm("rtl_fn_sig")] + signatures))
        })),
      ]),
      seq([rw(defs + [ok]), @tactics.disch_then(h => rw([@equal.sym(h)] + signatures))]),
    ])),
  ]))
}

///|
fn prove_rtlgen_program() -> Unit raise {
  def("rtlgen_match_prog", rtlgen_prog_params + (
    $|\{rtlgen_prog} == match_program(linker_fundef, linker_unit,
    #|  (cu : Cminorsel_program) => (fd : Cminorsel_fundef) => (tfd : Fundef[Rtl_function]) =>
    #|    rtlgen_transl_fundef(likely, fd) == OK(tfd),
    #|  (x : Unit) => (y : Unit) => x == y, p, tp)
  ))
  let ctx = rtlgen_prog_params + rtlgen_prog + " → "
  let matched = thm("rtlgen_match_prog")
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  lemma("rtlgen_transf_program_match", rtlgen_prog_params +
    "rtlgen_transl_program(likely, p) == OK(tp) → " + rtlgen_prog, seq([
      @tactics.gen_tac, rw([thm("rtlgen_transl_program"), matched]),
      @tactics.match_accept_tac(thm("match_transform_partial_program")),
    ]))
  let unfold = rw([matched, thm("match_program")])
  for (name, rule, result) in [
    ("symbols_preserved", "genv_find_symbol_match",
      "∀ id : Positive, genv_find_symbol(genv_globalenv(tp), id) == genv_find_symbol(genv_globalenv(p), id)"),
    ("senv_preserved", "genv_senv_match",
      "senv_equiv(genv_to_senv(genv_globalenv(p)), genv_to_senv(genv_globalenv(tp)))"),
  ] {
    lemma("rtlgen_" + name, ctx + "(" + result + ")", seq([
      unfold, gens, @tactics.disch_then(h => @tactics.match_accept_tac(@drule.match_mp(thm(rule))(h))),
    ]))
  }
  for (name, lookup, ty) in [
    ("function_ptr_translated", "genv_find_funct_ptr", "Positive"),
    ("functions_translated", "genv_find_funct", "Val"),
  ] {
    lemma("rtlgen_" + name, ctx + (
      $|(∀ x : \{ty}, ∀ fd : Cminorsel_fundef, \{lookup}(genv_globalenv(p), x) == SOME(fd) →
      $|  (∃ tfd : Fundef[Rtl_function], \{lookup}(genv_globalenv(tp), x) == SOME(tfd) &&
      #|    rtlgen_transl_fundef(likely, fd) == OK(tfd)))
    ), seq([
      unfold, gens, @tactics.disch_then(h => {
        let translated = @drule.match_mp(thm(lookup + "_match"))(h)
        seq([gens, @tactics.disch_then(get =>
          @tactics.choose_then(@tactics.choose_then(facts => {
            let reduced = @equal.conv_rule(@equal.depth_conv(@equal.beta_conv), facts)
            let parts = @bool.conjuncts_rule(reduced).to_array()
            let tfd = @kernel.rand(@kernel.rand(@kernel.concl(parts[0])))
            seq([@tactics.exists_tac(tfd), @tactics.accept_tac(@bool.conj(parts[0], parts[1]))])
          }))(@drule.match_mp(translated)(get)))])
      }),
    ]))
  }
  prove_rtlgen_signature()
  lemma("rtlgen_expr_genvs_preserved", ctx +
    "rtlgen_expr_genvs(genv_globalenv(p), genv_globalenv(tp))", seq([
      gens, @tactics.disch_then(h => {
        let symbol = cminorgen_apply("rtlgen_symbols_preserved", [h])
        let senv = cminorgen_apply("rtlgen_senv_preserved", [h])
        let pointer = cminorgen_apply("rtlgen_function_ptr_translated", [h])
        seq([
          rw([thm("rtlgen_expr_genvs"), symbol, senv]), gens,
          @tactics.disch_then(lookup => @tactics.choose_then(pair => {
            let (get, translated) = @bool.conj_pair(pair)
            let eq = @simp.rewrite_rule(@list.List([
              thm("rtlgen_transl_fundef"), thm("transf_partial_fundef"), @ind_types.injectivity("res"),
            ]))(translated)
            rw([get, eq])
          })(@drule.match_mp(pointer)(lookup))),
        ])
      }),
    ]))
}
