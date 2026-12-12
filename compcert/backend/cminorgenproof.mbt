// CompCert's cfrontend/Cminorgenproof.v (v3.18), by Xavier Leroy, INRIA
// Paris-Rocquencourt. Copyright INRIA. Distributed under the INRIA
// Non-Commercial License Agreement. See LICENSE.
//
// Section parameters are explicit. sig_preserved_function exposes the
// successful stack-size check used by sig_preserved. The global environment
// lemmas specialize the shared match_program results. The companion
// files cover memory, layout, function entry, expressions, switch
// control flow, label lookup and the small-step simulation through
// cminorgen_transf_program_correct in cminorgen_program_proof.mbt.
//
// The slot predicate uses the original size for alignment and a
// nonnegative extent for bounds, so it needs no inj_offset_aligned_block'.
// Classical case analysis discharges is_reachable_from_env_dec, and
// in_blocks_of_env_iff includes in_blocks_of_env_inv. The argument
// proof works with the final environment, avoiding set_params' and
// its auxiliary lemmas. The case-list lookup invariant carries the
// fallback result and subsumes transl_lblstmt_find_label_context.

///|
fn cminorgen_apply(name : String, premises : Array[@kernel.Thm]) -> @kernel.Thm raise {
  let mut proof = thm(name)
  for premise in premises {
    proof = @drule.match_mp(proof)(premise) catch {
      e => raise Failure(name + ": " + e.to_string())
    }
  }
  proof
}

///|
/// Apply a fully instantiated curried theorem, keeping the antecedents
/// in order. This avoids rewriting implications inside quantified goals.
fn cminorgen_premises(rule : @kernel.Thm) -> @tactics.Tactic raise {
  if @basics.is_imp(@kernel.concl(rule)) {
    let (premise, _) = @basics.dest_imp(@kernel.concl(rule))
    @tactics.subgoal_then(premise, h => cminorgen_premises(@bool.mp(rule, h)))
  } else {
    @tactics.accept_tac(rule)
  }
}

///|
fn cminorgen_intros(
  count : Int,
  finish : (Array[@kernel.Thm]) -> @tactics.Tactic raise,
) -> @tactics.Tactic {
  fn loop_intro(hs : Array[@kernel.Thm]) -> @tactics.Tactic {
    @tactics.disch_then(h => {
      let facts = hs + [h]
      if facts.length() == count {
        finish(facts)
      } else {
        loop_intro(facts)
      }
    })
  }
  loop_intro([])
}

///|
fn prove_cminorgen_globalenvs() -> Unit raise {
  def("cminorgen_match_prog",
    (
      #|∀ p : Csharpminor_program, ∀ tp : Cminor_program,
      #|cminorgen_match_prog(p, tp) == match_program(linker_fundef, linker_unit,
      #|  (cu : Csharpminor_program) => (f : Csharpminor_fundef) => (tf : Cminor_fundef) =>
      #|    cminorgen_transl_fundef(f) == OK(tf),
      #|  (x : Unit) => (y : Unit) => x == y, p, tp)
    ))
  let args = "∀ p : Csharpminor_program, ∀ tp : Cminor_program, "
  let ctx = args + "cminorgen_match_prog(p, tp) → "
  let matched = thm("cminorgen_match_prog")
  lemma("cminorgen_transf_program_match",
    args + "cminorgen_transl_program(p) == OK(tp) → cminorgen_match_prog(p, tp)",
    seq([
      rw([matched, thm("cminorgen_transl_program")]),
      @tactics.match_accept_tac(thm("match_transform_partial_program")),
    ]))
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let unfold = rw([matched, thm("match_program")])
  for (name, rule, goal) in [
    ("symbols_preserved", "genv_find_symbol_match",
      "∀ s : Positive, genv_find_symbol(genv_globalenv(tp), s) == genv_find_symbol(genv_globalenv(p), s)"),
    ("senv_preserved", "genv_senv_match",
      "senv_equiv(genv_to_senv(genv_globalenv(p)), genv_to_senv(genv_globalenv(tp)))"),
  ] {
    lemma("cminorgen_" + name, ctx + "(" + goal + ")",
      seq([unfold, gens, @tactics.disch_then(h =>
        @tactics.match_accept_tac(@drule.match_mp(thm(rule))(h)))]))
  }
  for (name, lookup, arg, ty) in [
    ("function_ptr_translated", "genv_find_funct_ptr", "b", "Positive"),
    ("functions_translated", "genv_find_funct", "v", "Val"),
  ] {
    lemma("cminorgen_" + name,
      ctx + (
        $|(∀ \{arg} : \{ty}, ∀ f : Csharpminor_fundef,
        $|  \{lookup}(genv_globalenv(p), \{arg}) == SOME(f) →
        $|  (∃ tf : Cminor_fundef, \{lookup}(genv_globalenv(tp), \{arg}) == SOME(tf) &&
        $|    cminorgen_transl_fundef(f) == OK(tf)))
      ),
      seq([
        unfold, gens,
        @tactics.disch_then(h => {
          let translated = @drule.match_mp(thm(lookup + "_match"))(h)
          seq([gens, @tactics.disch_then(hf =>
            @tactics.choose_then(@tactics.choose_then(facts => {
              let facts = @equal.conv_rule(@equal.depth_conv(@equal.beta_conv), facts)
              let parts = @bool.conjuncts_rule(facts).to_array()
              let tf = @kernel.rand(@kernel.rand(@kernel.concl(parts[0])))
              seq([@tactics.exists_tac(tf), @tactics.accept_tac(@bool.conj(parts[0], parts[1]))])
            }))(@drule.match_mp(translated)(hf)))])
        }),
      ]))
  }
}

///|
fn prove_cminorgen_signatures() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let rinj = @ind_types.injectivity("res")
  let fun_args = "∀ f : Csharpminor_function, ∀ tf : Cminor_function, "
  let signature = "cminor_fn_sig(tf) == csharpminor_fn_sig(f)"
  lemma("cminorgen_sig_preserved_body",
    fun_args + "∀ ce : Cminorgen_compilenv, ∀ sz : Int, cminorgen_transl_funbody(ce, sz, f) == OK(tf) → " + signature,
    seq([
      gens, rw([thm("cminorgen_transl_funbody")]),
      @tactics.disch_then(h => @tactics.choose_then(body => {
        let eq = @simp.rewrite_rule(@list.List([rinj]))(@bool.conjunct2(body))
        rw([@equal.sym(eq), thm("cminor_fn_sig")])
      })(@drule.match_mp(thm("bind_inversion"))(h))),
    ]))
  lemma("cminorgen_sig_preserved_function",
    fun_args + "cminorgen_transl_function(f) == OK(tf) → " + signature,
    seq([
      gens, rw([thm("cminorgen_transl_function")]), @class.cond_cases_tac,
      @simp.asm_rewrite_tac(@list.List([@ind_types.distinctness("res")])),
      @tactics.disch_then(h =>
        @tactics.accept_tac(@drule.match_mp(thm("cminorgen_sig_preserved_body"))(h))),
    ]))
  let defs = [thm("cminorgen_transl_fundef"), thm("transf_partial_fundef")]
  let fields = [thm("cminor_funsig"), thm("csharpminor_funsig")]
  lemma("cminorgen_sig_preserved",
    (
      #|∀ f : Csharpminor_fundef, ∀ tf : Cminor_fundef, cminorgen_transl_fundef(f) == OK(tf) →
      #|  cminor_funsig(tf) == csharpminor_funsig(f)
    ),
    seq([
      gens,
      @tactics.thenl(cases_on("f", "Csharpminor_fundef", "fundef"), @list.List([
        seq([
          rw(defs),
          @tactics.disch_then(h => @tactics.choose_then(found => {
            let (translated, eq) = @bool.conj_pair(found)
            let result = @simp.rewrite_rule(@list.List([rinj]))(eq)
            let sig_eq = @drule.match_mp(thm("cminorgen_sig_preserved_function"))(translated)
            rw([@equal.sym(result), sig_eq] + fields)
          })(@drule.match_mp(thm("bind_inversion"))(h))),
        ]),
        seq([
          rw(defs + [rinj]), @tactics.disch_then(h => rw([@equal.sym(h)] + fields)),
        ]),
      ])),
    ]))
}
