// CompCert v3.18, Cminorgenproof.v, initial and final states.
// See cminorgen.mbt for the license.

///|
fn prove_cminorgen_initial_states() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (rules : Array[@kernel.Thm]) => @decl.asm_rewrite_tac(@list.List(rules))
  let ctx = "∀ p : Csharpminor_program, ∀ tp : Cminor_program, cminorgen_match_prog(p, tp) → "
  let states = @bool.conjuncts_rule(thm("cminorgen_match_states_rules")).to_array()
  let stop = @bool.conjunct1(thm("cminorgen_match_cont_rules"))
  let init = thm("csharpminor_initial_state_cases")
  let hi = "mem_nextblock((m0 : Mem))"
  lemma("cminorgen_transl_initial_states",
    ctx + (
      #|(∀ s : Csharpminor_state, csharpminor_initial_state(p, s) →
      #| (∃ r : Cminor_state, cminor_initial_state(tp, r) && cminorgen_match_states(genv_globalenv(p), s, r)))
    ),
    seq([
      gens, @tactics.disch_then(h => {
        let full = @decl.rewrite_rule(@list.List([thm("cminorgen_match_prog"), thm("match_program")]))(h)
        let main = cminorgen_apply("match_program_gen_main", [full])
        let memory = cminorgen_apply("genv_init_mem_match", [full])
        let symbol = cminorgen_apply("cminorgen_symbols_preserved", [h])
        let translated = cminorgen_apply("cminorgen_function_ptr_translated", [h])
        seq([
          rw([init]), strip, subst_vars(),
          cshmgen_apply_facts(translated, 1, h => @tactics.strip_assume_tac(h)),
          cshmgen_apply_facts(memory, 1, h => @tactics.assume_tac(h)),
          cshmgen_apply_facts(thm("cminorgen_sig_preserved"), 1, h => @tactics.assume_tac(h)),
          @tactics.exists_tac(tm("Cminor_Callstate((tf : Cminor_fundef), NIL, Cminor_Kstop, (m0 : Mem))")),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            seq([
              @decl.match_mp_tac(thm("cminor_initial_state_rules")), @tactics.exists_tac(tm("(b : Positive)")),
              asm_rw([symbol, main]),
            ]),
            seq([
              @decl.match_mp_tac(states[2]), @tactics.exists_tac(tm("mem_flat_inj(\{hi})")),
              @tactics.exists_tac(tm("(ptree_empty : Cminorgen_compilenv)")),
              @tactics.exists_tac(tm("(NIL : Cminorgen_callstack)")),
              asm_rw([stop, thm("csharpminor_is_call_cont"), thm("val_inject_list_nil")]),
              @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv)), rw([]),
              @tactics.thenl(@tactics.conj_tac, @list.List([
                cshmgen_apply_facts(thm("genv_initmem_inject"), 1, h => @tactics.accept_tac(h)),
                seq([
                  rw([thm("cminorgen_match_callstack")]), @tactics.exists_tac(tm(hi)), rw([thm("Ple_refl")]),
                  @decl.match_mp_tac(thm("cminorgen_match_globalenvs_init")), asm_rw([]),
                ]),
              ])),
            ]),
          ])),
        ])
      }),
    ]))
}

///|
fn prove_cminorgen_final_states() -> Unit raise {
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let constructors = [
    @ind_types.distinctness("csharpminor_state"), @ind_types.injectivity("csharpminor_state"),
    @ind_types.distinctness("csharpminor_cont"), @ind_types.injectivity("csharpminor_cont"),
    @ind_types.distinctness("list"),
  ]
  let invert = (name : String) => @tactics.first_x_assum(h => {
    let (head, _) = @basics.strip_comb(@kernel.concl(h))
    guard head is Const(id, _) && name == id else { raise Failure("expected " + name) }
    seq([
      @tactics.mp_tac(@decl.once_rewrite_rule(@list.List([thm(name + "_cases")]))(h)),
      rw(constructors), strip, subst_vars(),
    ])
  })
  lemma("cminorgen_transl_final_states", (
    #|∀ ge : Csharpminor_genv, ∀ s : Csharpminor_state, ∀ r : Cminor_state, ∀ n : Word[32],
    #|cminorgen_match_states(ge, s, r) → csharpminor_final_state(s, n) → cminor_final_state(r, n)
  ), seq([
    strip, invert("csharpminor_final_state"), invert("cminorgen_match_states"), invert("cminorgen_match_cont"),
    @tactics.rule_assum_tac(@decl.rewrite_rule(@list.List([thm("val_inject_int_l")]))), subst_vars(),
    stage("final", @decl.match_accept_tac(thm("cminor_final_state_rules"))),
  ]))
}
