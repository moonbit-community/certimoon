// CompCert v3.18, backend/Stackingproof.v. See stacking.mbt for the license.
// The initial stack owns no bytes. The flat injection fixes all allocated
// globals, including the block for main. On return, R10 holds its exit code.
// wt_prog uses the equivalent predicate lineartyping_wt_program. The final
// state argument is independent of how the two environments were built.

///|
fn stacking_initial_memory() -> @kernel.Thm raise {
  let tm = @common.tm
  let j = "mem_flat_inj(mem_nextblock(m))"
  @tactics.prove(tm((
    #|∀ p : Linear_program, ∀ m : Mem, genv_init_mem(p) == SOME(m) →
    $|m_pred(sepconj(minjection(\{j}, m), globalenv_inject(genv_globalenv(p), \{j})), m)
  )), seq([
    @tactics.gen_tac, @tactics.gen_tac, @tactics.disch_then(init => {
      let valid = @simp.rewrite_rule(@list.List([thm("mem_valid_block")]))
      let globals = ["genv_find_symbol_not_fresh", "genv_find_funct_ptr_not_fresh",
        "genv_find_var_info_not_fresh"].map(name => valid(cminorgen_apply(name, [init])))
      seq([
        rw([thm("sepconj_pred"), thm("minjection_pred"), thm("globalenv_inject_pred"),
          thm("disjoint_footprint"), thm("globalenv_inject_footprint"), cminorgen_apply("genv_initmem_inject", [init])]),
        @tactics.exists_tac(tm("mem_nextblock((m : Mem))")),
        rw([thm("globalenv_preserved"), thm("mem_flat_inj_some"), thm("Ple_refl")]), op_meson(globals),
      ])
    }),
  ]))
}

///|
fn prove_stacking_endpoints() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let call = @bool.conjuncts_rule(thm("stacking_match_states_rules")).unsafe_nth(1)
  let program = [thm("stacking_match_prog"), thm("match_program")]
  let initial = stacking_initial_memory()
  let empty = @tactics.prove(tm((
    $|∀ tge : Mach_genv, ∀ j : \{op_injection_type}, stacking_match_stacks(tge, j, NIL, NIL, signature_main)
  )), seq([
    gens, @tactics.match_mp_tac(thm("stacking_match_stacks_empty")),
    rw([thm("tailcall_possible"), thm("loc_arguments_main"), thm("regs_of_rpairs"), @lists.thm("MEM")]),
  ]))
  lemma("stacking_transf_initial_states", stacking_context + (
    #|(∀ s1 : Linear_state, linear_initial_state(p, s1) →
    #|  (∃ s2 : Mach_state, mach_initial_state(tp, s2) &&
    #|    stacking_match_states(genv_globalenv(p), genv_globalenv(tp), s1, s2)))
  ), seq([
    gens, @tactics.disch_then(h => {
      let matched = @simp.rewrite_rule(@list.List(program))(h)
      let main = cminorgen_apply("match_program_gen_main", [matched])
      let symbols = cminorgen_apply("stacking_symbols_preserved", [h])
      let memory = cminorgen_apply("genv_init_mem_match", [matched])
      let pointers = cminorgen_apply("stacking_function_ptr_translated", [h])
      seq([
        rw([thm("linear_initial_state_cases")]), strip, subst_vars(),
        cshmgen_apply_facts(pointers, 1, @tactics.strip_assume_tac),
        cshmgen_apply_facts(memory, 1, h => @tactics.assume_tac(h)),
        @tactics.exists_tac(tm("Mach_Callstate(NIL, (b : Positive), emap_init(Vundef), (m0 : Mem))")),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([@tactics.match_mp_tac(thm("mach_initial_state_rules")), kildall_asm_rw([main, symbols])]),
          seq([
            @tactics.match_mp_tac(call), @tactics.exists_tac(tm("mem_flat_inj(mem_nextblock((m0 : Mem)))")),
            @tactics.exists_tac(tm("(tf : Mach_fundef)")),
            kildall_asm_rw([empty, thm("stacking_agree_regs"), thm("locmap_init"), thm("val_inject_undef_l"),
              thm("stacking_stack_contents_nil"), thm("sep_pure")]),
            cshmgen_apply_facts(initial, 1, h => @tactics.accept_tac(h)),
          ]),
        ])),
      ])
    }),
  ]))
  let output = @tactics.prove(tm("loc_result(signature_main) == One(R10)"),
    rw(["signature_main", "loc_result", "proj_sig_res", "sig_res", "proj_xtype"].map(thm)))
  lemma("stacking_transf_final_states", (
    #|∀ ge : Linear_genv, ∀ tge : Mach_genv, ∀ s1 : Linear_state, ∀ s2 : Mach_state, ∀ r : Word[32],
    #|stacking_match_states(ge, tge, s1, s2) → linear_final_state(s1, r) → mach_final_state(s2, r)
  ), seq([
    strip, cminorgen_invert("linear_final_state", [output, thm("map_rpair"), thm("locmap_getpair")]),
    cminorgen_invert("stacking_match_states", tailcall_constructor_rules(["linear_state"])),
    cminorgen_invert("stacking_match_stacks", [@ind_types.distinctness("list")]),
    @tactics.match_mp_tac(thm("mach_final_state_rules")), @tactics.exists_tac(tm("R10")), rw([output]),
    tailcall_assume_head("stacking_agree_regs", h => seq([
      @tactics.mp_tac(@bool.spec(tm("R10"), cminorgen_apply("stacking_agree_reg", [h]))),
      kildall_asm_rw([thm("val_inject_int_l")]),
    ])),
  ]))
  // Source definitions can be shadowed. Recover each function's own
  // translation from the matched lists, independently of symbol lookup.
  let typed = @tactics.prove(tm((
    #|∀ fd : Linear_fundef, ∀ tfd : Mach_fundef,
    #|stacking_transf_fundef(fd) == OK(tfd) → lineartyping_wt_fundef(fd)
  )), seq([
    gens, cases_on("fd", "Linear_fundef", "fundef"),
    rw([thm("stacking_transf_fundef"), thm("transf_partial_fundef"), thm("lineartyping_wt_fundef")]),
    @tactics.disch_then(h => cminorgen_binds(1, h, (xs, _) =>
      @tactics.accept_tac(cminorgen_apply("stacking_transf_function_well_typed", [xs[0]])))),
  ]))
  let in_left = @tactics.prove(tm((
    #|∀ r : (A, B) -> Bool, ∀ l : List[A], ∀ l' : List[B], list_forall2(r, l, l') →
    #|  (∀ x : A, MEM(x, l) → (∃ y : B, MEM(y, l') && r(x, y)))
  )), seq([@tactics.match_mp_tac(thm("list_forall2_induct")), rw([@lists.thm("MEM")]), op_meson([])]))
  lemma("stacking_wt_prog", stacking_context + "lineartyping_wt_program(p)", seq([
    gens, rw(program + [thm("match_program_gen"), thm("lineartyping_wt_program")]),
    @tactics.disch_then(h => {
      let left = @drule.match_mp(in_left)(@bool.conjunct1(h))
      seq([gens, @tactics.disch_then(mem => {
        let pair = @simp.rewrite_rule(@list.List([
          thm("match_ident_globdef"), @pair.thm("SND"), thm("match_globdef_fun_l"),
        ]))(@drule.match_mp(left)(mem))
        seq([@tactics.strip_assume_tac(pair), op_meson([typed])])
      })])
    }),
  ]))
}
