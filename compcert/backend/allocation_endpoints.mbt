// CompCert v3.18, backend/Allocproof.v, initial_states_simulation and
// final_states_simulation. See allocation.mbt for the license.
// The empty stack only constrains the return type. loc_result_exten
// identifies the result location for any such signature with main's.

///|
fn prove_allocation_endpoints() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let call = @bool.conjuncts_rule(thm("allocation_match_states_rules")).to_array()[1]
  let stop = @tactics.prove(tm((
    $|∀ ra : \{allocation_regalloc_ty}, ∀ tge : Ltl_genv,
    #|allocation_match_stackframes(ra, tge, NIL, NIL, signature_main)
  )), seq([
    gens, @tactics.match_mp_tac(thm("allocation_match_stackframes_nil")),
    rw([thm("signature_main"), thm("sig_res")]),
  ]))
  lemma("allocation_initial_states_simulation", allocation_context + (
    #|(∀ s : Rtl_state, rtl_initial_state(p, s) →
    #|  (∃ ts : Ltl_state, ltl_initial_state(tp, ts) && allocation_match_states(ra, genv_globalenv(tp), s, ts)))
  ), seq([
    gens, @tactics.disch_then(h => {
      let get = (name : String) => @drule.match_mp(thm("allocation_" + name))(h)
      seq([
        rw([thm("rtl_initial_state_cases")]), strip, subst_vars(),
        cshmgen_apply_facts(get("function_ptr_translated"), 1, @tactics.strip_assume_tac),
        cshmgen_apply_facts(get("init_mem_preserved"), 1, fact => @tactics.assume_tac(fact)),
        cshmgen_apply_facts(get("sig_function_translated"), 1, fact => @tactics.assume_tac(fact)),
        @tactics.exists_tac(tm("Ltl_Callstate(NIL, (tf : Ltl_fundef), locmap_init(Vundef), (m0 : Mem))")),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([
            @tactics.match_mp_tac(thm("ltl_initial_state_rules")),
            @tactics.exists_tac(tm("(b : Positive)")),
            kildall_asm_rw([get("symbols_preserved"), get("main_preserved")]),
          ]),
          seq([
            @tactics.match_mp_tac(call),
            kildall_asm_rw([stop, thm("loc_arguments_main"), @lists.thm("MAP"), thm("val_lessdef_list_nil"),
              thm("ltl_parent_locset"), thm("agree_callee_save"), thm("mem_extends_refl")]),
            rw([thm("signature_main"), thm("proj_sig_args"), thm("sig_args"),
              @lists.thm("MAP"), thm("val_has_type_list")]),
          ]),
        ])),
      ])
    }),
  ]))
  let integer = @tactics.prove(tm("∀ n : Word[32], ∀ v : Val, val_lessdef(Vint(n), v) == (v == Vint(n))"),
    rw([thm("val_lessdef_cases"), @ind_types.distinctness("val"), @equal.gsym(@ind_types.distinctness("val"))]))
  let result = @tactics.prove(tm((
    #|∀ sg : Signature, sig_res(sg) == Xint → loc_result(sg) == loc_result(signature_main)
  )), seq([strip, @tactics.match_mp_tac(thm("loc_result_exten")),
    kildall_asm_rw([thm("sig_res"), thm("signature_main")])]))
  lemma("allocation_final_states_simulation", allocation_context + (
    #|(∀ s : Rtl_state, ∀ ts : Ltl_state, ∀ r : Word[32],
    #|  allocation_match_states(ra, genv_globalenv(tp), s, ts) → rtl_final_state(s, r) → ltl_final_state(ts, r))
  ), seq([
    strip, cminorgen_invert("rtl_final_state", []),
    cminorgen_invert("allocation_match_states", [
      @ind_types.distinctness("rtl_state"), @ind_types.injectivity("rtl_state"),
    ]),
    cminorgen_invert("allocation_match_stackframes", [@ind_types.distinctness("list")]),
    @tactics.match_mp_tac(thm("ltl_final_state_rules")),
    cshmgen_apply_facts(result, 1, eq =>
      seq([@tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([integer, eq]))), kildall_asm_rw([])])),
  ]))
}
