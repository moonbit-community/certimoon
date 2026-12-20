// CompCert v3.18, backend/Allocproof.v, inversion on transf_function.
// See allocation.mbt for the license. The entry predicate groups the
// move and parameter witnesses from transf_function_spec_intro.

///|
fn define_allocation_function_spec() -> Unit raise {
  let functions = "∀ f : Rtl_function, ∀ tf : Ltl_function, "
  let entry = "rtl_fn_entrypoint(f)"
  def("allocation_entry_spec", functions + (
    $|∀ env : \{cmty_te}, ∀ e1 : Allocation_eqs, allocation_entry_spec(f, tf, env, e1) ==
    #|  (∃ mv : Allocation_moves, ∃ k : Ltl_bblock, ∃ e2 : Allocation_eqs,
    #|    ptree_get(ltl_fn_entrypoint(tf), ltl_fn_code(tf)) ==
    $|      SOME(allocation_expand_moves(mv, CONS(Lbranch(\{entry}), k))) &&
    #|    allocation_wf_moves(mv) && allocation_track_moves(env, mv, e1) == SOME(e2) &&
    #|    allocation_compat_entry(rtl_fn_params(f), loc_parameters(ltl_fn_sig(tf)), e2) &&
    #|    allocation_can_undef(destroyed_at_function_entry, e2) &&
    #|    rtl_fn_stacksize(f) == ltl_fn_stacksize(tf) && rtl_fn_sig(f) == ltl_fn_sig(tf))
  ))
  def("allocation_transf_function_spec", functions + (
    #|allocation_transf_function_spec(f, tf) ==
    $|  (∃ env : \{cmty_te}, ∃ an : \{allocation_map_ty}, ∃ e1 : Allocation_eqs,
    #|    rtltyping_wt_function(f, env) &&
    #|    allocation_analyze(f, env, allocation_pair_codes(f, tf)) == SOME(an) &&
    $|    allocation_transfer(f, env, allocation_pair_codes(f, tf), \{entry}, pmap_get(\{entry}, an)) == OK(e1) &&
    #|    allocation_entry_spec(f, tf, env, e1))
  ))
}

///|
// At each option-valued check, NONE contradicts successful validation.
// Keep the equation and witness for the SOME branch.
fn allocation_option_cases(
  value : @kernel.Term,
  success : (@kernel.Thm, @kernel.Term) -> @tactics.Tactic raise,
) -> @tactics.Tactic raise {
  @tactics.struct_cases_then(eq => {
    let result = @equal.rhs(@kernel.concl(eq))
    if @kernel.is_comb(result) {
      success(eq, @kernel.rand(result))
    } else {
      rw([eq, @ind_types.distinctness("option"), @ind_types.distinctness("res")])
    }
  })(@bool.ispec(value, @ind_types.cases("option")))
}

///|
fn prove_allocation_validator() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let functions = "∀ f : Rtl_function, ∀ tf : Ltl_function, "
  let ctx = functions + "∀ env : \{cmty_te}, "
  let env = "(env : \{cmty_te})"
  let entry = "rtl_fn_entrypoint(f)"
  let paired = tm("allocation_pair_entrypoints((f : Rtl_function), (tf : Ltl_function))")
  lemma("allocation_check_entrypoints_aux_sound", ctx + (
    #|∀ e1 : Allocation_eqs, ∀ u : Unit,
    #|allocation_check_entrypoints_aux(f, tf, env, e1) == SOME(u) → allocation_entry_spec(f, tf, env, e1)
  ), seq([
    gens, rw([thm("allocation_check_entrypoints_aux"), thm("allocation_entry_spec")]),
    allocation_option_cases(paired, (pair, mv) => {
      let (wf, block) = @bool.conj_pair(@drule.match_mp(thm("allocation_pair_entrypoints_sound"))(pair))
      let track = @kernel.mk_comb(@kernel.mk_comb(tm("allocation_track_moves(\{env})"), mv), tm("(e1 : Allocation_eqs)"))
      seq([
        rw([pair]), allocation_option_cases(track, (run, e2) => seq([
          rw([run]), @class.cond_cases_tac, rw([@ind_types.distinctness("option")]),
          @tactics.disch_tac, @tactics.exists_tac(mv),
          @tactics.x_choose_then(tm("(k : Ltl_bblock)"))(at => seq([
            @tactics.exists_tac(tm("(k : Ltl_bblock)")),
            @tactics.exists_tac(e2), rw([at, wf, run]), op_meson([]),
          ]))(block),
        ])),
      ])
    }),
  ]))
  lemma("allocation_check_entrypoints_sound", ctx + (
    $|∀ shapes : Ptree_tree[Allocation_block_shape], ∀ an : \{allocation_map_ty}, ∀ u : Unit,
    #|allocation_check_entrypoints(f, tf, env, shapes, an) == OK(u) →
    $|  (∃ e1 : Allocation_eqs, allocation_transfer(f, env, shapes, \{entry}, pmap_get(\{entry}, an)) == OK(e1) &&
    #|    allocation_entry_spec(f, tf, env, e1))
  ), seq([
    gens, rw([thm("allocation_check_entrypoints")]),
    @tactics.disch_then(h => cminorgen_binds(1, h, (steps, outcome) => {
      let transfer = steps[0]
      let e1 = @kernel.rand(@equal.rhs(@kernel.concl(transfer)))
      let aux = @kernel.mk_comb(tm("allocation_check_entrypoints_aux((f : Rtl_function), (tf : Ltl_function), \{env})"), e1)
      seq([
        @tactics.exists_tac(e1), rw([transfer]), @tactics.mp_tac(outcome),
        allocation_option_cases(aux, (ok, _) => rw([ok, @drule.match_mp(thm("allocation_check_entrypoints_aux_sound"))(ok)])),
      ])
    })),
  ]))
  let analyze = tm("allocation_analyze((f : Rtl_function), \{env}, allocation_pair_codes(f, (tf : Ltl_function)))")
  lemma("allocation_check_function_sound", ctx + (
    #|∀ u : Unit, rtltyping_wt_function(f, env) → allocation_check_function(f, tf, env) == OK(u) →
    #|  allocation_transf_function_spec(f, tf)
  ), seq([
    gens, rw([thm("allocation_check_function"), thm("allocation_transf_function_spec")]),
    @tactics.disch_then(wt => allocation_option_cases(analyze, (solution, an) => seq([
      rw([solution]), @tactics.disch_then(check => seq([
        @tactics.exists_tac(tm(env)), @tactics.exists_tac(an), rw([wt, solution]),
        @tactics.accept_tac(@drule.match_mp(thm("allocation_check_entrypoints_sound"))(check)),
      ])),
    ]))),
  ]))
  lemma("allocation_transf_function_inv", "∀ regalloc : \{allocation_regalloc_ty}, " + functions + (
    #|allocation_transf_function(regalloc, f) == OK(tf) → allocation_transf_function_spec(f, tf)
  ), seq([
    gens, rw([thm("allocation_transf_function")]),
    @tactics.disch_then(h => cminorgen_binds(3, h, (steps, outcome) => {
      let typed = @drule.match_mp(thm("rtltyping_type_function_correct"))(steps[0])
      let spec = cminorgen_apply("allocation_check_function_sound", [typed, steps[2]])
      let returned = @simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))(outcome)
      rw([@equal.sym(returned), spec])
    })),
  ]))
  let node = tm("ptree_get((pc : Positive), allocation_pair_codes((f : Rtl_function), (tf : Ltl_function)))")
  let after = tm("(opte : Res[Allocation_eqs])")
  lemma("allocation_invert_code", ctx + (
    #|∀ pc : Positive, ∀ i : Rtl_instruction, ∀ opte : Res[Allocation_eqs], ∀ e : Allocation_eqs,
    #|rtltyping_wt_function(f, env) →
    #|ptree_get(pc, rtl_fn_code(f)) == SOME(i) →
    #|allocation_transfer(f, env, allocation_pair_codes(f, tf), pc, opte) == OK(e) →
    #|  (∃ eafter : Allocation_eqs, ∃ sh : Allocation_block_shape, ∃ bb : Ltl_bblock,
    #|    opte == OK(eafter) &&
    #|    ptree_get(pc, allocation_pair_codes(f, tf)) == SOME(sh) &&
    #|    ptree_get(pc, ltl_fn_code(tf)) == SOME(bb) &&
    #|    allocation_expand_block_shape(sh, i, bb) &&
    #|    allocation_transfer_aux(f, env, sh, eafter) == SOME(e) &&
    #|    rtltyping_wt_instr(f, env, i))
  ), seq([
    gens, @tactics.disch_then(wt => @tactics.disch_then(at => {
      let typed = cminorgen_apply("rtltyping_wt_instr_at", [wt, at])
      @tactics.struct_cases_then(step => {
        let result = @equal.rhs(@kernel.concl(step))
        let simplify = rw([step, thm("allocation_transfer"), @ind_types.distinctness("res")])
        if @kernel.dest_const(@kernel.rator(result)).0 == "Error" {
          simplify
        } else {
          let eafter = @kernel.rand(result)
          seq([
            simplify, allocation_option_cases(node, (pair, sh) => {
              let matched = cminorgen_apply("allocation_matching_instr_block", [pair, at])
              let aux = @kernel.mk_comb(@kernel.mk_comb(tm("allocation_transfer_aux((f : Rtl_function), \{env})"), sh), eafter)
              seq([
                rw([pair]), allocation_option_cases(aux, (run, _) => seq([
                  rw([run, @ind_types.injectivity("res")]), @tactics.disch_then(eq => seq([
                    @tactics.exists_tac(eafter), @tactics.exists_tac(sh),
                    rw([run, pair, typed, eq]), @tactics.accept_tac(matched),
                  ])),
                ])),
              ])
            }),
          ])
        }
      })(@bool.ispec(after, @ind_types.cases("res")))
    })),
  ]))
}
