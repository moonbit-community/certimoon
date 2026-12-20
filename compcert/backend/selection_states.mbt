// CompCert v3.18, Selectionproof.v, matching states and the endpoints
// of the simulation. See selection.mbt for the license. In addition to
// the three ordinary forms, an inlined external call and its return
// each have their own case. As for selection_match_cont, the native RV64
// rules do not need the split-long helper record in the current frame.

///|
let selection_states : String = "selection_match_states(\{selection_call_args}, "

///|
fn define_selection_match_states() -> Unit raise {
  let ctx = selection_call_params
  let args = "\{selection_flags}, prog_defmap(src)"
  let body = "\{args}, cminortyping_known_id(f), env"
  let link = "linkorder_program(linker_fundef, linker_unit, src, p)"
  let state = selection_states
  let frame = ctx + (
    $|∀ src : Cminor_program, ∀ env : \{cmty_te}, ∀ f : Cminor_function, ∀ tf : Cminorsel_function,
    #|∀ k : Cminor_cont, ∀ tk : Cminorsel_cont, ∀ sp : Val, ∀ e : Cminor_env, ∀ te : Cminor_env,
    #|∀ m : Mem, ∀ tm1 : Mem,
  )
  let matched = (
    $|\{link} && selection_sel_function(\{args}, f) == OK(tf) && cminortyping_type_function(f) == OK(env) &&
    $|selection_match_cont(\{body}, p, k, tk) &&
  )
  let suspended = ctx + "∀ k : Cminor_cont, ∀ tk : Cminorsel_cont, ∀ m : Mem, ∀ tm1 : Mem, "
  let caller = "selection_match_call_cont(\{selection_call_args}, k, tk)"
  let callee = "Cminor_Kcall(dst, f, sp, e, k)"
  let related = "selection_env_lessdef(e, te) && mem_extends(m, tm1)"
  relation("selection_match_states",
    "((Positive) -> Bool, Bool, \{selection_if_heuristic}, \{selection_switch_compiler}, " +
    "Cminor_program, Cminor_state, Cminorsel_state) -> Bool", [
      frame + (
        #|∀ s : Cminor_stmt, ∀ kont : Cminorsel_stmt, ∀ ts : Cminorsel_stmt,
        $|\{matched} selection_sel_stmt(\{body}, s, kont) == OK(ts) && \{related} →
        $|\{state}Cminor_State(f, s, k, sp, e, m), CminorSel_State(tf, ts, tk, sp, te, tm1))
      ),
      suspended + (
        #|∀ src : Cminor_program, ∀ fd : Cminor_fundef, ∀ tfd : Cminorsel_fundef,
        #|∀ vl : List[Val], ∀ tvl : List[Val],
        $|\{link} && selection_match_fundef(\{selection_flags}, src, fd, tfd) &&
        $|\{caller} && val_lessdef_list(vl, tvl) && mem_extends(m, tm1) →
        $|\{state}Cminor_Callstate(fd, vl, k, m), CminorSel_Callstate(tfd, tvl, tk, tm1))
      ),
      suspended + (
        $|∀ v : Val, ∀ tv : Val, \{caller} && val_lessdef(v, tv) && mem_extends(m, tm1) →
        $|\{state}Cminor_Returnstate(v, k, m), CminorSel_Returnstate(tv, tk, tm1))
      ),
      frame + (
        #|∀ ef : External_function, ∀ vl : List[Val], ∀ dst : Option[Positive], ∀ al : List[Cminor_expr],
        $|\{matched} cminor_eval_exprlist(genv_globalenv(p), sp, e, m, al, vl) && \{related} →
        $|\{state}Cminor_Callstate(External(ef), vl, \{callee}, m),
        #|  CminorSel_State(tf, selection_sel_builtin(reloc, size, dst, ef, al), tk, sp, te, tm1))
      ),
      frame + (
        #|∀ dst : Option[Positive], ∀ v : Val, ∀ tv : Val,
        $|\{matched} val_lessdef(v, tv) && selection_env_lessdef(cminor_set_optvar(dst, v, e), te) && mem_extends(m, tm1) →
        $|\{state}Cminor_Returnstate(v, \{callee}, m), CminorSel_State(tf, CminorSel_Sskip, tk, sp, te, tm1))
      ),
    ])
}

///|
fn prove_selection_endpoints() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let state = selection_states
  let states = @bool.conjuncts_rule(thm("selection_match_states_rules")).to_array()
  let stop = @bool.conjunct1(thm("selection_match_call_cont_rules"))
  lemma("selection_sel_initial_states", selection_prog_params + selection_prog + (
    #| → (∀ s : Cminor_state, cminor_initial_state(p, s) →
    $|   (∃ ts : Cminorsel_state, cminorsel_initial_state(tp, ts) && \{state}s, ts)))
  ), seq([
    gens, @tactics.disch_then(h => {
      let full = @simp.rewrite_rule(@list.List([thm("selection_match_prog"), thm("match_program")]))(h)
      let main = cminorgen_apply("match_program_gen_main", [full])
      let memory = cminorgen_apply("genv_init_mem_match", [full])
      let symbol = cminorgen_apply("selection_symbols_preserved", [h])
      let translated = cminorgen_apply("selection_function_ptr_translated", [h])
      seq([
        rw([thm("cminor_initial_state_cases")]), strip, subst_vars(),
        cshmgen_apply_facts(translated, 1, @tactics.strip_assume_tac),
        cshmgen_apply_facts(memory, 1, fact => @tactics.assume_tac(fact)),
        cshmgen_apply_facts(thm("selection_match_fundef_sig"), 1, fact => @tactics.assume_tac(fact)),
        @tactics.exists_tac(tm("CminorSel_Callstate((tfd : Cminorsel_fundef), NIL, CminorSel_Kstop, (m0 : Mem))")),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([
            @tactics.match_mp_tac(thm("cminorsel_initial_state_rules")),
            @tactics.exists_tac(tm("(b : Positive)")), @simp.asm_rewrite_tac(@list.List([symbol, main])),
          ]),
          seq([
            @tactics.match_mp_tac(states[1]), @tactics.exists_tac(tm("(src : Cminor_program)")),
            @simp.asm_rewrite_tac(@list.List([stop, thm("val_lessdef_list_rules"), thm("mem_extends_refl")])),
          ]),
        ])),
      ])
    }),
  ]))
  let integer = @tactics.prove(tm("∀ n : Word[32], ∀ v : Val, val_lessdef(Vint(n), v) == (v == Vint(n))"),
    rw([thm("val_lessdef_cases"), @ind_types.distinctness("val"), @equal.gsym(@ind_types.distinctness("val"))]))
  let constructors = [
    @ind_types.distinctness("cminor_state"), @ind_types.injectivity("cminor_state"),
    @ind_types.distinctness("cminor_cont"), @ind_types.injectivity("cminor_cont"),
  ]
  lemma("selection_sel_final_states", selection_call_params + (
    #|∀ s : Cminor_state, ∀ ts : Cminorsel_state, ∀ n : Word[32],
    $|\{state}s, ts) → cminor_final_state(s, n) → cminorsel_final_state(ts, n)
  ), seq([
    gens, @tactics.disch_then(h => seq([
      rw([thm("cminor_final_state_cases")]), @tactics.strip_tac, @tactics.mp_tac(h),
      @simp.asm_rewrite_tac(@list.List(constructors + [thm("selection_match_states_cases"),
        thm("selection_match_call_cont_cases")])),
      strip, subst_vars(),
      @tactics.pop_assum_list(hs => seq(hs.to_array().map(@tactics.mp_tac))),
      rw(constructors + [integer]), strip, subst_vars(),
      @tactics.match_accept_tac(thm("cminorsel_final_state_rules")),
    ])),
  ]))
}
