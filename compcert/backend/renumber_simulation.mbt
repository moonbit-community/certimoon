// CompCert's backend/Renumberproof.v, step_simulation. The state and
// frame maps below give the witnesses constructed by the Coq proof.
// The HOL helpers map_frame, valid_frame, map_state, valid_state,
// frame_map, stack_map, state_map and step_image give their
// characterizations and the simulation step for the canonical witness.

///|
fn define_renumber_state_map() -> Unit raise {
  def(
    "renumber_map_frame", "(renumber_map_frame : (Rtl_stackframe) -> Rtl_stackframe)(Stackframe(res, f, sp, pc, rs)) == Stackframe(res, renumber_transf_function(f), sp, renumber_renum_pc(renumber_pnum(f), pc), rs)",
  )
  def(
    "renumber_valid_frame", "renumber_valid_frame(Stackframe(res, f, sp, pc, rs)) == renumber_reach(f, pc)",
  )
  def(
    "renumber_map_state",
    (
      #|renumber_map_state(State(s, f, sp, pc, rs, m)) == State(MAP(renumber_map_frame, s), renumber_transf_function(f), sp, renumber_renum_pc(renumber_pnum(f), pc), rs, m) &&
      #|renumber_map_state(Callstate(s, fd, args, m)) == Callstate(MAP(renumber_map_frame, s), renumber_transf_fundef(fd), args, m) &&
      #|renumber_map_state(Returnstate(s, v, m)) == Returnstate(MAP(renumber_map_frame, s), v, m)
    ),
  )
  def(
    "renumber_valid_state",
    (
      #|renumber_valid_state(State(s, f, sp, pc, rs, m)) == (ALL(renumber_valid_frame, s) && renumber_reach(f, pc)) &&
      #|renumber_valid_state(Callstate(s, fd, args, m)) == ALL(renumber_valid_frame, s) &&
      #|renumber_valid_state(Returnstate(s, v, m)) == ALL(renumber_valid_frame, s)
    ),
  )
}

///|
fn prove_renumber_state_map() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let meson = (facts : Array[@kernel.Thm]) => {
    @meson.asm_meson_tac(@list.List(facts))
  }
  let asm_rw = (facts : Array[@kernel.Thm]) => {
    @simp.asm_rewrite_tac(@list.List(facts))
  }
  lemma(
    "renumber_frame_map",
    "∀ sf : Rtl_stackframe, ∀ tf : Rtl_stackframe, renumber_match_frames(sf, tf) == (renumber_valid_frame(sf) && tf == renumber_map_frame(sf))",
    seq([
      gens,
      cases_on("sf", "Rtl_stackframe", "rtl_stackframe"),
      rw([
        thm("renumber_match_frames_cases"),
        thm("renumber_valid_frame"),
        thm("renumber_map_frame"),
        @ind_types.injectivity("rtl_stackframe"),
      ]),
      meson([]),
    ]),
  )
  lemma(
    "renumber_stack_map",
    "∀ stk : List[Rtl_stackframe], ∀ tst : List[Rtl_stackframe], list_forall2(renumber_match_frames, stk, tst) == (ALL(renumber_valid_frame, stk) && tst == MAP(renumber_map_frame, stk))",
    seq([
      @lists.list_induct_tac,
      asm_rw([
        thm("list_forall2_nil_l"),
        thm("list_forall2_cons_l"),
        thm("renumber_frame_map"),
        @lists.thm("MAP"),
        @lists.thm("ALL"),
      ]),
      meson([]),
    ]),
  )
  lemma(
    "renumber_state_map",
    "∀ s : Rtl_state, ∀ ts : Rtl_state, renumber_match_states(s, ts) == (renumber_valid_state(s) && ts == renumber_map_state(s))",
    seq([
      gens,
      cases_on("s", "Rtl_state", "rtl_state"),
      rw([
        thm("renumber_match_states_cases"),
        thm("renumber_valid_state"),
        thm("renumber_map_state"),
        thm("renumber_stack_map"),
        @ind_types.injectivity("rtl_state"),
        @ind_types.distinctness("rtl_state"),
      ]),
      meson([]),
    ]),
  )
}

///|
fn prove_renumber_step() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let asm_rw = (facts : Array[@kernel.Thm]) => {
    @simp.asm_rewrite_tac(@list.List(facts))
  }
  let meson = (facts : Array[@kernel.Thm]) => {
    @meson.asm_meson_tac(@list.List(facts))
  }
  let prog = "Program[Fundef[Rtl_function], Unit]"
  let ctx = "∀ p : \{prog}, ∀ tp : \{prog}, renumber_match_prog(p, tp) → "
  let step = "rtl_step(genv_globalenv(p), s1, t, s2)"
  let target = "rtl_step(genv_globalenv(tp), renumber_map_state(s1), t, renumber_map_state(s2))"
  let rules = @bool.conjuncts_rule(thm("rtl_step_rules")).to_array()
  let mapped = thm("renumber_transf_function_at")
  let mapped_node = @tactics.try_tac(
    @tactics.first_assum(hcode => {
      @tactics.first_assum(hreach => {
        let at = @drule.match_mp(@drule.match_mp(mapped)(hcode))(hreach)
        @tactics.assume_tac(
          @simp.rewrite_rule(@list.List([thm("renumber_renum_instr")]))(at),
        )
      })
    }),
  )
  let reachable_edge = @tactics.try_tac(
    @tactics.first_assum(hcode => {
      let next = @drule.match_mp(thm("renumber_reach_succ"))(hcode)
      @tactics.assume_tac(
        @simp.rewrite_rule(
          @list.List([thm("rtl_successors_instr"), @lists.thm("MEM")]),
        )(next),
      )
    }),
  )
  let projected = @tactics.prove(
    @common.tm(
      "∀ f : Rtl_function, rtl_fn_sig(renumber_transf_function(f)) == rtl_fn_sig(f) && rtl_fn_params(renumber_transf_function(f)) == rtl_fn_params(f) && rtl_fn_stacksize(renumber_transf_function(f)) == rtl_fn_stacksize(f) && rtl_fn_entrypoint(renumber_transf_function(f)) == renumber_renum_pc(renumber_pnum(f), rtl_fn_entrypoint(f))",
    ),
    rw([
      thm("renumber_transf_function"),
      thm("renumber_pnum"),
      thm("rtl_fn_sig"),
      thm("rtl_fn_params"),
      thm("rtl_fn_stacksize"),
      thm("rtl_fn_entrypoint"),
    ]),
  )
  let fundefs = @tactics.prove(
    @common.tm(
      "(∀ f : Rtl_function, renumber_transf_fundef(Internal(f)) == Internal(renumber_transf_function(f))) && (∀ ef : External_function, renumber_transf_fundef(External(ef)) == External(ef))",
    ),
    rw([thm("renumber_transf_fundef"), thm("transf_fundef")]),
  )
  let entry = @tactics.prove(
    @common.tm("∀ f : Rtl_function, renumber_reach(f, rtl_fn_entrypoint(f))"),
    rw([
      thm("renumber_reach"),
      @bool.conjunct1(thm("postorder_reachable_rules")),
    ]),
  )
  let valid = [
    thm("renumber_valid_state"),
    thm("renumber_valid_frame"),
    @lists.thm("ALL"),
  ]
  let image = [
    thm("renumber_map_state"),
    thm("renumber_map_frame"),
    @lists.thm("MAP"),
    projected,
    fundefs,
  ]
  lemma(
    "renumber_step_image",
    ctx +
    "(∀ s1 : Rtl_state, ∀ t : List[Event], ∀ s2 : Rtl_state, \{step} → renumber_valid_state(s1) → \{target} && renumber_valid_state(s2))",
    seq([
      gens,
      @tactics.disch_then(h => {
        let sym = @drule.match_mp(thm("renumber_symbols_preserved"))(h)
        let evop = @drule.match_mp(thm("eval_operation_preserved"))(sym)
        let evaddr = @drule.match_mp(thm("eval_addressing_preserved"))(sym)
        let bargs = @drule.match_mp(thm("eval_builtin_args_preserved"))(sym)
        let external = @drule.match_mp(thm("external_call_symbols_preserved"))(
          @drule.match_mp(thm("renumber_senv_preserved"))(h),
        )
        let findfn = @drule.match_mp(thm("renumber_find_function_translated"))(h)
        let proofs : Array[@tactics.Tactic] = []
        for i, intro in rules {
          let extra = match i {
            1 => [evop]
            2 | 3 => [evaddr]
            4 | 5 => [findfn, thm("renumber_sig_preserved")]
            6 => [bargs, external]
            11 => [external]
            _ => []
          }
          let args = match i {
            8 => [thm("list_nth_z_map"), thm("option_map")]
            _ => []
          }
          let adapt = if i == 10 {
            let fields = @bool.conjuncts_rule(
              @bool.ispec(@common.tm("(f : Rtl_function)"), projected),
            ).to_array()
            seq([
              @tactics.subst1_tac(@equal.sym(fields[1])),
              @tactics.subst1_tac(@equal.sym(fields[3])),
            ])
          } else {
            @tactics.all_tac
          }
          let witnesses = if i == 8 {
            seq([
              @tactics.exists_tac(@common.tm("(arg : Positive)")),
              @tactics.exists_tac(
                @common.tm(
                  "MAP(renumber_renum_pc(renumber_pnum((f : Rtl_function))), (tbl : List[Positive]))",
                ),
              ),
              @tactics.exists_tac(@common.tm("(n : Word[32])")),
            ])
          } else {
            @tactics.all_tac
          }
          let trans = seq([
            rw(image),
            adapt,
            if i == 12 {
              @tactics.match_accept_tac(intro)
            } else {
              @tactics.match_mp_tac(intro)
            },
            witnesses,
            asm_rw(args + [projected]),
            @tactics.try_tac(@class.cond_cases_tac),
            asm_rw(args),
            meson(extra),
          ])
          let keep = seq([
            asm_rw(valid + [entry]),
            @tactics.try_tac(@class.cond_cases_tac),
            asm_rw([]),
            meson([thm("list_nth_z_in")]),
          ])
          let one = seq([
            subst_vars(),
            @tactics.disch_then(hv => {
              @tactics.strip_assume_tac(
                @simp.rewrite_rule(@list.List(valid))(hv),
              )
            }),
            reachable_edge,
            mapped_node,
            @tactics.thenl(@tactics.conj_tac, @list.List([trans, keep])),
          ])
          proofs.push(one)
        }
        return seq([
          gens,
          @tactics.thenl(
            @tactics.disch_then(hs => {
              @tactics.strip_assume_tac(
                @simp.rewrite_rule(@list.List([thm("rtl_step_cases")]))(hs),
              )
            }),
            @list.List(proofs),
          ),
        ])
      }),
    ]),
  )
  lemma(
    "renumber_step_simulation",
    ctx +
    "(∀ s1 : Rtl_state, ∀ t : List[Event], ∀ s2 : Rtl_state, \{step} → (∀ ts1 : Rtl_state, renumber_match_states(s1, ts1) → (∃ ts2 : Rtl_state, rtl_step(genv_globalenv(tp), ts1, t, ts2) && renumber_match_states(s2, ts2))))",
    seq([
      gens,
      @tactics.disch_then(h => {
        seq([
          rw([thm("renumber_state_map")]),
          @tactics.repeat_tac(@tactics.strip_tac),
          @tactics.exists_tac(
            @common.tm("renumber_map_state((s2 : Rtl_state))"),
          ),
          asm_rw([]),
          meson([@drule.match_mp(thm("renumber_step_image"))(h)]),
        ])
      }),
    ]),
  )
}

///|
fn prove_renumber_program_correct() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let unfold = [
    thm("rtl_semantics"),
    thm("smallstep_semantics"),
    thm("smallstep_semantics_gen"),
    thm("smallstep_run"),
    thm("smallstep_initial_state"),
    thm("smallstep_final_state"),
    thm("smallstep_step"),
    thm("smallstep_globalenv"),
    thm("smallstep_symbolenv"),
  ]
  let prog = "Program[Fundef[Rtl_function], Unit]"
  let diagram = @bool.ispecl(
    @list.List([
      @common.tm("rtl_semantics((p : \{prog}))"),
      @common.tm("rtl_semantics((tp : \{prog}))"),
      @common.tm("renumber_match_states"),
    ]),
    thm("smallstep_forward_simulation_step"),
  )
  lemma(
    "renumber_transf_program_correct",
    "∀ p : \{prog}, ∀ tp : \{prog}, renumber_match_prog(p, tp) → smallstep_forward_simulation(rtl_semantics(p), rtl_semantics(tp))",
    seq([
      gens,
      @tactics.disch_then(h => {
        let senv = @simp.rewrite_rule(@list.List([thm("senv_equiv")]))(
          @drule.match_mp(thm("renumber_senv_preserved"))(h),
        )
        let public_symbols = @bool.conjunct1(@bool.conjunct2(senv))
        let initial = @drule.match_mp(thm("renumber_transf_initial_states"))(h)
        let steps = @drule.match_mp(thm("renumber_step_simulation"))(h)
        let mut result = @simp.rewrite_rule(@list.List(unfold))(diagram)
        for
          premise in [
            public_symbols,
            initial,
            thm("renumber_transf_final_states"),
            steps,
          ] {
          result = @drule.match_mp(result)(premise)
        }
        return seq([rw(unfold), @tactics.accept_tac(result)])
      }),
    ]),
  )
}
