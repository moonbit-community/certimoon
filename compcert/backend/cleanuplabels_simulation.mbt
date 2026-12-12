// CompCert's backend/CleanupLabelsproof.v, semantic preservation.
// The match rules keep locations and memory and clean each saved continuation.
// The proof constructs the matching successor explicitly in each step case.

///|
fn define_cleanuplabels_states() -> Unit raise {
  let rest = (c : String) => "cleanuplabels_remove_unused_labels(cleanuplabels_labels_branched_to(linear_fn_code(f)), \{c})"
  relation("cleanuplabels_match_stackframes", "(Linear_stackframe, Linear_stackframe) -> Bool", [
    "incl(c, linear_fn_code(f)) → cleanuplabels_match_stackframes(Linear_Stackframe(f, sp, ls, c), Linear_Stackframe(cleanuplabels_transf_function(f), sp, ls, \{rest("c")}))",
  ])
  relation("cleanuplabels_match_states", "(Linear_state, Linear_state) -> Bool", [
    "list_forall2(cleanuplabels_match_stackframes, s, ts) && incl(c, linear_fn_code(f)) → cleanuplabels_match_states(Linear_State(s, f, sp, c, ls, m), Linear_State(ts, cleanuplabels_transf_function(f), sp, \{rest("c")}, ls, m))",
    "list_forall2(cleanuplabels_match_stackframes, s, ts) → cleanuplabels_match_states(Linear_Callstate(s, f, ls, m), Linear_Callstate(ts, cleanuplabels_transf_fundef(f), ls, m))",
    "list_forall2(cleanuplabels_match_stackframes, s, ts) → cleanuplabels_match_states(Linear_Returnstate(s, ls, m), Linear_Returnstate(ts, ls, m))",
  ])
  def(
    "cleanuplabels_measure",
    (
      #|cleanuplabels_measure(Linear_State(s, f, sp, c, ls, m)) == LENGTH(c) &&
      #|cleanuplabels_measure(Linear_Callstate(s, fd, ls, m)) == 0 &&
      #|cleanuplabels_measure(Linear_Returnstate(s, ls, m)) == 0
    ),
  )
}

///|
fn prove_cleanuplabels_parent_locset() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let parent = thm("linear_parent_locset")
  let cases = thm("cleanuplabels_match_stackframes_cases")
  let list_eq = [thm("list_forall2_nil_l"), thm("list_forall2_cons_l")]
  lemma(
    "cleanuplabels_match_parent_locset",
    "∀ s : List[Linear_stackframe], ∀ ts : List[Linear_stackframe], list_forall2(cleanuplabels_match_stackframes, s, ts) → linear_parent_locset(ts) == linear_parent_locset(s)",
    seq([
      gens, cases_on("s", "List[Linear_stackframe]", "list"), rw(list_eq),
      @tactics.disch_then(@tactics.strip_assume_tac), subst_vars(),
      @tactics.try_tac(tailcall_assume_head("cleanuplabels_match_stackframes",
        tailcall_inversion("cleanuplabels_match_stackframes", []),
      )),
      rw([parent, cases]),
    ]),
  )
}

///|
/// Build the witness in the matching-state rule from the source successor
/// and the target stack. A call pushes one frame and a resumption pops it.
fn cleanuplabels_successor(push : Bool, pop : Bool) -> @tactics.Tactic {
  g => {
    let (_, body) = @basics.dest_exists(g.1)
    let (step, related) = @basics.dest_conj(body)
    let (_, step_args) = @basics.strip_comb(step)
    let (_, before) = @basics.strip_comb(step_args.to_array()[1])
    let (ctor, after) = @basics.strip_comb(@equal.lhand(related))
    let args = after.to_array()
    let mut stack = before.to_array()[0]
    let app = (name : String, operands : Array[@kernel.Term]) =>
      @basics.list_mk_comb(@common.tm(name), @list.List(operands))
    let remove = (f : @kernel.Term, code : @kernel.Term) => app(
      "cleanuplabels_remove_unused_labels",
      [app("cleanuplabels_labels_branched_to", [app("linear_fn_code", [f])]), code],
    )
    if push {
      let (_, cons) = @basics.strip_comb(args[0])
      let (_, frame_args) = @basics.strip_comb(cons.to_array()[0])
      let frame = frame_args.to_array()
      frame[3] = remove(frame[0], frame[3])
      frame[0] = app("cleanuplabels_transf_function", [frame[0]])
      stack = @lists.mk_cons(app("Linear_Stackframe", frame), stack)
    }
    if pop {
      stack = @kernel.rand(stack)
    }
    args[0] = stack
    match @kernel.dest_const(ctor).0 {
      "Linear_State" => {
        args[3] = remove(args[1], args[3])
        args[1] = app("cleanuplabels_transf_function", [args[1]])
      }
      "Linear_Callstate" => args[1] = app("cleanuplabels_transf_fundef", [args[1]])
      _ => ()
    }
    @tactics.exists_tac(@basics.list_mk_comb(ctor, @list.List(args)))(g)
  }
}

///|
fn prove_cleanuplabels_step() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let steps = @bool.conjuncts_rule(thm("linear_step_rules")).to_array()
  let states = @bool.conjuncts_rule(thm("cleanuplabels_match_states_rules")).to_array()
  let frame = thm("cleanuplabels_match_stackframes_rules")
  let stacks = @bool.conjunct2(thm("list_forall2_rules"))
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let simplify_code = rw([thm("cleanuplabels_remove_unused_labels_cons")])
  let tail = thm("incl_cons_inv")
  let incl = thm("incl")
  let find_label = thm("cleanuplabels_find_label_translated")
  let find_incl = thm("cleanuplabels_find_label_incl")
  let sig = thm("cleanuplabels_sig_function_translated")
  let fundefs = [thm("cleanuplabels_transf_fundef"), thm("transf_fundef")]
  let shorter = @int.arith_rule(@common.tm("∀ n : Num, n < SUC(n)"))
  let source = "linear_step(genv_globalenv(p), s1, t, s2)"
  let target = "linear_step(genv_globalenv(tp), u1, t, u2)"
  lemma(
    "cleanuplabels_transf_step_correct",
    cleanuplabels_context +
    "(∀ s1 : Linear_state, ∀ t : List[Event], ∀ s2 : Linear_state, \{source} → (∀ u1 : Linear_state, cleanuplabels_match_states(s1, u1) → ((∃ u2 : Linear_state, \{target} && cleanuplabels_match_states(s2, u2)) || (cleanuplabels_measure(s2) < cleanuplabels_measure(s1) && t == NIL && cleanuplabels_match_states(s2, u1)))))",
    seq([
      gens, @tactics.disch_then(h => {
        let sym = @drule.match_mp(thm("cleanuplabels_symbols_preserved"))(h)
        let eval_op = @drule.match_mp(thm("eval_operation_preserved"))(sym)
        let eval_addr = @drule.match_mp(thm("eval_addressing_preserved"))(sym)
        let builtins = @drule.match_mp(thm("eval_builtin_args_preserved"))(sym)
        let senv = @drule.match_mp(thm("cleanuplabels_senv_preserved"))(h)
        let find_fn = @drule.match_mp(thm("cleanuplabels_find_function_translated"))(h)
        let external = tailcall_assume_head("external_call", call => {
          let (_, args) = @basics.strip_comb(@kernel.concl(call))
          let (_, envs) = @basics.strip_comb(@kernel.concl(senv))
          let rule = @bool.ispecl(@list.List([args.to_array()[0]] + envs.to_array()),
            thm("external_call_symbols_preserved"))
          @tactics.assume_tac(@drule.match_mp(@drule.match_mp(rule)(senv))(call))
        })
        let parent = tailcall_assume_head("list_forall2", hs => {
          @tactics.assume_tac(@drule.match_mp(thm("cleanuplabels_match_parent_locset"))(hs))
        })
        let branch = tailcall_assume_head("incl", hi => {
          let (_, args) = @basics.strip_comb(@kernel.concl(hi))
          let instruction = @equal.lhand(args.to_array()[0])
          @tactics.first_assum(hf => {
            let (lhs, _) = @kernel.dest_eq(@kernel.concl(hf))
            guard tailcall_head("linear_find_label", lhs) else { raise Failure("expected source label lookup") }
            let (_, lookup) = @basics.strip_comb(lhs)
            let branches = @basics.list_mk_comb(
              @common.tm("cleanuplabels_instr_branches_to"), @list.List([instruction, lookup.to_array()[0]]),
            )
            seq([
              @tactics.thenl(@tactics.subgoal_then(branches, h => @tactics.assume_tac(h)), @list.List([
                seq([
                  rw([thm("cleanuplabels_instr_branches_to")]),
                  meson([thm("list_nth_z_in")]),
                ]),
                @tactics.all_tac,
              ])),
              tailcall_assume_head("cleanuplabels_instr_branches_to", hb => {
                let translated = @drule.match_mp(@drule.match_mp(@drule.match_mp(find_label)(hi))(hf))(hb)
                seq([
                  @tactics.assume_tac(translated),
                  @tactics.assume_tac(@drule.match_mp(find_incl)(hf)),
                ])
              }),
            ])
          })
        })
        let projections = @tactics.prove(
          @common.tm(
            "∀ f : Linear_function, linear_fn_stacksize(cleanuplabels_transf_function(f)) == linear_fn_stacksize(f) && linear_fn_code(cleanuplabels_transf_function(f)) == cleanuplabels_remove_unused_labels(cleanuplabels_labels_branched_to(linear_fn_code(f)), linear_fn_code(f))",
          ),
          rw([thm("cleanuplabels_transf_function"), thm("linear_fn_stacksize"),
            thm("linear_fn_code"), thm("cleanuplabels_cleanup_labels")]),
        )
        // Reuse a Linear rule at the transformed function, then
        // reduce its stack-size and code projections.
        let at_transformed_function = (rule : @kernel.Thm) => @bool.gen_all(
          @simp.rewrite_rule(@list.List([projections]))(
            @kernel.inst_rule(@list.List([
              (@common.tm("cleanuplabels_transf_function((f : Linear_function))"), @common.tm("(f : Linear_function)")),
            ]), @bool.spec_all(rule)),
          ),
        )
        let simulate = (i : Int, related : Int, rewrite : Array[@kernel.Thm], premises : Array[@kernel.Thm], matching : Array[@kernel.Thm]) => {
          let rule = match i {
            6 | 13 | 14 => at_transformed_function(steps[i])
            _ => steps[i]
          }
          seq([
            @tactics.disj1_tac,
            cleanuplabels_successor(i == 5, i == 16),
            @tactics.thenl(@tactics.conj_tac, @list.List([
              seq([
                rw(rewrite),
                if i == 8 || i == 16 { @tactics.match_accept_tac(rule) } else { @tactics.match_mp_tac(rule) },
                asm_rw(rewrite), meson(premises),
              ]),
              seq([
                @tactics.match_mp_tac(states[related]),
                asm_rw([]), meson(matching),
              ]),
            ])),
          ])
        }
        let fallthrough = (i : Int, premises : Array[@kernel.Thm]) => simulate(i, 0, [], premises, [tail])
        let kept = fallthrough(8, [])
        let dropped = seq([
          @tactics.disj2_tac,
          rw([thm("cleanuplabels_measure"), @lists.thm("LENGTH"), shorter]),
          @tactics.match_mp_tac(states[0]), meson([tail]),
        ])
        let label = @tactics.thenl(@class.cond_cases_tac, @list.List([kept, dropped]))
        let call = simulate(5, 1, [], [sig, find_fn], [tail, frame, stacks])
        let tailcall = seq([parent, simulate(6, 1, [], [sig, find_fn], [])])
        let ret = tailcall_assume_head("list_forall2", hs => {
          let caller_locations = @drule.match_mp(thm("cleanuplabels_match_parent_locset"))(hs)
          simulate(13, 2, [@equal.sym(caller_locations)], [], [])
        })
        let resume_call = seq([
          @tactics.first_assum(hs => {
            guard tailcall_head("list_forall2", @kernel.concl(hs)) else { raise Failure("expected matching stacks") }
            @tactics.strip_assume_tac(@simp.rewrite_rule(@list.List([thm("list_forall2_cons_l")]))(hs))
          }),
          tailcall_assume_head("cleanuplabels_match_stackframes",
            tailcall_inversion("cleanuplabels_match_stackframes", [@ind_types.injectivity("linear_stackframe")]),
          ),
          subst_vars(), simulate(16, 0, [], [], []),
        ])
        let cases = [
          fallthrough(0, []), fallthrough(1, []), simulate(2, 0, [eval_op], [], [tail]),
          simulate(3, 0, [eval_addr], [], [tail]),
          simulate(4, 0, [eval_addr], [], [tail]),
          call, tailcall, seq([external, fallthrough(7, [builtins])]), label,
          seq([branch, simulate(9, 0, [], [], [])]),
          seq([branch, simulate(10, 0, [], [], [])]),
          fallthrough(11, []),
          seq([branch, simulate(12, 0, [], [], [])]),
          ret,
          simulate(14, 0, fundefs, [], [incl]),
          seq([external, simulate(15, 2, fundefs, [], [])]),
          resume_call,
        ]
        let invert = tailcall_inversion("cleanuplabels_match_states", tailcall_constructor_rules(["linear_state"]))
        @tactics.thenl(
          seq([gens, @tactics.disch_then(tailcall_inversion("linear_step", []))]),
          @list.List(cases.mapi((i, tac) => g => {
            seq([gens, @tactics.disch_then(invert), simplify_code, tac])(g) catch {
              error => raise Failure("Linear step rule " + i.to_string() + ": " + error.to_string())
            }
          })),
        )
      }),
    ]),
  )
}

///|
fn prove_cleanuplabels_program_correct() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let call = @bool.conjunct1(@bool.conjunct2(thm("cleanuplabels_match_states_rules")))
  let nil_frames = @bool.conjunct1(thm("list_forall2_rules"))
  lemma(
    "cleanuplabels_transf_initial_states",
    cleanuplabels_context +
    "(∀ s1 : Linear_state, linear_initial_state(p, s1) → (∃ s2 : Linear_state, linear_initial_state(tp, s2) && cleanuplabels_match_states(s1, s2)))",
    seq([
      gens, @tactics.disch_then(h => {
        let matched = @simp.rewrite_rule(@list.List([thm("cleanuplabels_match_prog")]))(h)
        let main = @drule.match_mp(thm("match_program_main"))(matched)
        let inits = @drule.match_mp(thm("genv_init_mem_transf"))(matched)
        let symbols = @drule.match_mp(thm("cleanuplabels_symbols_preserved"))(h)
        let ptrs = @drule.match_mp(thm("cleanuplabels_function_ptr_translated"))(h)
        seq([
          gens, @tactics.disch_then(tailcall_inversion("linear_initial_state", [])),
          @tactics.first_assum(hptr => {
            let (lookup, fd) = @kernel.dest_eq(@kernel.concl(hptr))
            guard tailcall_head("genv_find_funct_ptr", lookup) else {
              raise Failure("expected the initial function pointer")
            }
            let target_pointer = @drule.match_mp(ptrs)(hptr)
            let translated = @kernel.rand(@kernel.rand(@kernel.concl(target_pointer)))
            let signature = @bool.ispec(@kernel.rand(fd), thm("cleanuplabels_sig_function_translated"))
            @tactics.first_assum(hmem => {
              let (init, memory) = @kernel.dest_eq(@kernel.concl(hmem))
              guard tailcall_head("genv_init_mem", init) else {
                raise Failure("expected initial memory")
              }
              let witness = @basics.list_mk_comb(@common.tm("Linear_Callstate"), @list.List([
                @common.tm("(NIL : List[Linear_stackframe])"), translated,
                @common.tm("locmap_init(Vundef)"), @kernel.rand(memory),
              ]))
              let target_mem = @drule.match_mp(inits)(hmem)
              let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
              seq([
                @tactics.exists_tac(witness),
                @tactics.thenl(@tactics.conj_tac, @list.List([
                  seq([
                    @tactics.match_mp_tac(thm("linear_initial_state_rules")),
                    @tactics.exists_tac(@kernel.rand(lookup)),
                    asm_rw([main, symbols, target_pointer, target_mem, signature]),
                  ]),
                  seq([@tactics.match_mp_tac(call), rw([nil_frames])]),
                ])),
              ])
            })
          }),
        ])
      }),
    ]),
  )
  lemma(
    "cleanuplabels_transf_final_states",
    "∀ s1 : Linear_state, ∀ s2 : Linear_state, ∀ r : Word[32], cleanuplabels_match_states(s1, s2) → linear_final_state(s1, r) → linear_final_state(s2, r)",
    seq([
      gens, @tactics.disch_tac,
      @tactics.disch_then(tailcall_inversion("linear_final_state", [])),
      tailcall_assume_head("cleanuplabels_match_states",
        tailcall_inversion("cleanuplabels_match_states", tailcall_constructor_rules(["linear_state"])),
      ),
      @simp.asm_rewrite_tac(@list.List([thm("list_forall2_nil_l")])),
      @tactics.first_assum(h => {
        let nil = @simp.rewrite_rule(@list.List([thm("list_forall2_nil_l")]))(h)
        seq([@tactics.subst1_tac(nil), @tactics.match_mp_tac(thm("linear_final_state_rules")), meson([])])
      }),
    ]),
  )
  let unfold = [
    thm("linear_semantics"), thm("smallstep_semantics"), thm("smallstep_semantics_gen"),
    thm("smallstep_run"), thm("smallstep_initial_state"), thm("smallstep_final_state"),
    thm("smallstep_step"), thm("smallstep_globalenv"), thm("smallstep_symbolenv"),
    thm("e0"),
  ]
  let diagram = @bool.ispecl(@list.List([
    @common.tm("linear_semantics((p : Linear_program))"),
    @common.tm("linear_semantics((tp : Linear_program))"),
    @common.tm("cleanuplabels_match_states"),
  ]), thm("smallstep_forward_simulation_opt"))
  lemma(
    "cleanuplabels_transf_program_correct",
    cleanuplabels_context + "smallstep_forward_simulation(linear_semantics(p), linear_semantics(tp))",
    seq([
      gens, @tactics.disch_then(h => {
        let senv = @simp.rewrite_rule(@list.List([thm("senv_equiv")]))(
          @drule.match_mp(thm("cleanuplabels_senv_preserved"))(h),
        )
        let public_symbols = @bool.conjunct1(@bool.conjunct2(senv))
        let initial = @drule.match_mp(thm("cleanuplabels_transf_initial_states"))(h)
        let steps = @drule.match_mp(thm("cleanuplabels_transf_step_correct"))(h)
        let mut applied = @simp.rewrite_rule(@list.List(unfold))(diagram)
        for premise in [public_symbols, initial, thm("cleanuplabels_transf_final_states")] {
          applied = @drule.match_mp(applied)(premise)
        }
        let measured = @bool.ispec(@common.tm("cleanuplabels_measure"), applied)
        seq([rw(unfold), @tactics.accept_tac(@drule.match_mp(measured)(steps))])
      }),
    ]),
  )
}
