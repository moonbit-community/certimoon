// CompCert's backend/Debugvarproof.v, semantic preservation.
// Each source step performs the corresponding target step. A silent
// star executes range annotations at the ensuing continuation.

///|
fn define_debugvar_states() -> Unit raise {
  relation("debugvar_match_stackframes", "(Linear_stackframe, Linear_stackframe) -> Bool", [
    "debugvar_match_function(f, tf) && debugvar_match_code(c, tc) → debugvar_match_stackframes(Linear_Stackframe(f, sp, rs, c), Linear_Stackframe(tf, sp, rs, debugvar_add_delta_ranges(before, after, tc)))",
  ])
  relation("debugvar_match_states", "(Linear_state, Linear_state) -> Bool", [
    "list_forall2(debugvar_match_stackframes, s, ts) && debugvar_match_function(f, tf) && debugvar_match_code(c, tc) → debugvar_match_states(Linear_State(s, f, sp, c, rs, m), Linear_State(ts, tf, sp, tc, rs, m))",
    "list_forall2(debugvar_match_stackframes, s, ts) && debugvar_transf_fundef(f) == OK(tf) → debugvar_match_states(Linear_Callstate(s, f, rs, m), Linear_Callstate(ts, tf, rs, m))",
    "list_forall2(debugvar_match_stackframes, s, ts) → debugvar_match_states(Linear_Returnstate(s, rs, m), Linear_Returnstate(ts, rs, m))",
  ])
}

///|
fn prove_debugvar_ranges() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let tp = "∀ tp : Linear_program, "
  let senv = "genv_to_senv(genv_globalenv(tp))"
  let eval = @bool.conjuncts_rule(thm("eval_builtin_arg_rules")).to_array()
  let safe = thm("debugvar_safe_builtin_arg")
  lemma(
    "debugvar_can_eval_safe_arg",
    tp + "∀ rs : Linear_locset, ∀ sp : Val, ∀ m : Mem, ∀ a : Builtin_arg[Loc], debugvar_safe_builtin_arg(a) → (∃ v : Val, eval_builtin_arg(\{senv}, rs, sp, m, a, v))",
    seq([
      @tactics.every(@list.List(Array::make(4, @tactics.gen_tac))),
      @tactics.match_mp_tac(@simp.rewrite_rule(@list.List([]))(@bool.ispec(
        @common.tm("(a : Builtin_arg[Loc]) => debugvar_safe_builtin_arg(a) → (∃ v : Val, eval_builtin_arg(genv_to_senv(genv_globalenv((tp : Linear_program))), (rs : Linear_locset), (sp : Val), (m : Mem), a, v))"),
        thm("builtin_arg_induct"),
      ))),
      rw([safe]),
      @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List(
        [0, 1, 2, 3, 4, 9].map(i => seq([gens, meson([eval[i]])])),
      )),
    ]),
  )
  let args = @bool.conjuncts_rule(thm("list_forall2_rules")).to_array()
  let step = @bool.conjuncts_rule(thm("linear_step_rules")).to_array()[7]
  let e0 = thm("e0")
  let append = @lists.thm("APPEND")
  let safe_rep = @bool.conjunct1(@bool.conjunct2(thm("debugvar_debuginfo_fields")))
  let star = @bool.conjuncts_rule(thm("smallstep_star_rules")).to_array()
  let a = "Debugvar_avail"
  let state = (code : String) => "Linear_State(s, f, sp, \{code}, rs, m)"
  let runs = (code : String, rest : String) =>
    "smallstep_star(linear_step, genv_globalenv(tp), \{state(code)}, NIL, \{state(rest)})"
  let binders = "∀ s : List[Linear_stackframe], ∀ f : Linear_function, ∀ sp : Val, ∀ c : Linear_code, ∀ rs : Linear_locset, ∀ m : Mem, "
  lemma(
    "debugvar_eval_add_delta_ranges",
    tp + binders + "∀ before : Option[\{a}], ∀ after : Option[\{a}], " +
    runs("debugvar_add_delta_ranges(before, after, c)", "c"),
    g => {
      let eval_range = (name : String, kind : String, list_args : String, premises : Array[@kernel.Thm]) => {
        let props = tp + binders + "∀ vi : (Positive, Debugvar_debuginfo), " +
          "linear_step(genv_globalenv(tp), \{state("\{name}(vi, c)")}, NIL, \{state("c")})"
        let step_witness = @bool.ispecl(@list.List([
          @common.tm("genv_globalenv((tp : Linear_program))"),
          @common.tm("(s : List[Linear_stackframe])"), @common.tm("(f : Linear_function)"),
          @common.tm("(sp : Val)"), @common.tm("(rs : Linear_locset)"), @common.tm("(m : Mem)"),
          @common.tm("EF_debug(\{kind}, FST((vi : (Positive, Debugvar_debuginfo))), NIL)"),
          @common.tm(list_args), @common.tm("(BR_none : Builtin_res[Mreg])"),
          @common.tm("(c : Linear_code)"),
        ]), step)
        let reduce = [thm("external_call"), thm("destroyed_by_builtin"),
          thm("ltl_undef_regs"), thm("locmap_setres"), e0]
        let applied = @simp.rewrite_rule(@list.List(reduce))(step_witness)
        @tactics.prove(@common.tm(props), seq([
          gens, rw([thm(name)]), @tactics.match_mp_tac(applied), rw([thm("eval_builtin_args")]),
          meson(premises + [args[0], @simp.rewrite_rule(@list.List([e0]))(thm("extcall_debug_sem_rules"))]),

        ]))
      }

      let start_step = eval_range(
        "debugvar_add_start_range", "XI(XH)", "[debugvar_dest_debuginfo(SND((vi : (Positive, Debugvar_debuginfo))))]",
        [args[1], thm("debugvar_can_eval_safe_arg"), safe_rep],
      )

      let end_step = eval_range("debugvar_add_end_range", "XO(XO(XH))", "(NIL : List[Builtin_arg[Loc]])", [])

      let silent = @tactics.prove(
        @common.tm(tp + "∀ x : Linear_state, ∀ y : Linear_state, ∀ z : Linear_state, linear_step(genv_globalenv(tp), x, NIL, y) → smallstep_star(linear_step, genv_globalenv(tp), y, NIL, z) → smallstep_star(linear_step, genv_globalenv(tp), x, NIL, z)"),
        seq([
          gens, @tactics.disch_then(hs => @tactics.disch_then(ht => {
            let instantiated = @bool.ispecl(@list.List([
              @common.tm("(y : Linear_state)"), @common.tm("linear_step"),
              @common.tm("genv_globalenv((tp : Linear_program))"), @common.tm("(x : Linear_state)"),
              @common.tm("(NIL : List[Event])"), @common.tm("(NIL : List[Event])"),
              @common.tm("(z : Linear_state)"),
            ]), star[1])
            let composed = @bool.mp(instantiated, @bool.conj(hs, ht))
            rw([@simp.rewrite_rule(@list.List([thm("eapp"), append]))(composed)])
          })),
        ]),
      )
      let annotate = (which : String, one : @kernel.Thm) => @tactics.prove(
        @common.tm(tp + binders + "∀ a : \{a}, " + runs("ITLIST(debugvar_add_\{which}_range, a, c)", "c")),
        seq([
          @tactics.every(@list.List(Array::make(7, @tactics.gen_tac))),
          @lists.list_induct_tac, rw([@lists.thm("ITLIST"), @simp.rewrite_rule(@list.List([e0]))(star[0])]),
          meson([silent, one]),
        ]),
      )

      let start = annotate("start", start_step)
      let end = annotate("end", end_step)

      let trans = @tactics.prove(
        @common.tm(tp + "∀ x : Linear_state, ∀ y : Linear_state, ∀ z : Linear_state, smallstep_star(linear_step, genv_globalenv(tp), x, NIL, y) → smallstep_star(linear_step, genv_globalenv(tp), y, NIL, z) → smallstep_star(linear_step, genv_globalenv(tp), x, NIL, z)"),
        seq([gens, @tactics.disch_then(h => @tactics.disch_then(h2 => {
          let composed = @drule.match_mp(@drule.match_mp(thm("smallstep_star_trans"))(h))(h2)
          let trace = @tactics.prove(
            @common.tm("(NIL : List[Event]) == eapp(NIL, NIL)"), rw([thm("eapp"), append]),
          )
          @tactics.accept_tac(@drule.match_mp(composed)(trace))
        }))]),
      )
      seq([
        rw([thm("debugvar_add_delta_ranges"), @pair.thm("LET_DEF")]),
        asm_rw([]), meson([start, end, trans]),
      ])(g)
    },
  )
}

///|
fn prove_debugvar_parent_locset() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  lemma(
    "debugvar_parent_locset_match",
    "∀ s : List[Linear_stackframe], ∀ ts : List[Linear_stackframe], list_forall2(debugvar_match_stackframes, s, ts) → linear_parent_locset(ts) == linear_parent_locset(s)",
    seq([
      gens, cases_on("s", "List[Linear_stackframe]", "list"),
      rw([thm("list_forall2_nil_l"), thm("list_forall2_cons_l")]),
      @tactics.disch_then(@tactics.strip_assume_tac), subst_vars(),
      @tactics.try_tac(tailcall_assume_head("debugvar_match_stackframes",
        tailcall_inversion("debugvar_match_stackframes", []))),
      rw([thm("linear_parent_locset")]),
    ]),
  )
}

///|
fn prove_debugvar_step() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let rules = @bool.conjuncts_rule(thm("linear_step_rules")).to_array()
  let states = @bool.conjuncts_rule(thm("debugvar_match_states_rules")).to_array()
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let frame = thm("debugvar_match_stackframes_rules")
  let stacks = @bool.conjunct2(thm("list_forall2_rules"))
  let fields = thm("debugvar_match_function_fields")
  let function_match = thm("debugvar_transf_function_match")
  let term = @common.tm
  let args = (t : @kernel.Term) => @basics.strip_comb(t).1.to_array()
  let mk = (ctor : @kernel.Term, ts : Array[@kernel.Term]) =>
    @basics.list_mk_comb(ctor, @list.List(ts))
  let nil = term("(NIL : List[Event])")
  let types = tailcall_constructor_rules(["linear_state", "list", "linear_instruction", "fundef", "res"]) +
    [@ind_types.injectivity("linear_stackframe")]
  let plus = thm("smallstep_plus_left")
  let trace_rules = [thm("eapp"), @lists.thm("APPEND_NIL")]
  let ge = term("genv_globalenv((tp : Linear_program))")
  let ls = term("linear_step")
  let prop = debugvar_context +
    "(∀ s1 : Linear_state, ∀ t : List[Event], ∀ s2 : Linear_state, linear_step(genv_globalenv(p), s1, t, s2) → (∀ ts1 : Linear_state, debugvar_match_states(s1, ts1) → (∃ ts2 : Linear_state, smallstep_plus(linear_step, genv_globalenv(tp), ts1, t, ts2) && debugvar_match_states(s2, ts2))))"
  lemma("debugvar_transf_step_correct", prop, seq([
    gens, @tactics.disch_then(h => {
      let sym = @drule.match_mp(thm("debugvar_symbols_preserved"))(h)
      let senv = @drule.match_mp(thm("debugvar_senv_preserved"))(h)
      let lookup = @drule.match_mp(thm("debugvar_find_function_translated"))(h)
      let eval_op = @drule.match_mp(thm("eval_operation_preserved"))(sym)
      let eval_addr = @drule.match_mp(thm("eval_addressing_preserved"))(sym)
      let builtin_args = @drule.match_mp(thm("eval_builtin_args_preserved"))(sym)
      let internal_external = @simp.rewrite_rule(@list.List([
        thm("debugvar_transf_fundef"), thm("transf_partial_fundef"),
      ]))
      let inversion = tailcall_inversion("debugvar_match_states", types)
      let code = tailcall_assume_head("debugvar_match_code",
        tailcall_inversion("debugvar_match_code", types))
      let location = tailcall_assume_head("list_forall2", hs => {
        @tactics.assume_tac(@drule.match_mp(thm("debugvar_parent_locset_match"))(hs))
      })
      let projections = tailcall_assume_head("debugvar_match_function", hf =>
        @tactics.strip_assume_tac(@drule.match_mp(fields)(hf)),
      )
      let external = tailcall_assume_head("external_call", hc => {
        let rule = @bool.ispecl(@list.List([
          args(@kernel.concl(hc))[0],
          args(@kernel.concl(senv))[0], args(@kernel.concl(senv))[1],
        ]), thm("external_call_symbols_preserved"))
        @tactics.assume_tac(@drule.match_mp(@drule.match_mp(rule)(senv))(hc))
      })
      // The code of the intermediate target is either the target tail,
      // the code found at a branch label, or a saved continuation.
      let simulate = (
        i : Int, related : Int, continuation : Option[@kernel.Term],
        translated_fd : Option[@kernel.Term],
        rewrites : Array[@kernel.Thm], facts : Array[@kernel.Thm],
      ) => (g : @tactics.Goal) => {
        let (_, body) = @basics.dest_exists(g.1)
        let (run, related_goal) = @basics.dest_conj(body)
        let run_args = args(run)
        let current = args(run_args[2])
        let (ctor, successors) = @basics.strip_comb(@equal.lhand(related_goal))
        let next = successors.to_array()
        next[0] = current[0]
        match i {
          5 => {
            let target_tail = args(current[3])[1]
            let target_frame = mk(term("Linear_Stackframe"),
              [current[1], current[2], current[4], target_tail])
            next[0] = @lists.mk_cons(target_frame, current[0])
            next[1] = translated_fd.unwrap()
          }
          6 => next[1] = translated_fd.unwrap()
          14 => {
            next[1] = @kernel.rand(current[1])
            next[3] = mk(term("linear_fn_code"), [next[1]])
          }
          16 => {
            let stack = args(current[0])
            let saved = args(stack[0])
            next[0] = stack[1]
            next[1] = saved[0]
            next[3] = saved[3]
          }
          _ => if related == 0 {
            next[1] = current[1]
            next[3] = args(current[3])[1]
          }
        }
        if continuation is Some(c) {
          next[3] = c
        }
        let intermediate = mk(ctor, next)
        if continuation is Some(c) {
          next[3] = args(c)[2]
        }
        let target = mk(ctor, next)
        let take_step = seq([
          if i == 13 {
            @tactics.first_assum(hparent => {
              let (lhs, rhs) = @kernel.dest_eq(@kernel.concl(hparent))
              guard tailcall_head("linear_parent_locset", lhs) &&
                tailcall_head("linear_parent_locset", rhs) else {
                raise Failure("expected matching parent location sets")
              }
              rw([@equal.sym(hparent)])
            })
          } else { @tactics.all_tac },
          if i == 8 || i == 16 {
            @tactics.match_accept_tac(rules[i])
          } else {
            @tactics.match_mp_tac(rules[i])
          },
          asm_rw(rewrites), meson(facts),
        ])
        let execution = match continuation {
          None => seq([@tactics.match_mp_tac(thm("smallstep_plus_one")), take_step])
          Some(_) => {
            let first = @bool.ispecl(@list.List([
              ls, ge, run_args[2], run_args[3], intermediate, nil, target, run_args[3],
            ]), plus)
            let do_step = mk(ls, [ge, run_args[2], run_args[3], intermediate])
            let do_ranges = mk(term("smallstep_star(linear_step)"), [ge, intermediate, nil, target])
            @tactics.thenl(@tactics.subgoal_then(do_step, hs => {
              @tactics.thenl(@tactics.subgoal_then(do_ranges, hr => {
                let joined = @bool.mp(@bool.mp(first, hs), hr)
                @tactics.accept_tac(@simp.rewrite_rule(@list.List(trace_rules))(joined))
              }), @list.List([
                @tactics.match_accept_tac(thm("debugvar_eval_add_delta_ranges")),
              ]))
            }), @list.List([take_step]))
          }
        }
        seq([
          @tactics.exists_tac(target),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            execution,
            seq([
              @tactics.match_mp_tac(states[related]), asm_rw([]),
              meson(if i == 5 { [frame, stacks] } else { [] }),
            ]),
          ])),
        ])(g)
      }
      let fallthrough = (i : Int, rewrite : Array[@kernel.Thm], facts : Array[@kernel.Thm]) =>
        (g : @tactics.Goal) => {
          let (_, body) = @basics.dest_exists(g.1)
          let run = @equal.lhand(body)
          let current = args(args(run)[2])
          simulate(i, 0, Some(args(current[3])[1]), None, rewrite, facts)(g)
        }
      let lookup_eq = (name : String, tac : @tactics.ThmTactic) =>
        @tactics.first_assum(h => {
          let (lhs, _) = @kernel.dest_eq(@kernel.concl(h))
          guard tailcall_head(name, lhs) else { raise Failure("expected " + name) }
          tac(h)
        })
      let branch = (i : Int) => tailcall_assume_head("debugvar_match_function", hf =>
        lookup_eq("linear_find_label", hl => {
          let matched = @drule.match_mp(@drule.match_mp(thm("debugvar_find_label_match"))(hf))(hl)
          @tactics.choose_then(b => @tactics.choose_then(a => @tactics.choose_then(ht => {
            let lookup = @bool.conjunct1(ht)
            let (_, result) = @kernel.dest_eq(@kernel.concl(lookup))
            seq([
              @tactics.assume_tac(lookup), @tactics.assume_tac(@bool.conjunct2(ht)),
              simulate(i, 0, Some(@kernel.rand(result)), None, [], []),
            ])
          })(a))(b))(matched)
        }),
      )
      let call = (i : Int) => lookup_eq("linear_find_function", hfind =>
        @tactics.choose_then(hf => {
          let find = @bool.conjunct1(hf)
          let trans = @bool.conjunct2(hf)
          let sig = @drule.match_mp(thm("debugvar_sig_preserved"))(trans)
          seq([
            @tactics.assume_tac(find), @tactics.assume_tac(trans), @tactics.assume_tac(sig),
            simulate(i, 1, None, Some(@kernel.rand(@kernel.rand(@kernel.concl(find)))), [], []),
          ])
        })(@drule.match_mp(lookup)(hfind)),
      )
      let fundef = lookup_eq("debugvar_transf_fundef", hf => {
        let invert = internal_external(hf)
        if tailcall_head("bind", @equal.lhand(@kernel.concl(invert))) {
          @tactics.choose_then(hres => {
            let result = @bool.conjunct1(hres)
            let same = @simp.rewrite_rule(@list.List(types))(@bool.conjunct2(hres))
            seq([
              @tactics.assume_tac(same), subst_vars(),
              @tactics.assume_tac(@drule.match_mp(function_match)(result)), projections,
            ])
          })(@drule.match_mp(thm("bind_inversion"))(invert))
        } else {
          seq([
            @tactics.assume_tac(@simp.rewrite_rule(@list.List(types))(invert)),
            subst_vars(),
          ])
        }
      })
      let resume_call = seq([
        tailcall_assume_head("list_forall2", hs =>
          @tactics.strip_assume_tac(@simp.rewrite_rule(@list.List([thm("list_forall2_cons_l")]))(hs)),
        ),
        subst_vars(),
        tailcall_assume_head("debugvar_match_stackframes",
          tailcall_inversion("debugvar_match_stackframes", types)),
        g => {
          let (_, body) = @basics.dest_exists(g.1)
          let target_start = args(@equal.lhand(body))[2]
          let saved = args(args(args(target_start)[0])[0])
          simulate(16, 0, Some(saved[3]), None, [], [])(g)
        },
      ])
      let cases = [
        fallthrough(0, [], []),
        fallthrough(1, [], []),
        fallthrough(2, [eval_op], []),
        fallthrough(3, [eval_addr], []),
        fallthrough(4, [eval_addr], []),
        call(5),
        seq([location, projections, call(6)]),
        seq([external, fallthrough(7, [], [builtin_args])]),
        fallthrough(8, [], []),
        branch(9),
        branch(10),
        fallthrough(11, [], []),
        branch(12),
        seq([location, projections, simulate(13, 2, None, None, [], [])]),
        seq([fundef, simulate(14, 0, None, None, [], [])]),
        seq([fundef, external, simulate(15, 2, None, None, [], [])]),
        resume_call,
      ]
      @tactics.thenl(
        seq([gens, @tactics.disch_then(tailcall_inversion("linear_step", []))]),
        @list.List(cases.mapi((i, tac) => g => {
          seq([
            gens, @tactics.disch_then(inversion),
            if i < 14 { code } else { @tactics.all_tac },
            tac,
          ])(g) catch {
            e => raise Failure("Linear step rule \{i}: \{e}")
          }
        })),
      )
    }),
  ]))
}

///|
fn prove_debugvar_program_correct() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let match_prog = @simp.rewrite_rule(@list.List([thm("debugvar_match_prog")]))
  let match_gen = @simp.rewrite_rule(@list.List([thm("match_program")]))
  let call = @bool.conjuncts_rule(thm("debugvar_match_states_rules")).to_array()[1]
  let nil_frames = @bool.conjunct1(thm("list_forall2_rules"))
  lemma(
    "debugvar_transf_initial_states",
    debugvar_context +
    "(∀ s1 : Linear_state, linear_initial_state(p, s1) → (∃ s2 : Linear_state, linear_initial_state(tp, s2) && debugvar_match_states(s1, s2)))",
    seq([
      gens, @tactics.disch_then(h => {
        let matched = match_prog(h)
        let main = @drule.match_mp(thm("match_program_main"))(matched)
        let inits = @drule.match_mp(thm("genv_init_mem_match"))(match_gen(matched))
        let symbols = @drule.match_mp(thm("debugvar_symbols_preserved"))(h)
        let pointers = @drule.match_mp(thm("debugvar_function_ptr_translated"))(h)
        seq([
          gens, @tactics.disch_then(tailcall_inversion("linear_initial_state", [])),
          @tactics.first_assum(hptr => {
            let (lookup, _) = @kernel.dest_eq(@kernel.concl(hptr))
            guard tailcall_head("genv_find_funct_ptr", lookup) else {
              raise Failure("expected the initial function pointer")
            }
            @tactics.choose_then(pair => {
              let target_pointer = @bool.conjunct1(pair)
              let transformed = @bool.conjunct2(pair)
              let translated = @kernel.rand(@kernel.rand(@kernel.concl(target_pointer)))
              let signature = @drule.match_mp(thm("debugvar_sig_preserved"))(transformed)
              @tactics.first_assum(hmem => {
                let (init, memory) = @kernel.dest_eq(@kernel.concl(hmem))
                guard tailcall_head("genv_init_mem", init) else { raise Failure("expected initial memory") }
                let witness = @basics.list_mk_comb(@common.tm("Linear_Callstate"), @list.List([
                  @common.tm("(NIL : List[Linear_stackframe])"), translated,
                  @common.tm("locmap_init(Vundef)"), @kernel.rand(memory),
                ]))
                let target_mem = @drule.match_mp(inits)(hmem)
                seq([
                  @tactics.exists_tac(witness),
                  @tactics.thenl(@tactics.conj_tac, @list.List([
                    seq([
                      @tactics.match_mp_tac(thm("linear_initial_state_rules")),
                      @tactics.exists_tac(@kernel.rand(lookup)),
                      asm_rw([main, symbols, target_pointer, target_mem, signature]),
                    ]),
                    seq([@tactics.match_mp_tac(call), rw([nil_frames, transformed])]),
                  ])),
                ])
              })
            })(@drule.match_mp(pointers)(hptr))
          }),
        ])
      }),
    ]),
  )
  lemma(
    "debugvar_transf_final_states",
    "∀ s1 : Linear_state, ∀ s2 : Linear_state, ∀ r : Word[32], debugvar_match_states(s1, s2) → linear_final_state(s1, r) → linear_final_state(s2, r)",
    seq([
      gens, @tactics.disch_tac,
      @tactics.disch_then(tailcall_inversion("linear_final_state", [])),
      tailcall_assume_head("debugvar_match_states",
        tailcall_inversion("debugvar_match_states", tailcall_constructor_rules(["linear_state"])),
      ),
      tailcall_assume_head("list_forall2", hs => seq([
        @tactics.subst1_tac(@simp.rewrite_rule(@list.List([thm("list_forall2_nil_l")]))(hs)),
        @tactics.match_mp_tac(thm("linear_final_state_rules")), asm_rw([]),
      ])),
    ]),
  )
  let unfold = [
    thm("linear_semantics"), thm("smallstep_semantics"), thm("smallstep_semantics_gen"),
    thm("smallstep_run"), thm("smallstep_initial_state"), thm("smallstep_final_state"),
    thm("smallstep_plus_run"), thm("smallstep_step"), thm("smallstep_globalenv"),
    thm("smallstep_symbolenv"),
  ]
  let diagram = @bool.ispecl(@list.List([
    @common.tm("linear_semantics((p : Linear_program))"),
    @common.tm("linear_semantics((tp : Linear_program))"),
    @common.tm("debugvar_match_states"),
  ]), thm("smallstep_forward_simulation_plus"))
  lemma(
    "debugvar_transf_program_correct",
    debugvar_context + "smallstep_forward_simulation(linear_semantics(p), linear_semantics(tp))",
    seq([
      gens, @tactics.disch_then(h => {
        let senv = @simp.rewrite_rule(@list.List([thm("senv_equiv")]))(
          @drule.match_mp(thm("debugvar_senv_preserved"))(h),
        )
        let public_symbols = @bool.conjunct1(@bool.conjunct2(senv))
        let initial = @drule.match_mp(thm("debugvar_transf_initial_states"))(h)
        let steps = @drule.match_mp(thm("debugvar_transf_step_correct"))(h)
        let mut applied = @simp.rewrite_rule(@list.List(unfold))(diagram)
        for premise in [public_symbols, initial, thm("debugvar_transf_final_states"), steps] {
          applied = @drule.match_mp(applied)(premise)
        }
        seq([rw(unfold), @tactics.accept_tac(applied)])
      }),
    ]),
  )
}
