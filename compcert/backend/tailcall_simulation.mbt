// CompCert's backend/Tailcallproof.v, semantic preservation.
// Destructor tactics replace Coq's TransfInstr and EliminatedInstr.
// The finite diagram uses the same stack and return-chain measure as Coq.

///|
fn define_tailcall_states() -> Unit raise {
  let rs = tailcall_regset_type
  relation("tailcall_match_stackframes", "(List[Rtl_stackframe], List[Rtl_stackframe]) -> Bool", [
    "tailcall_match_stackframes(NIL, NIL)",
    "tailcall_match_stackframes(s, s') && regs_lessdef((rs : \{rs}), (rs' : \{rs})) → tailcall_match_stackframes(CONS(Stackframe(res, f, Vptr(sp, integers_zero), pc, rs), s), CONS(Stackframe(res, tailcall_transf_function(f), Vptr(sp, integers_zero), pc, rs'), s'))",
    "tailcall_match_stackframes(s, s') && tailcall_is_return_spec(f, pc, res) && rtl_fn_stacksize(f) == int_of_num(0) → tailcall_match_stackframes(CONS(Stackframe(res, f, Vptr(sp, integers_zero), pc, rs), s), s')",
  ])
  relation("tailcall_match_states", "(Rtl_state, Rtl_state) -> Bool", [
    "tailcall_match_stackframes(s, s') && regs_lessdef(rs, rs') && mem_extends(m, m') → tailcall_match_states(State(s, f, Vptr(sp, integers_zero), pc, rs, m), State(s', tailcall_transf_function(f), Vptr(sp, integers_zero), pc, rs', m'))",
    "tailcall_match_stackframes(s, s') && val_lessdef_list(args, args') && mem_extends(m, m') → tailcall_match_states(Callstate(s, fd, args, m), Callstate(s', tailcall_transf_fundef(fd), args', m'))",
    "tailcall_match_stackframes(s, s') && val_lessdef(v, v') && mem_extends(m, m') → tailcall_match_states(Returnstate(s, v, m), Returnstate(s', v', m'))",
    "tailcall_match_stackframes(s, s') && mem_extends(m, m') && tailcall_is_return_spec(f, pc, r) && rtl_fn_stacksize(f) == int_of_num(0) && val_lessdef(pmap_get(r, rs), v') → tailcall_match_states(State(s, f, Vptr(sp, integers_zero), pc, rs, m), Returnstate(s', v', m'))",
  ])
  def(
    "tailcall_measure",
    (
      #|tailcall_measure(State(s, f, sp, pc, rs, m)) == LENGTH(s) * (tailcall_niter + 2) + tailcall_return_measure(rtl_fn_code(f), pc) + 1 &&
      #|tailcall_measure(Callstate(s, fd, args, m)) == 0 &&
      #|tailcall_measure(Returnstate(s, v, m)) == LENGTH(s) * (tailcall_niter + 2)
    ),
  )
}

///|
fn tailcall_inversion(name : String, constructors : Array[@kernel.Thm]) -> @tactics.ThmTactic raise {
  let cases = @simp.once_rewrite_rule(@list.List([thm(name + "_cases")]))
  let reduce = @simp.rewrite_rule(@list.List(constructors))
  h => seq([@tactics.strip_assume_tac(reduce(cases(h))), subst_vars()])
}

///|
fn tailcall_constructor_rules(types : Array[String]) -> Array[@kernel.Thm] raise {
  let rules = []
  for name in types {
    rules.push(@ind_types.injectivity(name))
    rules.push(@ind_types.distinctness(name))
  }
  rules
}

///|
fn tailcall_head(name : String, t : @kernel.Term) -> Bool {
  let (head, _) = @basics.strip_comb(t)
  @kernel.is_const(head) && (@kernel.dest_const(head) catch { _ => return false }).0 == name
}

///|
fn tailcall_assume_head(name : String, tac : @tactics.ThmTactic) -> @tactics.Tactic {
  @tactics.first_assum(h => {
    guard tailcall_head(name, @kernel.concl(h)) else {
      raise Failure("expected " + name)
    }
    tac(h)
  })
}

///|
/// Apply the given theorem to hypotheses in order. The continuation can
/// introduce an existential witness or keep a derived premise for a rule.
fn tailcall_apply_facts(rule : @kernel.Thm, count : Int, tac : @tactics.ThmTactic) -> @tactics.Tactic {
  if count == 0 {
    g => tac(rule)(g)
  } else {
    @tactics.first_assum(h => {
      tailcall_apply_facts(@drule.match_mp(rule)(h), count - 1, tac)
    })
  }
}

///|
fn prove_tailcall_step() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let instr_eq = tailcall_constructor_rules(["rtl_instruction", "option", "list"])
  let states_eq = tailcall_constructor_rules(["rtl_state", "val", "fundef", "list"]) +
    [@ind_types.injectivity("rtl_stackframe")]
  let steps = @bool.conjuncts_rule(thm("rtl_step_rules")).to_array()
  let states = @bool.conjuncts_rule(thm("tailcall_match_states_rules")).to_array()
  let frames = @bool.conjuncts_rule(thm("tailcall_match_stackframes_rules")).to_array()
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let fields = thm("tailcall_transf_function_fields")
  let fundef = [
    thm("tailcall_transf_fundef"), thm("transf_fundef"),
  ]
  let fundef_eq = () => @tactics.prove(@common.tm(
    "(∀ f : Rtl_function, tailcall_transf_fundef(Internal(f)) == Internal(tailcall_transf_function(f))) && (∀ ef : External_function, tailcall_transf_fundef(External(ef)) == External(ef))",
  ), rw(fundef))
  let registers = tailcall_assume_head("regs_lessdef", h => {
    let mapped = @drule.match_mp(thm("regs_lessdef_regs"))(h)
    @tactics.first_assum(code => {
      let (lhs, rhs) = @kernel.dest_eq(@kernel.concl(code))
      guard tailcall_head("ptree_get", lhs) && tailcall_head("SOME", rhs) else {
        raise Failure("expected an instruction lookup")
      }
      let (ctor, args) = @basics.strip_comb(@kernel.rand(rhs))
      let index = match @kernel.dest_const(ctor).0 {
        "Iop" | "Icond" => 1
        "Iload" | "Istore" | "Icall" | "Itailcall" => 2
        _ => raise Failure("instruction has no register argument list")
      }
      @tactics.assume_tac(@bool.ispec(args.to_array()[index], mapped))
    })
  })
  let pointwise = @simp.rewrite_rule(@list.List([thm("regs_lessdef")]))
  let reg_read = tailcall_assume_head("regs_lessdef", h =>
    @tactics.assume_tac(pointwise(h)),
  )
  let reg_read_at = (read : @kernel.Term, tac : @tactics.ThmTactic) => {
    let (_, args) = @basics.strip_comb(read)
    tailcall_assume_head("regs_lessdef", h => tac(
      @bool.ispec(args.to_array()[0], pointwise(h)),
    ))
  }
  let transformed = @tactics.first_assum(h => {
    @tactics.choose_then(pair => {
      let code = @bool.conjunct1(pair)
      let spec = @bool.conjunct2(pair)
      seq([
        @tactics.assume_tac(code),
        tailcall_inversion("tailcall_transf_instr_spec", instr_eq)(spec),
      ])
    })(@drule.match_mp(thm("tailcall_transf_instr_lookup"))(h))
  })
  let invert_return = tailcall_assume_head("tailcall_is_return_spec", h => {
    @tactics.first_assum(code => {
      let left = @kernel.dest_eq(@kernel.concl(code)).0
      let right = @kernel.rand(@kernel.concl(code))
      guard tailcall_head("ptree_get", left) && tailcall_head("SOME", right) else {
        raise Failure("expected source instruction")
      }
      tailcall_inversion("tailcall_is_return_spec", [code] + instr_eq)(h)
    })
  })
  let obtain = (name : String, count : Int) =>
    tailcall_apply_facts(thm(name), count, @tactics.strip_assume_tac)
  let rew_assume = (facts : Array[@kernel.Thm], tac : @tactics.ThmTactic) => h =>
    tac(@simp.rewrite_rule(@list.List(facts))(h))
  let with_function = (rule : @kernel.Thm) => {
    let source_function = @common.tm("(f : Rtl_function)")
    let tf = @common.tm("tailcall_transf_function((f : Rtl_function))")
    let applied = @kernel.inst_rule(@list.List([(tf, source_function)]), @bool.spec_all(rule))
    @bool.gen_all(@simp.rewrite_rule(@list.List([fields]))(applied))
  }
  let measure = [thm("tailcall_measure"), thm("tailcall_niter"), @lists.thm("LENGTH")]
  let add_lt = @int.arith_rule(@common.tm(
    "∀ k : Num, ∀ x : Num, ∀ y : Num, x < y → k + x + 1 < k + y + 1",
  ))
  let ret_lt = @int.arith_rule(@common.tm(
    "∀ k : Num, ∀ x : Num, k < k + x + 1",
  ))
  let pop_lt = () => @int.arith_rule(@common.tm(
    "∀ k : Num, ∀ x : Num, x <= 5 → k * (5 + 2) + x + 1 < SUC(k) * (5 + 2)",
  ))
  let no_interval = @int.int_arith(@common.tm("∀ x : Int, !(int_of_num(0) <= x && x < int_of_num(0))"))
  let empty_range = () => @tactics.prove(@common.tm(
    "∀ m : Mem, ∀ b : Positive, ∃ m' : Mem, mem_free(m, b, int_of_num(0), int_of_num(0)) == SOME(m')",
  ), seq([gens, @tactics.match_mp_tac(thm("mem_range_perm_free")), rw([thm("mem_range_perm"), no_interval])]))
  let free_empty_right = () => @tactics.prove(@common.tm(
    "∀ m : Mem, ∀ m' : Mem, ∀ b : Positive, mem_extends(m, m') → (∃ m'' : Mem, mem_free(m', b, int_of_num(0), int_of_num(0)) == SOME(m'') && mem_extends(m, m''))",
  ), seq([
    gens, @tactics.disch_then(ext => {
      let free = @bool.ispecl(@list.List([
        @common.tm("(m' : Mem)"), @common.tm("(b : Positive)"),
      ]), empty_range())
      @tactics.choose_then(hfree => {
        let apply = @drule.match_mp(thm("mem_free_right_extends"))(ext)
        let after = @simp.rewrite_rule(@list.List([no_interval]))(@drule.match_mp(apply)(hfree))
        let witness = @kernel.rand(@kernel.rand(@kernel.concl(hfree)))
        seq([
          @tactics.exists_tac(witness),
          @tactics.accept_tac(@bool.conj(hfree, after)),
        ])
      })(free)
    }),
  ]))
  let optget = () => @tactics.prove(@common.tm(
    "∀ optarg : Option[Positive], ∀ rs : \{tailcall_regset_type}, ∀ rs' : \{tailcall_regset_type}, regs_lessdef(rs, rs') → val_lessdef(regmap_optget(optarg, Vundef, rs), regmap_optget(optarg, Vundef, rs'))",
  ), seq([
    gens, cases_on("optarg", "Option[Positive]", "option"),
    rw([thm("regs_lessdef"), thm("regmap_optget"), @bool.conjunct2(thm("val_lessdef_rules"))]),
    meson([]),
  ]))
  let move_eval = () => @tactics.prove(@common.tm(
    "∀ ge : Genv[Fundef[Rtl_function], Unit], ∀ sp : Val, ∀ rs : \{tailcall_regset_type}, ∀ r : Positive, ∀ m : Mem, eval_operation(ge, sp, Omove, MAP((x : Positive) => pmap_get(x, rs), CONS(r, NIL)), m) == SOME(pmap_get(r, rs))",
  ), rw([thm("eval_operation"), thm("eval_operation_with_symbols"), @lists.thm("MAP")]))
  let match_intermediate = seq([
    @tactics.match_mp_tac(states[3]),
    tailcall_assume_head("tailcall_is_return_spec", h => seq([
      @tactics.exists_tac(@kernel.rand(@kernel.concl(h))),
      asm_rw([thm("pmap_gss")]),
    ])),
  ])
  let stutter = (decrease : @tactics.Tactic) =>
    seq([@tactics.disj2_tac, rw(measure), @tactics.thenl(
      @tactics.conj_tac, @list.List([decrease, match_intermediate]),
    )])
  let source = "rtl_step(genv_globalenv(p), s1, t, s2)"
  let target = "rtl_step(genv_globalenv(tp), u1, t, u2)"
  lemma(
    "tailcall_transf_step_correct",
    tailcall_context +
    "(∀ s1 : Rtl_state, ∀ t : List[Event], ∀ s2 : Rtl_state, \{source} → (∀ u1 : Rtl_state, tailcall_match_states(s1, u1) → ((∃ u2 : Rtl_state, \{target} && tailcall_match_states(s2, u2)) || (tailcall_measure(s2) < tailcall_measure(s1) && t == NIL && tailcall_match_states(s2, u1)))))",
    seq([
      gens, @tactics.disch_then(h => {
        let sym = @drule.match_mp(thm("tailcall_symbols_preserved"))(h)
        let eval_op = @drule.match_mp(thm("eval_operation_preserved"))(sym)
        let eval_addr = @drule.match_mp(thm("eval_addressing_preserved"))(sym)
        let builtins = @drule.match_mp(thm("eval_builtin_args_preserved"))(sym)
        let senv = @drule.match_mp(thm("tailcall_senv_preserved"))(h)
        let find = @drule.match_mp(thm("tailcall_find_function_translated"))(h)
        let external_at = @tactics.first_assum(call => {
          let (head, args) = @basics.strip_comb(@kernel.concl(call))
          guard tailcall_head("external_call", head) else { raise Failure("expected external call") }
          let ef = args.to_array()[0]
          let (_, envs) = @basics.strip_comb(@kernel.concl(senv))
          let rule = @bool.ispecl(@list.List([ef] + envs.to_array()), thm("external_call_symbols_preserved"))
          @tactics.assume_tac(@drule.match_mp(@drule.match_mp(rule)(senv))(call))
        })
        let callee = tailcall_apply_facts(find, 2, found => {
          let target_fd = @kernel.rand(@kernel.rand(@kernel.concl(found)))
          let fd = @kernel.rand(target_fd)
          seq([
            @tactics.assume_tac(found),
            @tactics.assume_tac(@bool.ispec(fd, thm("tailcall_sig_preserved"))),
          ])
        })
        let simulate_one = (i : Int, related : Int, facts : Array[@kernel.Thm]) =>
          seq([@tactics.disj1_tac, meson([steps[i], states[related]] + facts)])
        let run_op = seq([
          transformed, registers,
          tailcall_apply_facts(thm("eval_operation_lessdef"), 3,
            rew_assume([@equal.gsym(eval_op)], @tactics.strip_assume_tac)),
          simulate_one(1, 0, [thm("set_reg_lessdef")]),
        ])
        let run_load = seq([
          transformed, registers, obtain("eval_addressing_lessdef", 2),
          obtain("mem_loadv_extends", 3), asm_rw([]),
          simulate_one(2, 0, [eval_addr, thm("set_reg_lessdef")]),
        ])
        let run_store = seq([
          transformed, registers, obtain("eval_addressing_lessdef", 2),
          @tactics.first_assum(hstore => {
            let lhs = @kernel.dest_eq(@kernel.concl(hstore)).0
            guard tailcall_head("mem_storev", lhs) else {
              raise Failure("expected source store")
            }
            let (_, args) = @basics.strip_comb(lhs)
            reg_read_at(args.to_array()[3], h => @tactics.assume_tac(h))
          }),
          obtain("mem_storev_extends", 4), simulate_one(3, 0, [eval_addr]),
        ])
        let call_witness = (stack : String, arg_regs : String, memory : @kernel.Term) => {
          let rs = tailcall_regset_type
          let args = "MAP((r : Positive) => pmap_get(r, (rs'' : \{rs})), (\{arg_regs} : List[Positive]))"
          let result = @common.tm(
            "Callstate(\{stack}, tailcall_transf_fundef((fd : Fundef[Rtl_function])), \{args}, (callee_memory : Mem))",
          )
          @tactics.exists_tac(@kernel.vsubst(
            @list.List([(memory, @common.tm("(callee_memory : Mem)"))]), result,
          ))
        }
        let call_diagram = (rule : @kernel.Thm, frame : @kernel.Thm, ros : String) => {
          @tactics.thenl(@tactics.conj_tac, @list.List([
            seq([
              @tactics.match_mp_tac(rule),
              @tactics.exists_tac(@common.tm("(\{ros} : Sum[Positive, Positive])")),
              @tactics.exists_tac(@common.tm("rtl_funsig((fd : Fundef[Rtl_function]))")),
              asm_rw([]),
            ]),
            seq([
              @tactics.match_mp_tac(states[1]),
              @tactics.thenl(@tactics.conj_tac, @list.List([
                seq([@tactics.match_mp_tac(frame), asm_rw([])]),
                asm_rw([]),
              ])),
            ]),
          ]))
        }
        let run_call = seq([
          callee, registers,
          @tactics.thenl(transformed, @list.List([
            seq([
              tailcall_apply_facts(free_empty_right(), 1, h => {
                let free = @bool.ispec(@common.tm("(sp' : Positive)"), h)
                @tactics.choose_then(freed => {
                  let eq = @bool.conjunct1(freed)
                  let memory = @kernel.rand(@kernel.rand(@kernel.concl(eq)))
                  seq([
                    @tactics.strip_assume_tac(freed),
                    @tactics.disj1_tac,
                    call_witness("(s'' : List[Rtl_stackframe])", "args'", memory),
                    call_diagram(with_function(steps[5]), frames[2], "ros'"),
                  ])
                })(free)
              }),
            ]),
            seq([
              @tactics.disj1_tac,
              call_witness(
                "CONS(Stackframe(res, tailcall_transf_function((f' : Rtl_function)), Vptr(sp', integers_zero), pc1, rs''), (s'' : List[Rtl_stackframe]))",
                "args", @common.tm("(m'' : Mem)"),
              ),
              call_diagram(steps[4], frames[1], "ros"),
            ]),
          ])),
        ])
        let run_tail = seq([
          callee, registers, transformed, obtain("mem_free_parallel_extends", 2),
          @tactics.disj1_tac, meson([with_function(steps[5]), states[1]]),
        ])
        let run_builtin = seq([
          transformed, reg_read, obtain("eval_builtin_args_lessdef", 3),
          tailcall_apply_facts(builtins, 1, h => @tactics.assume_tac(h)),
          obtain("external_call_mem_extends", 3), external_at,
          simulate_one(6, 0, [thm("set_res_lessdef")]),
        ])
        let run_cond = seq([
          transformed, registers, obtain("eval_condition_lessdef", 3), simulate_one(7, 0, []),
        ])
        let run_jump = seq([
          transformed,
          @tactics.first_assum(hread => {
            let lhs = @kernel.dest_eq(@kernel.concl(hread)).0
            guard tailcall_head("pmap_get", lhs) else {
              raise Failure("expected source jump index")
            }
            reg_read_at(lhs, h => {
              let same = @simp.rewrite_rule(@list.List([
                hread, thm("val_lessdef_iff"), @equal.gsym(@ind_types.distinctness("val")),
              ]))(h)
              @tactics.assume_tac(@equal.sym(same))
            })
          }),
          simulate_one(8, 0, []),
        ])
        let run_return = seq([
          transformed, obtain("mem_free_parallel_extends", 2), @tactics.disj1_tac,
          meson([with_function(steps[9]), states[2], optget()]),
        ])
        let run_internal = seq([
          rw([fundef_eq()]),
          obtain("has_argtype_list_lessdef", 2),
          tailcall_apply_facts(thm("mem_alloc_extends"), 2, extended => {
            let bounds = @bool.ispecl(@list.List([
              @common.tm("int_of_num(0)"), @common.tm("rtl_fn_stacksize((f : Rtl_function))"),
            ]), extended)
            let allocated = @simp.rewrite_rule(@list.List([
              @int.int_arith(@common.tm("∀ x : Int, x <= x")),
            ]))(bounds)
            @tactics.strip_assume_tac(allocated)
          }),
          @tactics.disj1_tac,
          meson([with_function(steps[10]), states[0], thm("tailcall_regs_lessdef_init_regs")]),
        ])
        let run_external = seq([
          rw([fundef_eq()]), obtain("external_call_mem_extends", 3), external_at, simulate_one(11, 2, []),
        ])
        let run_resume = @tactics.thenl(
          tailcall_assume_head("tailcall_match_stackframes",
            tailcall_inversion("tailcall_match_stackframes", states_eq)),
          @list.List([
            simulate_one(12, 0, [thm("set_reg_lessdef")]),
            stutter(seq([
              @tactics.match_mp_tac(pop_lt()),
              rw([@simp.rewrite_rule(@list.List([thm("tailcall_niter")]))(thm("tailcall_return_measure_bounds"))]),
            ])),
          ]),
        )
        let skipped_nop = seq([invert_return, stutter(meson([add_lt]))])
        let skipped_move = seq([
          invert_return,
          @tactics.first_assum(ev => {
            let lhs = @kernel.dest_eq(@kernel.concl(ev)).0
            guard tailcall_head("eval_operation", lhs) else { raise Failure("expected move evaluation") }
            @tactics.strip_assume_tac(@simp.rewrite_rule(@list.List([
              move_eval(), @ind_types.injectivity("option"),
            ]))(ev))
          }),
          subst_vars(), stutter(meson([add_lt])),
        ])
        let skipped_return = seq([
          invert_return, obtain("mem_free_left_extends", 2),
          @tactics.disj2_tac, rw(measure + [thm("regmap_optget")]),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            meson([ret_lt]),
            meson([states[2], @bool.conjunct2(thm("val_lessdef_rules"))]),
          ])),
        ])
        let synchronized = [
          seq([transformed, simulate_one(0, 0, [])]), run_op, run_load, run_store,
          run_call, run_tail, run_builtin, run_cond, run_jump, run_return,
          run_internal, run_external, run_resume,
        ]
        let cases = synchronized.mapi((i, normal) => {
          let invert = @tactics.disch_then(tailcall_inversion(
            "tailcall_match_states", states_eq + [fundef_eq()],
          ))
          let branches = if i < 10 {
            let skipped = match i {
              0 => skipped_nop
              1 => skipped_move
              9 => skipped_return
              _ => invert_return
            }
            [normal, skipped]
          } else {
            [normal]
          }
          seq([gens, @tactics.thenl(invert, @list.List(branches))])
        })
        @tactics.thenl(
          seq([gens, @tactics.disch_then(tailcall_inversion("rtl_step", []))]),
          @list.List(cases),
        )
      }),
    ]),
  )
}

///|
fn prove_tailcall_program_correct() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let states = @bool.conjuncts_rule(thm("tailcall_match_states_rules")).to_array()
  let nil_frames = @bool.conjunct1(thm("tailcall_match_stackframes_rules"))
  lemma(
    "tailcall_transf_initial_states",
    tailcall_context +
    "(∀ s1 : Rtl_state, rtl_initial_state(p, s1) → (∃ s2 : Rtl_state, rtl_initial_state(tp, s2) && tailcall_match_states(s1, s2)))",
    seq([
      gens, @tactics.disch_then(h => {
        let matched = @simp.rewrite_rule(@list.List([thm("tailcall_match_prog")]))(h)
        let main = @drule.match_mp(thm("match_program_main"))(matched)
        let inits = @drule.match_mp(thm("genv_init_mem_transf"))(matched)
        let symbols = @drule.match_mp(thm("tailcall_symbols_preserved"))(h)
        let ptrs = @drule.match_mp(thm("tailcall_funct_ptr_translated"))(h)
        seq([
          gens, rw([thm("rtl_initial_state_cases")]),
          @tactics.disch_then(@tactics.strip_assume_tac), subst_vars(),
          @simp.asm_rewrite_tac(@list.List([main, symbols])),
          meson([
            inits, ptrs, thm("tailcall_sig_preserved"), states[1], nil_frames,
            @bool.conjunct1(thm("val_lessdef_list_rules")), thm("mem_extends_refl"),
          ]),
        ])
      }),
    ]),
  )
  lemma(
    "tailcall_transf_final_states",
    "∀ s1 : Rtl_state, ∀ s2 : Rtl_state, ∀ r : Word[32], tailcall_match_states(s1, s2) → rtl_final_state(s1, r) → rtl_final_state(s2, r)",
    seq([
      gens, @tactics.disch_tac,
      @tactics.disch_then(tailcall_inversion("rtl_final_state", [])),
      tailcall_assume_head("tailcall_match_states",
        tailcall_inversion("tailcall_match_states", tailcall_constructor_rules(["rtl_state"])),
      ),
      tailcall_assume_head("tailcall_match_stackframes",
        tailcall_inversion("tailcall_match_stackframes", tailcall_constructor_rules(["list"])),
      ),
      rw([thm("rtl_final_state_cases")]), strip,
      meson([thm("val_lessdef_iff"), @ind_types.distinctness("val")]),
    ]),
  )
  let unfold = [
    thm("rtl_semantics"), thm("smallstep_semantics"), thm("smallstep_semantics_gen"),
    thm("smallstep_run"), thm("smallstep_initial_state"), thm("smallstep_final_state"),
    thm("smallstep_step"), thm("smallstep_globalenv"), thm("smallstep_symbolenv"),
    thm("e0"),
  ]
  let prog = tailcall_program_type
  let diagram = @bool.ispecl(@list.List([
    @common.tm("rtl_semantics((p : \{prog}))"),
    @common.tm("rtl_semantics((tp : \{prog}))"),
    @common.tm("tailcall_match_states"),
  ]), thm("smallstep_forward_simulation_opt"))
  lemma(
    "tailcall_transf_program_correct",
    tailcall_context + "smallstep_forward_simulation(rtl_semantics(p), rtl_semantics(tp))",
    seq([
      gens, @tactics.disch_then(h => {
        let senv = @simp.rewrite_rule(@list.List([thm("senv_equiv")]))(
          @drule.match_mp(thm("tailcall_senv_preserved"))(h),
        )
        let public_symbols = @bool.conjunct1(@bool.conjunct2(senv))
        let initial = @drule.match_mp(thm("tailcall_transf_initial_states"))(h)
        let steps = @drule.match_mp(thm("tailcall_transf_step_correct"))(h)
        let mut applied = @simp.rewrite_rule(@list.List(unfold))(diagram)
        for premise in [public_symbols, initial, thm("tailcall_transf_final_states")] {
          applied = @drule.match_mp(applied)(premise)
        }
        let measured = @bool.ispec(@common.tm("tailcall_measure"), applied)
        seq([rw(unfold), @tactics.accept_tac(@drule.match_mp(measured)(steps))])
      }),
    ]),
  )
}
