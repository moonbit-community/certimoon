// CompCert's backend/Linearizeproof.v (v3.18), simulation and measure.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. The match relations carry the oracle explicitly. The local
// proof tactics construct Linear successor states and use the matching rule
// for each source step. The internal and external fundef inversions replace
// Coq's monadInv.

///|
fn define_linearize_states() -> Unit raise {
  let oracle = linearize_oracle
  let frames = "linearize_match_stackframes(enumerate_aux)"
  let stacks = "list_forall2(\{frames}, s, ts)"
  let tf = "linearize_transf_function(enumerate_aux, f) == OK(tf)"
  let reached = "pmap_get(pc, linearize_reachable(f)) == T"
  let successors = "(∀ pc : Positive, MEM(pc, ltl_successors_block(bb)) → \{reached})"
  let tail = "is_tail(c, linear_fn_code(tf))"
  let code = "linearize_linearize_block(bb, c)"
  relation("linearize_match_stackframes", "(\{oracle}, Ltl_stackframe, Linear_stackframe) -> Bool", [
    "\{tf} && \{successors} && \{tail} → linearize_match_stackframes(enumerate_aux, Ltl_Stackframe(f, sp, ls, bb), Linear_Stackframe(tf, sp, ls, \{code}))",
  ])
  relation("linearize_match_states", "(\{oracle}, Ltl_state, Linear_state) -> Bool", [
    "\{stacks} && \{tf} && \{reached} && \{tail} → linearize_match_states(enumerate_aux, Ltl_State(s, f, sp, pc, ls, m), Linear_State(ts, tf, sp, linearize_add_branch(pc, c), ls, m))",
    "\{stacks} && \{tf} && \{reached} && eval_condition(cond, ltl_reglist(ls, args), m) == SOME(T) → linearize_match_states(enumerate_aux, Ltl_State(s, f, sp, pc, ltl_undef_regs(destroyed_by_cond(cond), ls), m), Linear_State(ts, tf, sp, CONS(Linear_Lcond(cond, args, pc), c), ls, m))",
    "\{stacks} && \{tf} && \{reached} && ls(R(arg)) == Vint(n) && list_nth_z(tbl, integers_unsigned(n)) == SOME(pc) → linearize_match_states(enumerate_aux, Ltl_State(s, f, sp, pc, ltl_undef_regs(destroyed_by_jumptable, ls), m), Linear_State(ts, tf, sp, CONS(Linear_Ljumptable(arg, tbl), c), ls, m))",
    "\{stacks} && \{tf} && \{successors} && \{tail} → linearize_match_states(enumerate_aux, Ltl_Block(s, f, sp, bb, ls, m), Linear_State(ts, tf, sp, \{code}, ls, m))",
    "\{stacks} && linearize_transf_fundef(enumerate_aux, fd) == OK(tfd) → linearize_match_states(enumerate_aux, Ltl_Callstate(s, fd, ls, m), Linear_Callstate(ts, tfd, ls, m))",
    "\{stacks} → linearize_match_states(enumerate_aux, Ltl_Returnstate(s, ls, m), Linear_Returnstate(ts, ls, m))",
  ])
  def("linearize_measure",
    (
      #|linearize_measure(Ltl_State(s, f, sp, pc, ls, m)) == 0 &&
      #|linearize_measure(Ltl_Block(s, f, sp, bb, ls, m)) == 1 &&
      #|linearize_measure(Ltl_Callstate(s, fd, ls, m)) == 0 &&
      #|linearize_measure(Ltl_Returnstate(s, ls, m)) == 0
    ))
}

///|
fn prove_linearize_parent_locset() -> Unit raise {
  lemma("linearize_match_parent_locset",
    linearize_oracle_arg + "∀ s : List[Ltl_stackframe], ∀ ts : List[Linear_stackframe], list_forall2(linearize_match_stackframes(enumerate_aux), s, ts) → linear_parent_locset(ts) == ltl_parent_locset(s)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      cases_on("s", "List[Ltl_stackframe]", "list"),
      rw([thm("list_forall2_nil_l"), thm("list_forall2_cons_l")]),
      @tactics.disch_then(@tactics.strip_assume_tac), subst_vars(),
      @tactics.try_tac(tailcall_assume_head("linearize_match_stackframes",
        tailcall_inversion("linearize_match_stackframes", []))),
      rw([thm("linear_parent_locset"), thm("ltl_parent_locset")]),
    ]))
}

///|
fn linearize_args(term : @kernel.Term) -> Array[@kernel.Term] {
  @basics.strip_comb(term).1.to_array()
}

///|
fn linearize_mk(name : String, args : Array[@kernel.Term]) -> @kernel.Term raise {
  args.fold(init=@common.tm(name), (f, x) => @basics.mk_icomb(f, x))
}

///|
fn linearize_equation(name : String, next : @tactics.ThmTactic) -> @tactics.Tactic {
  g => {
    let h = g.0.iter().find_first(pair =>
      tailcall_head(name, @equal.lhand(@kernel.concl(pair.1))) catch { _ => false },
    )
    guard h is Some((_, equation)) else { raise Failure("expected equation for " + name) }
    next(equation)(g)
  }
}

///|
fn prove_linearize_step() -> Unit raise {
  let tm = @common.tm
  let mk = linearize_mk
  let args = linearize_args
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let asm_rw = kildall_asm_rw
  let rewrite = (rules : Array[@kernel.Thm], fact : @kernel.Thm) =>
    @simp.rewrite_rule(@list.List(rules))(fact)
  let steps = @bool.conjuncts_rule(thm("linear_step_rules")).to_array()
  let states = @bool.conjuncts_rule(thm("linearize_match_states_rules")).to_array()
  let frame = thm("linearize_match_stackframes_rules")
  let stacks = @bool.conjunct2(thm("list_forall2_rules"))
  let plus_one = thm("smallstep_plus_one")
  let block = thm("linearize_linearize_block")
  let successors = thm("ltl_successors_block")
  let parent = thm("linearize_match_parent_locset")
  let size = thm("linearize_stacksize_preserved")
  let signature = thm("linearize_sig_preserved")
  let find_tail = thm("linearize_is_tail_find_label")
  let block_tail = thm("linearize_is_tail_lin_block")
  let add_tail = thm("linearize_is_tail_add_branch")
  let tails = @bool.conjuncts_rule(thm("is_tail_rules")).to_array()
  let inversion = thm("linearize_transf_function_inv")
  let fundef_rules = [thm("linearize_transf_fundef"), thm("transf_partial_fundef")]
  let res_inj = @ind_types.injectivity("res")
  let mem = @lists.thm("MEM")
  let measure = rw([thm("linearize_measure"), @calc_num.num_reduce_conv(tm("0 < 1"))])
  let transfers = [thm("destroyed_by_cond"), thm("ltl_undef_regs")]
  let invert_match = tailcall_inversion("linearize_match_states", tailcall_constructor_rules(["ltl_state"]))
  let from = "ltl_step(genv_globalenv(p), s1, t, s2)"
  let related = (s : String, u : String) => "linearize_match_states(enumerate_aux, \{s}, \{u})"
  let plus = "smallstep_plus(linear_step, genv_globalenv(tp), u1, t, u2)"
  lemma("linearize_transf_step_correct",
    linearize_context + (
      $|(∀ s1 : Ltl_state, ∀ t : List[Event], ∀ s2 : Ltl_state, \{from} →
      $| (∀ u1 : Linear_state, \{related("s1", "u1")} →
      $|  (∃ u2 : Linear_state, \{plus} && \{related("s2", "u2")}) ||
      $|  (linearize_measure(s2) < linearize_measure(s1) && t == NIL && \{related("s2", "u1")})))
    ),
    seq([
      gens, @tactics.disch_then(hprog => {
        let preserve = (name : String) => @drule.match_mp(thm("linearize_" + name))(hprog)
        let sym = preserve("symbols_preserved")
        let eval_op = @drule.match_mp(thm("eval_operation_preserved"))(sym)
        let eval_addr = @drule.match_mp(thm("eval_addressing_preserved"))(sym)
        let builtins = @drule.match_mp(thm("eval_builtin_args_preserved"))(sym)
        let senv = preserve("senv_preserved")
        let find_fn = preserve("find_function_translated")
        let ext = tailcall_assume_head("external_call", call => {
          let rule = @bool.ispecl(@list.List([args(@kernel.concl(call))[0]] + args(@kernel.concl(senv))),
            thm("external_call_symbols_preserved"))
          @tactics.assume_tac(@drule.match_mp(@drule.match_mp(rule)(senv))(call))
        })
        let tp = args(@kernel.concl(hprog))[2]
        let tge = mk("genv_globalenv", [tp])
        let target_step = (rule : Int, rules : Array[@kernel.Thm], facts : Array[@kernel.Thm]) =>
          seq([
            @tactics.match_mp_tac(plus_one), rw(rules),
            @tactics.orelse_tac(@tactics.match_accept_tac(steps[rule]), g => @tactics.match_mp_tac(steps[rule])(g)),
            asm_rw(rules), op_meson(facts),
          ])
        let drop_states = seq([
          @tactics.remove_then("source", _ => @tactics.all_tac),
          @tactics.remove_then("target", _ => @tactics.all_tac),
        ])
        let progress = (witness : @kernel.Term, step : @tactics.Tactic, matching : @tactics.Tactic) =>
          seq([
            drop_states, @tactics.disj1_tac, @tactics.exists_tac(witness),
            @tactics.thenl(@tactics.conj_tac, @list.List([step, matching])),
          ])
        let match_rule = (i : Int, facts : Array[@kernel.Thm]) =>
          seq([
            if i == 1 {
              seq([rw(transfers), @tactics.match_mp_tac(rewrite(transfers, states[i]))])
            } else {
              @tactics.match_mp_tac(states[i])
            },
            asm_rw([successors, mem] + transfers), op_meson(facts),
          ])
        let silent = (i : Int, facts : Array[@kernel.Thm]) =>
          seq([drop_states, @tactics.disj2_tac, measure, match_rule(i, facts)])
        // Inspect the source transition and the matching target after inversion.
        // Substitution keeps these two labelled facts synchronized with the goal.
        let with_states = (next : (Array[@kernel.Term], Array[@kernel.Term], Array[@kernel.Term]) -> @tactics.Tactic raise) =>
          @tactics.use_then("source", h => @tactics.use_then("target", hu => {
            let ltl = args(@kernel.concl(h))
            let linear = args(@kernel.concl(hu))
            next(args(ltl[1]), args(ltl[3]), args(linear[2]))
          }))
        let falling = (rule : Int, rules : Array[@kernel.Thm], facts : Array[@kernel.Thm]) =>
          with_states((_, after, before) => {
            let continuation = @kernel.rand(before[3])
            let code = mk("linearize_linearize_block", [after[3], continuation])
            let witness = mk("Linear_State", [before[0], before[1], before[2], code, after[4], after[5]])
            progress(witness, target_step(rule, rules, facts), match_rule(3, []))
          })
        let start = (kind : Int) => with_states((before, after, target) => {
          let pc = before[3]
          linearize_equation("linearize_transf_function", ht => {
            let lookup = @drule.match_mp(thm("linearize_find_label_lin"))(ht)
            let hf = args(@equal.lhand(@kernel.concl(ht)))
            let reach = mk("pmap_get", [pc, mk("linearize_reachable", [hf[1]])])
            let reach = @basics.mk_eq(reach, tm("T"))
            @tactics.thenl(@tactics.subgoal_then(reach, h => @tactics.label_tac("reached", h)), @list.List([
              asm_rw([]),
              linearize_equation("ptree_get", hcode => @tactics.use_then("reached", hr => {
                let found = @drule.match_mp(@drule.match_mp(lookup)(hcode))(hr)
                @tactics.choose_then(hlabel => {
                  let code = @kernel.rand(@kernel.rand(@kernel.concl(hlabel)))
                  let witness = mk("Linear_State", [target[0], target[1], target[2], code, after[4], after[5]])
                  let step = if kind == 0 {
                    let k = @kernel.rand(target[3])
                    let initial = @bool.ispecl(@list.List([
                      hf[0], tp, pc, code, k, target[0], hf[1], target[1], target[2], target[4], target[5],
                    ]), thm("linearize_add_branch_correct"))
                    let initial = @bool.mp(initial, ht)
                    tailcall_assume_head("is_tail", tail =>
                      @tactics.accept_tac(@bool.mp(@bool.mp(initial, tail), hlabel)),
                    )
                  } else if kind == 1 {
                    target_step(10, [hlabel], [])
                  } else {
                    linearize_equation("list_nth_z", nth => {
                      let n = @kernel.rand(@kernel.rand(@equal.lhand(@kernel.concl(nth))))
                      seq([
                        @tactics.match_mp_tac(plus_one), @tactics.match_mp_tac(steps[12]),
                        @tactics.exists_tac(n), @tactics.exists_tac(pc), asm_rw([hlabel]),
                      ])
                    })
                  }
                  let bb = @kernel.rand(@kernel.rand(@kernel.concl(hcode)))
                  let next = @basics.genvar(@kernel.type_of(pc))
                  let successor = @bool.ispecl(@list.List([hf[1], pc, next, bb]),
                    thm("linearize_reachable_successors"))
                  let successor = @bool.mp(successor, hcode)
                  let member_of_block = @basics.dest_imp(@kernel.concl(successor)).0
                  let successor = @bool.mp(@bool.mp(successor, @kernel.assume_rule(member_of_block)), hr)
                  let all_successors = @bool.gen(next, @bool.disch(member_of_block, successor))
                  let suffix = @drule.match_mp(block_tail)(@drule.match_mp(find_tail)(hlabel))
                  let related = tailcall_assume_head("list_forall2", hstack =>
                    seq([
                      @tactics.match_mp_tac(states[3]),
                      @tactics.accept_tac(@bool.conj(hstack, @bool.conj(ht, @bool.conj(all_successors, suffix)))),
                    ]),
                  )
                  progress(witness, step, related)
                })(found)
              })),
            ]))
          })
        })
        let with_callee = (next : (@kernel.Term, @kernel.Thm, @kernel.Thm) -> @tactics.Tactic raise) =>
          linearize_equation("ltl_find_function", h => @tactics.choose_then(pair => {
            let (lookup, transf) = @bool.conj_pair(pair)
            let callee = @kernel.rand(@kernel.rand(@kernel.concl(lookup)))
            next(callee, lookup, transf)
          })(@drule.match_mp(find_fn)(h)))
        let call = with_callee((callee, lookup, transf) => with_states((before, after, target) => {
          let rest = @kernel.rand(before[3])
          let code = mk("linearize_linearize_block", [rest, @kernel.rand(target[3])])
          let save = mk("Linear_Stackframe", [target[1], target[2], target[4], code])
          let stack = @lists.mk_cons(save, target[0])
          let next = mk("Linear_Callstate", [stack, callee, after[2], after[3]])
          let sig = @drule.match_mp(signature)(transf)
          progress(next, target_step(5, [lookup, sig], []), match_rule(4, [frame, stacks, transf]))
        }))
        let ret_or_tail = (tailcall : Bool) => tailcall_assume_head("list_forall2", hs => {
          let locations = @drule.match_mp(parent)(hs)
          linearize_equation("linearize_transf_function", hfun => {
            let stacksize = @drule.match_mp(size)(hfun)
            if tailcall {
              with_callee((callee, lookup, transf) => with_states((_, after, target) => {
                let next = mk("Linear_Callstate", [target[0], callee, after[2], after[3]])
                let sig = @drule.match_mp(signature)(transf)
                progress(next, target_step(6, [locations, stacksize, sig, lookup], []),
                  match_rule(4, [transf]))
              }))
            } else {
              with_states((_, after, target) => {
                let rs = mk("ltl_return_regs", [mk("linear_parent_locset", [target[0]]), target[4]])
                let next = mk("Linear_Returnstate", [target[0], rs, after[2]])
                progress(next, target_step(13, [stacksize], []), seq([rw([locations]), match_rule(5, [])]))
              })
            }
          })
        })
        let condition = with_states((before, _, target) => {
          let instruction = @equal.lhand(before[3])
          let cs = args(instruction)
          let code = @kernel.rand(target[3])
          let starts = mk("linearize_starts_with", [cs[2], code])
          linearize_equation("eval_condition", hcond => {
            let value = @kernel.rand(@kernel.rand(@kernel.concl(hcond)))
            let flipped = @bool.ispecl(@list.List(args(@equal.lhand(@kernel.concl(hcond)))),
              thm("eval_negate_condition"))
            let flipped = rewrite([hcond, thm("option_map")], flipped)
            let cases = (negated : Bool) => {
              let fall = if negated { cs[2] } else { cs[3] }
              let branch = mk("linearize_add_branch", [fall, code])
              let fallthrough = @tactics.use_then("source", h => {
                let after = args(args(@kernel.concl(h))[3])
                let next = mk("Linear_State", [target[0], target[1], target[2], branch, after[4], after[5]])
                progress(next, target_step(11, [flipped] + transfers, []), match_rule(0, []))
              })
              let taken = silent(1, [flipped])
              // The negated branch is taken precisely when the original test is false.
              if negated { [fallthrough, taken] } else { [taken, fallthrough] }
            }
            let split = (negated : Bool) => @tactics.thenl(
              @class.asm_cases_tac(value),
              @list.List(cases(negated).map(tac => seq([
                @tactics.rule_assum_tac(h => rewrite([thm("option_map")], h)),
                asm_rw([thm("option_map")]), tac,
              ]))),
            )
            @tactics.thenl(@class.asm_cases_tac(starts), @list.List([
              seq([asm_rw([]), split(true)]), seq([asm_rw([]), split(false)]),
            ]))
          })
        })
        let internal = linearize_equation("linearize_transf_fundef", hfd => {
          let internal = rewrite(fundef_rules, hfd)
          @tactics.choose_then(h => {
            let (hf, eq) = @bool.conj_pair(h)
            let eq = @equal.sym(rewrite([res_inj], eq))
            seq([
              @tactics.assume_tac(hf), @tactics.assume_tac(eq), subst_vars(),
              @tactics.choose_then(fields => with_states((_, after, before) => {
                let (enum_ok, shape) = @bool.conj_pair(fields)
                let tf = @kernel.rand(@kernel.rand(@kernel.concl(hf)))
                let b = @kernel.rand(@kernel.rand(@kernel.concl(enum_ok)))
                let code = mk("linearize_linearize_body", [after[1], b])
                let c = mk("linearize_add_branch", [after[3], code])
                let next = mk("Linear_State", [before[0], tf, after[2], c, after[4], after[5]])
                let stacksize = @drule.match_mp(size)(hf)
                let projection = rewrite([thm("linear_fn_code")], @equal.ap_term(tm("linear_fn_code"), shape))
                let entry = @bool.ispecl(@list.List([
                  tge, before[0], tf, before[2], before[3], after[4], after[5], @equal.lhand(after[2]),
                ]), steps[14])
                let entry = rewrite([projection, stacksize], entry)
                progress(next,
                  seq([@tactics.match_mp_tac(plus_one), @tactics.match_mp_tac(entry), asm_rw([])]),
                  match_rule(0, [thm("linearize_reachable_entrypoint"), add_tail, tails[0], projection]))
              }))(@drule.match_mp(inversion)(hf)),
            ])
          })(@drule.match_mp(thm("bind_inversion"))(internal))
        })
        let external = linearize_equation("linearize_transf_fundef", hd => {
          let fd = rewrite(fundef_rules + [res_inj], hd)
          seq([
            @tactics.assume_tac(fd), subst_vars(), ext,
            with_states((_, after, before) => {
              let next = mk("Linear_Returnstate", [before[0], after[1], after[2]])
              progress(next, target_step(15, [], []), match_rule(5, []))
            }),
          ])
        })
        let resume_call = seq([
          tailcall_assume_head("list_forall2", hs =>
            @tactics.strip_assume_tac(rewrite([thm("list_forall2_cons_l")], hs))),
          tailcall_assume_head("linearize_match_stackframes",
            tailcall_inversion("linearize_match_stackframes", [@ind_types.injectivity("ltl_stackframe")])),
          with_states((_, after, before) => {
            let top = args(@equal.lhand(before[0]))
            let next = mk("Linear_State", [@kernel.rand(before[0]), top[0], top[1], top[3], after[4], after[5]])
            progress(next, target_step(16, [], []), match_rule(3, []))
          }),
        ])
        let cases = [
          @tactics.all_tac,
          falling(2, [eval_op], []), falling(3, [eval_addr], []),
          falling(0, [], []), falling(1, [], []), falling(4, [eval_addr], []),
          call, ret_or_tail(true), seq([ext, falling(7, [], [builtins])]),
          silent(0, []), condition, silent(2, [thm("list_nth_z_in")]),
          ret_or_tail(false), internal, external, resume_call,
        ]
        let invert_target = @tactics.disch_then(h => seq([
          @tactics.label_tac("target", h), invert_match(h),
        ]))
        seq([
          gens,
          @tactics.disch_then(h => seq([
            @tactics.label_tac("source", h),
            @tactics.thenl(tailcall_inversion("ltl_step", [])(h),
              @list.List(cases.mapi((i, tactic) => g => {
                let tac = if i == 0 {
                  seq([gens, @tactics.thenl(invert_target, @list.List([start(0), start(1), start(2)]))])
                } else {
                  seq([
                    gens, invert_target, rw([block]),
                    @tactics.rule_assum_tac(h => rewrite([successors, mem], h)),
                    tactic,
                  ])
                }
                tac(g) catch {
                  error => raise Failure("LTL step rule " + i.to_string() + ": " + error.to_string())
                }
              })),
            ),
          ])),
        ])
      }),
    ]))
}

///|
fn prove_linearize_program_correct() -> Unit raise {
  let tm = @common.tm
  let mk = linearize_mk
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let asm_rw = kildall_asm_rw
  let states = @bool.conjuncts_rule(thm("linearize_match_states_rules")).to_array()
  let nil_frames = @bool.conjunct1(thm("list_forall2_rules"))
  lemma("linearize_transf_initial_states",
    linearize_context + (
      #|(∀ s1 : Ltl_state, ltl_initial_state(p, s1) →
      #| (∃ s2 : Linear_state, linear_initial_state(tp, s2) && linearize_match_states(enumerate_aux, s1, s2)))
    ),
    seq([
      gens, @tactics.disch_then(h => {
        let matched = @simp.rewrite_rule(@list.List([thm("linearize_match_prog")]))(h)
        let main = @drule.match_mp(thm("match_program_main"))(matched)
        let matching = @simp.rewrite_rule(@list.List([thm("match_program")]))(matched)
        let init = @drule.match_mp(thm("genv_init_mem_match"))(matching)
        let symbols = @drule.match_mp(thm("linearize_symbols_preserved"))(h)
        let ptrs = @drule.match_mp(thm("linearize_function_ptr_translated"))(h)
        seq([
          gens, @tactics.disch_then(tailcall_inversion("ltl_initial_state", [])),
          linearize_equation("genv_find_funct_ptr", hptr =>
            @tactics.choose_then(found => {
              let (target_pointer, transformed) = @bool.conj_pair(found)
              let tf = @kernel.rand(@kernel.rand(@kernel.concl(target_pointer)))
              let signature = @drule.match_mp(thm("linearize_sig_preserved"))(transformed)
              let b = @kernel.rand(@equal.lhand(@kernel.concl(hptr)))
              linearize_equation("genv_init_mem", hmem => {
                let memory = @kernel.rand(@kernel.rand(@kernel.concl(hmem)))
                let witness = mk("Linear_Callstate", [
                  tm("(NIL : List[Linear_stackframe])"), tf, tm("locmap_init(Vundef)"), memory,
                ])
                let target_mem = @drule.match_mp(init)(hmem)
                seq([
                  @tactics.exists_tac(witness),
                  @tactics.thenl(@tactics.conj_tac, @list.List([
                    seq([
                      @tactics.match_mp_tac(thm("linear_initial_state_rules")),
                      @tactics.exists_tac(b),
                      asm_rw([main, symbols, target_pointer, target_mem, signature]),
                    ]),
                    seq([@tactics.match_mp_tac(states[4]), rw([nil_frames, transformed])]),
                  ])),
                ])
              })
            })(@drule.match_mp(ptrs)(hptr)),
          ),
        ])
      }),
    ]))
  lemma("linearize_transf_final_states",
    linearize_oracle_arg + (
      #|∀ s1 : Ltl_state, ∀ s2 : Linear_state, ∀ r : Word[32],
      #|linearize_match_states(enumerate_aux, s1, s2) → ltl_final_state(s1, r) → linear_final_state(s2, r)
    ),
    seq([
      gens, @tactics.disch_tac,
      @tactics.disch_then(tailcall_inversion("ltl_final_state", [])),
      tailcall_assume_head("linearize_match_states",
        tailcall_inversion("linearize_match_states", tailcall_constructor_rules(["ltl_state"]))),
      tailcall_assume_head("list_forall2", h => seq([
        @tactics.subst1_tac(@simp.rewrite_rule(@list.List([thm("list_forall2_nil_l")]))(h)),
        @tactics.match_mp_tac(thm("linear_final_state_rules")), asm_rw([]),
      ])),
    ]))
  let unfold = [
    thm("ltl_semantics"), thm("linear_semantics"),
    thm("smallstep_semantics"), thm("smallstep_semantics_gen"),
    thm("smallstep_run"), thm("smallstep_plus_run"), thm("smallstep_initial_state"),
    thm("smallstep_final_state"), thm("smallstep_step"), thm("smallstep_globalenv"),
    thm("smallstep_symbolenv"), thm("e0"),
  ]
  let oracle = tm("(enumerate_aux : \{linearize_oracle})")
  let diagram = @bool.ispecl(@list.List([
    tm("ltl_semantics((p : Ltl_program))"), tm("linear_semantics((tp : Linear_program))"),
    mk("linearize_match_states", [oracle]),
  ]), thm("smallstep_forward_simulation_star"))
  lemma("linearize_transf_program_correct",
    linearize_context + "smallstep_forward_simulation(ltl_semantics(p), linear_semantics(tp))",
    seq([
      gens, @tactics.disch_then(h => {
        let preserved = @drule.match_mp(thm("linearize_senv_preserved"))(h)
        let senv = @simp.rewrite_rule(@list.List([thm("senv_equiv")]))(preserved)
        let public_symbols = @bool.conjunct1(@bool.conjunct2(senv))
        let initial = @drule.match_mp(thm("linearize_transf_initial_states"))(h)
        let final_states = @bool.ispec(oracle, thm("linearize_transf_final_states"))
        let steps = @drule.match_mp(thm("linearize_transf_step_correct"))(h)
        let mut applied = @simp.rewrite_rule(@list.List(unfold))(diagram)
        for premise in [public_symbols, initial, final_states] {
          applied = @drule.match_mp(applied)(premise)
        }
        let measured = @bool.ispec(tm("linearize_measure"), applied)
        seq([rw(unfold), @tactics.accept_tac(@drule.match_mp(measured)(steps))])
      }),
    ]))
}
