// CompCert's backend/Unusedglobproof.v (v3.18), lockstep simulation.
// The instruction rule using the transferred operands supplies the
// target step, with the injection from the corresponding state rule.

///|
fn unusedglob_conjoin(facts : Array[@kernel.Thm]) -> @kernel.Thm raise {
  let mut result = facts[facts.length() - 1]
  for i = facts.length() - 2; i >= 0; i = i - 1 {
    result = @bool.conj(facts[i], result)
  }
  result
}

///|
fn prove_unusedglob_step_support() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let apply = unusedglob_apply
  let z = unusedglob_zero
  let j = unusedglob_inj
  let rs = unusedglob_regset
  let used = unusedglob_set
  lemma(
    "unusedglob_stack_pointer_inject",
    "∀ j : \{j}, ∀ sp : Positive, ∀ tsp : Positive, j(sp) == SOME((tsp, \{z})) → val_inject(j, Vptr(sp, integers_zero), Vptr(tsp, integers_zero))",
    seq([
      gens, @tactics.disch_then(mapped => seq([
        rw([thm("val_inject_ptr_l")]), @tactics.exists_tac(tm("(tsp : Positive)")),
        @tactics.exists_tac(tm(z)),
        rw([mapped, @equal.gsym(thm("integers_zero")), thm("integers_add_zero")]),
      ])),
    ]),
  )
  lemma(
    "unusedglob_ref_instruction_kept",
    "∀ used : \{used}, ∀ f : Rtl_function, ∀ pc : Positive, ∀ i : Rtl_instruction, ptree_get(pc, rtl_fn_code(f)) == SOME(i) → (∀ id : Positive, unusedglob_ref_function(f, id) → unusedglob_kept(used, id)) → (∀ id : Positive, MEM(id, unusedglob_ref_instruction(i)) → unusedglob_kept(used, id))",
    seq([
      gens, @tactics.disch_then(code => @tactics.disch_then(kept => seq([
        @tactics.gen_tac, @tactics.disch_then(reference => {
          let id = @kernel.rand(@kernel.rator(@kernel.concl(reference)))
          seq([
            @tactics.match_mp_tac(@bool.spec(id, kept)), rw([thm("unusedglob_ref_function")]),
            @tactics.exists_tac(tm("(pc : Positive)")), @tactics.exists_tac(tm("(i : Rtl_instruction)")),
            rw([code, reference]),
          ])
        }),
      ]))),
    ]),
  )
  lemma(
    "unusedglob_optget_inject",
    "∀ j : \{j}, ∀ rs : \{rs}, ∀ trs : \{rs}, ∀ optarg : Option[Positive], unusedglob_regset_inject(j, rs, trs) → val_inject(j, regmap_optget(optarg, Vundef, rs), regmap_optget(optarg, Vundef, trs))",
    seq([
      gens, cases_on("optarg", "Option[Positive]", "option"),
      rw([thm("regmap_optget"), thm("unusedglob_regset_inject"), thm("val_inject_undef_l")]),
      meson([]),
    ]),
  )
  let separated = thm("inject_separated")
  let valid_block = thm("mem_valid_block")
  let bound = @tactics.prove(
    tm("∀ p : Positive, ∀ q : Positive, !plt(p, q) → ple(q, p)"),
    seq([rw([thm("plt"), thm("ple")]), @int.arith_tac]),
  )
  lemma(
    "unusedglob_separated_above",
    "∀ j : \{j}, ∀ j' : \{j}, ∀ m : Mem, ∀ tm : Mem, ∀ lo : Positive, ∀ tlo : Positive, inject_separated(j, j', m, tm) → ple(lo, mem_nextblock(m)) → ple(tlo, mem_nextblock(tm)) → \{unusedglob_above("j", "j'", "lo", "tlo")}",
    seq([
      gens, @tactics.disch_then(sep => @tactics.disch_then(lo => @tactics.disch_then(tlo => seq([
        gens, @tactics.disch_then(old => @tactics.disch_then(new => {
          let disjoint = @simp.rewrite_rule(@list.List([separated, valid_block]))(sep)
          let (src, dst) = @bool.conj_pair(apply(disjoint, [old, new]))
          @tactics.accept_tac(@bool.conj(
            apply(thm("Ple_trans"), [lo, @drule.match_mp(bound)(src)]),
            apply(thm("Ple_trans"), [tlo, @drule.match_mp(bound)(dst)]),
          ))
        })),
      ])))),
    ]),
  )
}

///|
fn prove_unusedglob_step() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let rewrite = (rules : Array[@kernel.Thm], h : @kernel.Thm) => @simp.rewrite_rule(@list.List(rules))(h)
  let spec = (params : Array[@kernel.Term], h : @kernel.Thm) => @bool.ispecl(@list.List(params), h)
  let args_of = (t : @kernel.Term) => @basics.strip_comb(t).1.to_array()
  let fields = (h : @kernel.Thm) => args_of(@kernel.concl(h))
  let lhs = (h : @kernel.Thm) => @kernel.dest_eq(@kernel.concl(h)).0
  let rhs = (h : @kernel.Thm) => @kernel.dest_eq(@kernel.concl(h)).1
  let choose = (h : @kernel.Thm, next : @tactics.ThmTactic) => @tactics.choose_then(next)(h)
  let get = (assumptions : Array[@kernel.Thm], description : String,
    predicate : (@kernel.Thm) -> Bool raise) => {
    for h in assumptions {
      let matches = predicate(h) catch { _ => false }
      if matches {
        return h
      }
    }
    raise Failure("Unusedglob step needs " + description)
  }
  let apply = unusedglob_apply
  let prog = unusedglob_program
  let p = tm("(p : \{prog})")
  let tp = tm("(tp : \{prog})")
  let used = tm("(used : \{unusedglob_set})")
  let original = tm(unusedglob_ge)
  let target = tm(unusedglob_tge)
  let z = unusedglob_zero
  let frames = @bool.conjuncts_rule(thm("unusedglob_match_stacks_rules")).to_array()
  let states = @bool.conjuncts_rule(thm("unusedglob_match_states_rules")).to_array()
  let steps = @bool.conjuncts_rule(thm("rtl_step_rules")).to_array()
  let valid_block = thm("mem_valid_block")
  let ple_refl = thm("Ple_refl")
  let offset_zero = @tactics.prove(tm("∀ x : Int, x + \{z} == x"), @int.arith_tac)
  let le_refl = @tactics.prove(tm("∀ x : Int, x <= x"), @int.arith_tac)
  let ref_keep = spec([used], thm("unusedglob_ref_instruction_kept"))
  let stack_incr = spec([p, tp, used], thm("unusedglob_match_stacks_incr"))
  let ref_insn = thm("unusedglob_ref_instruction")
  let no_undef = thm("val_inject_int_l")
  let sect = (name : String) => spec([p, tp, used], thm(name))
  let stack_bound = (stack : @kernel.Thm, lo : @kernel.Thm, hi : @kernel.Thm) => apply(
    sect("unusedglob_match_stacks_bound"), [stack, lo, hi],
  )
  let finish = (index : Int, step_facts : Array[@kernel.Thm], matched : @kernel.Thm) => {
    let target_step = if step_facts.is_empty() { steps[index] } else {
      @drule.match_mp(steps[index])(unusedglob_conjoin(step_facts))
    }
    seq([
      @tactics.exists_tac(@kernel.rand(@kernel.concl(matched))),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        @tactics.match_accept_tac(target_step), @tactics.accept_tac(matched),
      ])),
    ])
  }
  let args_injected = (regs : @kernel.Thm, args : @kernel.Term) =>
    @bool.spec(args, @drule.match_mp(thm("unusedglob_regs_inject"))(regs))
  let live_stack = (mapping : @kernel.Thm, mem : @kernel.Thm) => (
    rewrite([valid_block], apply(thm("mem_valid_block_inject_1"), [mapping, mem])),
    rewrite([valid_block], apply(thm("mem_valid_block_inject_2"), [mapping, mem])),
  )
  let pt = (a : @kernel.Term, b : @kernel.Term) => @kernel.mk_comb(@kernel.mk_comb(tm("(Vptr : (Positive, Word[64]) -> Val)"), a), b)
  let word_zero = tm("(integers_zero : Word[64])")
  let sa = thm("unusedglob_symbol_address_inject")
  lemma(
    "unusedglob_step_simulation",
    unusedglob_soundness + "(∀ s1 : Rtl_state, ∀ t : List[Event], ∀ s2 : Rtl_state, rtl_step(\{unusedglob_ge}, s1, t, s2) → (∀ s1' : Rtl_state, unusedglob_match_states(p, tp, used, s1, s1') → (∃ s2' : Rtl_state, rtl_step(\{unusedglob_tge}, s1', t, s2') && unusedglob_match_states(p, tp, used, s2, s2'))))",
    seq([
      gens, @tactics.disch_then(valid => @tactics.disch_then(transf => {
        let contextual = (name : String) => apply(sect(name), [valid, transf])
        let call = contextual("unusedglob_external_call_inject")
        let cases = (index : Int) => seq([
          gens,
          @tactics.disch_then(tailcall_inversion("unusedglob_match_states", tailcall_constructor_rules(["rtl_state", "val"]))),
          (g : @tactics.Goal) => {
            let all = g.0.to_array().map(item => item.1)
            let has = (pred : String) => get(all, pred, h => tailcall_head(pred, @kernel.concl(h)))
            let equal = (head : String) => get(all, head, h => tailcall_head(head, lhs(h)))
            let source_kept = (kind : String) => get(all, kind, h => {
              let (_, body) = @basics.strip_forall(@kernel.concl(h))
              tailcall_head(kind, @basics.dest_imp(body).0)
            })
            let (_, body) = @basics.dest_exists(g.1)
            let (_, relation_goal) = @basics.dest_conj(body)
            let source_result = args_of(relation_goal)[3]
            let source_out = args_of(source_result)
            let stack = has("unusedglob_match_stacks")
            let ctl = fields(stack)
            let mem = has("mem_inject")
            let mm = fields(mem)
            let injection = mm[0]
            let globals = @drule.match_mp(thm("unusedglob_match_stacks_preserves_globals"))(stack)
            let regular = (s : @kernel.Thm, kept : @kernel.Thm, map : @kernel.Thm, regs : @kernel.Thm, mem : @kernel.Thm, pc : @kernel.Term) =>
              @bool.spec(pc, @drule.match_mp(states[0])(unusedglob_conjoin([s, kept, map, regs, mem])))
            let call_state = (s : @kernel.Thm, kept : @kernel.Thm, args : @kernel.Thm, mem : @kernel.Thm) =>
              @drule.match_mp(states[1])(unusedglob_conjoin([s, kept, args, mem]))
            let return_state = (s : @kernel.Thm, res : @kernel.Thm, mem : @kernel.Thm) =>
              @drule.match_mp(states[2])(unusedglob_conjoin([s, res, mem]))
            let grow = (extension : @kernel.Thm, separated : @kernel.Thm, blocks : (@kernel.Thm, @kernel.Thm)) => {
              let new_inj = fields(extension)[1]
              let bounds = spec([injection, new_inj, mm[1], mm[2], ctl[6], ctl[7]], thm("unusedglob_separated_above"))
              let fresh = apply(bounds, [separated, blocks.0, blocks.1])
              apply(stack_incr, [extension, stack, fresh])
            }
            let current = (next : (@kernel.Thm, @kernel.Thm, @kernel.Thm, @kernel.Thm, Array[@kernel.Term]) -> @tactics.Tactic raise) => {
              let inst = equal("ptree_get")
              let instr = @kernel.rand(rhs(inst))
              let regs = has("unusedglob_regset_inject")
              let kept = source_kept("unusedglob_ref_function")
              let map = get(all, "stack block mapping", h => lhs(h) == @kernel.mk_comb(injection, ctl[6]))
              next(inst, regs, kept, map, args_of(instr))
            }
            let register_read = (regs : @kernel.Thm, r : @kernel.Term) =>
              @bool.spec(r, rewrite([thm("unusedglob_regset_inject")], regs))
            let eval_symbols = (refs : @kernel.Thm) => {
              let id = tm("(id : Positive)")
              let ofs = tm("(ofs : Word[64])")
              let used_name = @bool.spec(id, rewrite([ref_insn], refs))
              let membership = @basics.dest_imp(@kernel.concl(used_name)).0
              let h = @bool.mp(used_name, @kernel.assume_rule(membership))
              let address = @bool.mp(spec([id, ofs], @drule.match_mp(sa)(globals)), h)
              @bool.gen(id, @bool.gen(ofs, @bool.disch(membership, address)))
            }
            let eval_addr = (inst : @kernel.Thm, regs : @kernel.Thm, kept : @kernel.Thm, map : @kernel.Thm, address : @kernel.Term, rargs : @kernel.Term) => {
              let values = args_injected(regs, rargs)
              let vl = fields(values)
              let source = equal("eval_addressing")
              let v = @kernel.rand(rhs(source))
              let pointer = @drule.match_mp(thm("unusedglob_stack_pointer_inject"))(map)
              let symbols = eval_symbols(apply(ref_keep, [inst, kept]))
              let rule = spec([injection, original, target, address, pt(ctl[6], word_zero), vl[1],
                pt(ctl[7], word_zero), vl[2], v], thm("eval_addressing_inj"))
              apply(rule, [symbols, pointer, values, source])
            }
            let free = (map : @kernel.Thm) => rewrite([offset_zero],
              apply(thm("mem_free_parallel_inject"), [mem, equal("mem_free"), map]),
            )
            let with_function = (inst : @kernel.Thm, regs : @kernel.Thm, kept : @kernel.Thm, ros : @kernel.Term, next : (@kernel.Thm, @kernel.Thm) -> @tactics.Tactic raise) => {
              let fs = equal("rtl_find_function")
              let fd = @kernel.rand(rhs(fs))
              let regs_args = fields(regs)
              let rule = spec([p, tp, used, injection, ros, regs_args[1], fd, regs_args[2]], thm("unusedglob_find_function_inject"))
              let rule = apply(rule, [globals, fs])
              let want = @basics.dest_imp(@kernel.concl(rule)).0
              let uses = apply(ref_keep, [inst, kept])
              let direct = tm("(callee_id : Positive)")
              let indirect = tm("(callee_reg : Positive)")
              let referent = @tactics.disj_cases_then2(
                @tactics.x_choose_then(indirect)(left => rw([left, regs])),
                @tactics.x_choose_then(direct)(right => {
                  let retained = @bool.spec(direct, uses)
                  let referenced = @basics.dest_imp(@kernel.concl(retained)).0
                  @tactics.thenl(@tactics.subgoal_then(referenced, occurrence => seq([
                    rw([right]), @tactics.accept_tac(@bool.mp(retained, occurrence)),
                  ])), @list.List([
                    rw([right, ref_insn, @lists.thm("MEM")] + tailcall_constructor_rules(["sum"])),
                  ]))
                }),
              )(@bool.ispec(ros, @ind_types.cases("sum")))
              @tactics.thenl(@tactics.subgoal_then(want, side => {
                let (lookup, closed) = @bool.conj_pair(@bool.mp(rule, side))
                next(lookup, closed)
              }), @list.List([referent]))
            }
            let as_call_rule = (call_goal : @kernel.Thm, target_values : @kernel.Thm) =>
              apply(call, [globals, call_goal, mem, target_values])
            let run = match index {
              0 => current((inst, regs, kept, map, _) =>
                finish(0, [inst], regular(stack, kept, map, regs, mem, source_out[3])),
              )
              1 => current((inst, regs, kept, map, code) => {
                let values = args_injected(regs, code[1])
                let vl = fields(values)
                let source = equal("eval_operation")
                let v = @kernel.rand(rhs(source))
                let rule = spec([injection, original, target, mm[1], mm[2], code[0],
                  pt(ctl[6], word_zero), vl[1], pt(ctl[7], word_zero), vl[2], v,
                ], thm("eval_operation_inj"))
                let pointers = @drule.match_mp(thm("op_pointers_inject"))(mem)
                let symbols = eval_symbols(apply(ref_keep, [inst, kept]))
                let stack_ptr = @drule.match_mp(thm("unusedglob_stack_pointer_inject"))(map)
                choose(apply(rule, [pointers, symbols, stack_ptr, values, source]), h => {
                  let (evaluated, injected) = @bool.conj_pair(h)
                  let set = @drule.match_mp(spec([code[2]], @drule.match_mp(thm("unusedglob_set_reg_inject"))(regs)))(injected)
                  finish(1, [inst, evaluated], regular(stack, kept, map, set, mem, source_out[3]))
                })
              })
              2 => current((inst, regs, kept, map, code) =>
                choose(eval_addr(inst, regs, kept, map, code[1], code[2]), h => {
                  let (address, ai) = @bool.conj_pair(h)
                  choose(apply(thm("mem_loadv_inject"), [mem, equal("mem_loadv"), ai]), h => {
                    let (loaded, vi) = @bool.conj_pair(h)
                    let r = @bool.spec(code[3], @drule.match_mp(thm("unusedglob_set_reg_inject"))(regs))
                    finish(2, [inst, address, loaded], regular(stack, kept, map, @drule.match_mp(r)(vi), mem, source_out[3]))
                  })
                }),
              )
              3 => current((inst, regs, kept, map, code) =>
                choose(eval_addr(inst, regs, kept, map, code[1], code[2]), h => {
                  let (address, ai) = @bool.conj_pair(h)
                  let read = register_read(regs, code[3])
                  choose(apply(thm("mem_storev_mapped_inject"), [mem, equal("mem_storev"), ai, read]), h => {
                    let (stored, after) = @bool.conj_pair(h)
                    finish(3, [inst, address, stored], regular(stack, kept, map, regs, after, source_out[3]))
                  })
                }),
              )
              4 => current((inst, regs, kept, map, code) =>
                with_function(inst, regs, kept, code[1], (lookup, refs) => {
                  let (src, dst) = live_stack(map, mem)
                  let frame = @drule.match_mp(frames[1])(unusedglob_conjoin([stack, kept, map, regs, src, dst]))
                  let pc = code[4]
                  let reg = code[3]
                  let extended = spec([reg, pc], frame)
                  finish(4, [inst, lookup, @kernel.refl(code[0])],
                    call_state(extended, refs, args_injected(regs, code[2]), mem))
                }),
              )
              5 => current((inst, regs, kept, map, code) =>
                with_function(inst, regs, kept, code[1], (lookup, refs) =>
                  choose(free(map), h => {
                    let (freed, updated) = @bool.conj_pair(h)
                    let (src, dst) = live_stack(map, updated)
                    let bounded = stack_bound(stack, @drule.match_mp(thm("Plt_Ple"))(src), @drule.match_mp(thm("Plt_Ple"))(dst))
                    finish(5, [inst, lookup, @kernel.refl(code[0]), freed],
                      call_state(bounded, refs, args_injected(regs, code[2]), updated))
                  }),
                ),
              )
              6 => current((inst, regs, kept, map, code) => {
                let eval = has("eval_builtin_args")
                let h = fields(eval)
                let reg = fields(regs)
                let arg_rule = spec([reg[1], ctl[6], mm[1], injection, reg[2], ctl[7], mm[2], code[1], h[5]],
                  sect("unusedglob_eval_builtin_args_inject"))
                let refs = rewrite([ref_insn], apply(ref_keep, [inst, kept]))
                choose(apply(arg_rule, [eval, map, globals, regs, mem, refs]), result => {
                  let (bargs, arg_inj) = @bool.conj_pair(result)
                  choose(as_call_rule(has("external_call"), arg_inj), h => choose(h, h => choose(h, h => {
                    let out = @bool.conjuncts_rule(h).to_array()
                    let ext = out[5]
                    let (src, dst) = live_stack(map, mem)
                    let extended = grow(ext, out[6], (@drule.match_mp(thm("Plt_Ple"))(src), @drule.match_mp(thm("Plt_Ple"))(dst)))
                    let sp_map = @drule.match_mp(rewrite([thm("inject_incr")], ext))(map)
                    let reg_inj = apply(thm("unusedglob_regset_inject_incr"), [regs, ext])
                    let set = spec([code[2]], @drule.match_mp(thm("unusedglob_set_res_inject"))(reg_inj))
                    let set = @drule.match_mp(set)(out[1])
                    finish(6, [inst, bargs, out[0]], regular(extended, kept, sp_map, set, out[2], source_out[3]))
                  })))
                })
              })
              7 => current((inst, regs, kept, map, code) => {
                let voted = apply(thm("eval_condition_inject"), [args_injected(regs, code[1]), mem, equal("eval_condition")])
                let branch = @kernel.refl(source_out[3])
                finish(7, [inst, voted, branch], regular(stack, kept, map, regs, mem, source_out[3]))
              })
              8 => current((inst, regs, kept, map, code) => {
                let read = equal("pmap_get")
                let related = rewrite([read, no_undef], register_read(regs, code[0]))
                finish(8, [inst, related, equal("list_nth_z")], regular(stack, kept, map, regs, mem, source_out[3]))
              })
              9 => current((inst, regs, _, map, code) =>
                choose(free(map), h => {
                  let (freed, updated) = @bool.conj_pair(h)
                  let (src, dst) = live_stack(map, updated)
                  let bounded = stack_bound(stack, @drule.match_mp(thm("Plt_Ple"))(src), @drule.match_mp(thm("Plt_Ple"))(dst))
                  let r = fields(regs)
                  let value = @bool.mp(spec([r[0], r[1], r[2], code[0]], thm("unusedglob_optget_inject")), regs)
                  finish(9, [inst, freed], return_state(bounded, value, updated))
                }),
              )
              10 => {
                let alloc = equal("mem_alloc")
                let range = args_of(lhs(alloc))
                let allocated = spec([range[1], range[2]], apply(thm("mem_alloc_parallel_inject"), [mem, alloc]))
                let allocated = apply(allocated, [@bool.spec(range[1], le_refl), @bool.spec(range[2], le_refl)])
                choose(allocated, h => choose(h, h => choose(h, h => {
                  let f = @bool.conjuncts_rule(h).to_array()
                  let separated = apply(thm("extcall_alloc_inject_separated"), [alloc, f[0], f[3], f[4]])
                  let extended = grow(f[2], separated, (@bool.spec(ctl[6], ple_refl), @bool.spec(ctl[7], ple_refl)))
                  let sb = @drule.match_mp(thm("mem_alloc_result"))(alloc)
                  let tb = @drule.match_mp(thm("mem_alloc_result"))(f[0])
                  let extended = rewrite([@equal.sym(sb), @equal.sym(tb)], extended)
                  let args = has("val_inject_list")
                  let args_valid = apply(thm("has_argtype_list_inject"), [has("val_has_argtype_list"), args])
                  let args_extended = apply(thm("val_inject_list_incr"), [f[2], args])
                  let params = @kernel.mk_comb(tm("rtl_fn_params"), source_out[1])
                  let initial_regs = @bool.spec(params, @drule.match_mp(thm("unusedglob_init_regs_inject"))(args_extended))
                  let kept = rewrite([thm("unusedglob_ref_fundef")], source_kept("unusedglob_ref_fundef"))
                  finish(10, [args_valid, f[0]], regular(extended, kept, f[3], initial_regs, f[1], source_out[3]))
                })))
              }
              11 => choose(as_call_rule(has("external_call"), has("val_inject_list")), h => choose(h, h => choose(h, h => {
                let out = @bool.conjuncts_rule(h).to_array()
                let extended = grow(out[5], out[6], (@bool.spec(ctl[6], ple_refl), @bool.spec(ctl[7], ple_refl)))
                let bound = stack_bound(extended, @drule.match_mp(thm("external_call_nextblock"))(has("external_call")),
                  @drule.match_mp(thm("external_call_nextblock"))(out[0]))
                finish(11, [out[0]], return_state(bound, out[1], out[2]))
              })))
              _ => seq([
                tailcall_inversion("unusedglob_match_stacks", tailcall_constructor_rules(["list"]) + [@ind_types.injectivity("rtl_stackframe")])(stack),
                (g : @tactics.Goal) => {
                  let all = g.0.to_array().map(item => item.1)
                  let relation = (name : String) => get(all, name, h => tailcall_head(name, @kernel.concl(h)))
                  let kept_function = get(all, "stack return function references", h => {
                    let (_, body) = @basics.strip_forall(@kernel.concl(h))
                    tailcall_head("unusedglob_ref_function", @basics.dest_imp(body).0)
                  })
                  let regs = relation("unusedglob_regset_inject")
                  let s = relation("unusedglob_match_stacks")
                  let sp = fields(s)[6]
                  let map = get(all, "resumed stack mapping", h => lhs(h) == @kernel.mk_comb(injection, sp))
                  let (_, body) = @basics.dest_exists(g.1)
                  let (_, result) = @basics.dest_conj(body)
                  let resumed = args_of(args_of(result)[3])
                  let output_reg = args_of(resumed[4])[0]
                  let built = @drule.match_mp(spec([output_reg], @drule.match_mp(thm("unusedglob_set_reg_inject"))(regs)))(relation("val_inject"))
                  finish(12, [], regular(s, kept_function, map, built, mem, resumed[3]))(g)
                },
              ])
            }
            run(g)
          },
        ])
        @tactics.thenl(
          seq([gens, @tactics.disch_then(tailcall_inversion("rtl_step", []))]),
          @list.List(Array::makei(13, index => g => cases(index)(g))),
        )
      })),
    ]),
  )
}
