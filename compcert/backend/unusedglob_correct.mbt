// CompCert's backend/Unusedglobproof.v (v3.18), initial states, final
// states, and the forward simulation. The linking section is omitted.

///|
fn prove_unusedglob_correct() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let spec = (args : Array[@kernel.Term], h : @kernel.Thm) => @bool.ispecl(@list.List(args), h)
  let rewrite = (rules : Array[@kernel.Thm], h : @kernel.Thm) => @simp.rewrite_rule(@list.List(rules))(h)
  let apply = unusedglob_apply
  let prog = unusedglob_program
  let p = tm("(p : \{prog})")
  let tp = tm("(tp : \{prog})")
  let used = tm("(used : \{unusedglob_set})")
  let id = tm("(id : Positive)")
  let i = tm("(i : Positive)")
  let ofs = tm("(ofs : Word[64])")
  let v = tm("(v : Globvar[Unit])")
  let inj = unusedglob_inj
  let initial_inj = tm("unusedglob_init_meminj(p, tp)")
  let context = unusedglob_soundness
  let section = (name : String) => spec([p, tp, used], thm(name))
  let with_match = (next : (@kernel.Thm, @kernel.Thm) -> @tactics.Tactic raise) =>
    seq([gens, @tactics.disch_then(valid => @tactics.disch_then(transf => next(valid, transf)))])
  let matches = thm("unusedglob_meminj_preserves_globals")
  let references = thm("unusedglob_ref_init")
  let kept = thm("unusedglob_kept")
  let option = @ind_types.distinctness("option")
  let prog_args = [used, p, tp]
  lemma(
    "unusedglob_init_mem_exists",
    context + "(∀ m : Mem, genv_init_mem(p) == SOME(m) → (∃ tm : Mem, genv_init_mem(tp) == SOME(tm)))",
    with_match((valid, transf) => {
      let map = @bool.mp(spec(prog_args, thm("unusedglob_match_prog_def")), transf)
      let unique = @bool.mp(spec(prog_args, thm("unusedglob_match_prog_unique")), transf)
      let symbol = apply(section("unusedglob_transform_find_symbol_1"), [valid, transf])
      let closed = @bool.mp(spec([p, used], thm("unusedglob_kept_closed")), valid)
      seq([
        gens, @tactics.disch_then(initial => seq([
          @tactics.match_mp_tac(thm("genv_init_mem_exists")),
          @tactics.x_gen_tac(id), @tactics.x_gen_tac(v),
          @tactics.disch_then(part => {
            let binding = apply(thm("prog_defmap_norepet"), [unique, part])
            let guard_mem = tm("pset_mem((id : Positive), (used : \{unusedglob_set}))")
            @tactics.thenl(@class.asm_cases_tac(guard_mem), @list.List([
              @tactics.pop_assum(keep => {
                let source_binding = rewrite([map, keep], binding)
                let source_def = @drule.match_mp(thm("in_prog_defmap"))(source_binding)
                let (aligned, all_refs) = @bool.conj_pair(apply(thm("genv_init_mem_inversion"), [initial, source_def]))
                let keep_id = @kernel.eq_mp(@equal.sym(rewrite([thm("pset_in")], spec([used, id], kept))), keep)
                let gv = @kernel.rand(@kernel.rand(@kernel.concl(source_binding)))
                let close = @drule.match_mp(@drule.match_mp(spec([id, gv], closed))(keep_id))(source_binding)
                seq([
                  rw([aligned]), @tactics.x_gen_tac(i), @tactics.x_gen_tac(ofs),
                  @tactics.disch_then(reference => {
                    let source_symbol = @bool.mp(spec([i, ofs], all_refs), reference)
                    let predicate = spec([i], close)
                    let premise = @basics.dest_imp(@kernel.concl(predicate)).0
                    let ref_exists = @simp.rewrite_conv(@list.List([thm("unusedglob_ref_def"), references]))(premise)
                    let witness = @bool.exists_rule(@kernel.rand(@kernel.concl(ref_exists)), ofs, reference)
                    let ref_kept = @bool.mp(predicate, @kernel.eq_mp(@equal.sym(ref_exists), witness))
                    @tactics.choose_then(found => @tactics.match_accept_tac(apply(symbol, [found, ref_kept])))(source_symbol)
                  }),
                ])
              }),
              @tactics.pop_assum(drop => @tactics.contr_tac(rewrite([map, drop, option, @equal.gsym(option)], binding))),
            ]))
          }),
        ])),
      ])
    }),
  )
  lemma(
    "unusedglob_init_mem_inject",
    context + "(∀ m : Mem, genv_init_mem(p) == SOME(m) → (∃ j : \{inj}, ∃ tm : Mem, genv_init_mem(tp) == SOME(tm) && mem_inject(j, m, tm) && unusedglob_meminj_preserves_globals(p, tp, used, j)))",
    with_match((valid, transf) => seq([
      gens, @tactics.disch_then(source => {
        let exists = apply(section("unusedglob_init_mem_exists"), [valid, transf, source])
        @tactics.x_choose_then(tm("(tm : Mem)"))(target => {
          let inj = apply(section("unusedglob_init_mem_inj_2"), [valid, transf, source, target])
          let globals = apply(section("unusedglob_init_meminj_preserves_globals"), [valid, transf])
          seq([
            @tactics.exists_tac(initial_inj),
            @tactics.exists_tac(tm("(tm : Mem)")),
            @tactics.accept_tac(unusedglob_conjoin([target, inj, globals])),
          ])
        })(exists)
      }),
    ])),
  )
  let states = @bool.conjuncts_rule(thm("unusedglob_match_states_rules")).to_array()
  let stack = @bool.conjunct1(thm("unusedglob_match_stacks_rules"))
  let fptr = thm("genv_find_funct_ptr_iff")
  let ple = tm("ple")
  let refl = thm("Ple_refl")
  let next_bound = (init : @kernel.Thm) => {
    let same = @drule.match_mp(thm("genv_init_mem_genv_next"))(init)
    let next = @kernel.rand(@kernel.concl(same))
    let bound = @equal.ap_thm(@equal.ap_term(ple, @equal.sym(same)), next)
    @kernel.eq_mp(bound, @bool.spec(next, refl))
  }
  lemma(
    "unusedglob_transf_initial_states",
    context + "(∀ s1 : Rtl_state, rtl_initial_state(p, s1) → (∃ s2 : Rtl_state, rtl_initial_state(tp, s2) && unusedglob_match_states(p, tp, used, s1, s2)))",
    with_match((valid, transf) => seq([
      gens, @tactics.disch_then(tailcall_inversion("rtl_initial_state", [])),
      @tactics.first_assum(source => {
        let available = apply(section("unusedglob_init_mem_inject"), [valid, transf, source])
        @tactics.x_choose_then(tm("(j : \{inj})"))(@tactics.x_choose_then(tm("(tm : Mem)"))(related => {
          let facts = @bool.conjuncts_rule(related).to_array()
          let record = @bool.conjuncts_rule(rewrite([matches], facts[2])).to_array()
          let symbol = rewrite([thm("unusedglob_symbols_inject_2")], record[1])
          let definition = rewrite([thm("unusedglob_defs_inject")], record[3])
          let main_kept = @bool.mp(spec([p, used], thm("unusedglob_kept_main")), valid)
          @tactics.first_assum(src_symbol => {
            let (_, shape) = @kernel.dest_eq(@kernel.concl(src_symbol))
            let b = @kernel.rand(shape)
            let choose_main = @bool.mp(@bool.mp(spec([tm("prog_main((p : \{prog}))"), b], symbol), main_kept), src_symbol)
            @tactics.choose_then(main_pair => {
              let (lookup, mapped) = @bool.conj_pair(main_pair)
              let main = @bool.mp(spec(prog_args, thm("unusedglob_match_prog_main")), transf)
              let target_symbol = rewrite([@equal.sym(main)], lookup)
              @tactics.first_assum(src_function => {
                let kept_def = apply(definition, [mapped, rewrite([fptr], src_function)])
                let (target_def, kept_condition) = @bool.conj_pair(kept_def)
                let target_function = rewrite([@equal.gsym(fptr)], target_def)
                let closed = rewrite([thm("unusedglob_ref_def")], @bool.conjunct2(kept_condition))
                let frames = @drule.match_mp(stack)(unusedglob_conjoin([facts[2], next_bound(source), next_bound(facts[0])]))
                let passed = @bool.spec(tm("(j : \{inj})"), @bool.conjunct1(thm("val_inject_list_rules")))
                let state = @drule.match_mp(states[1])(unusedglob_conjoin([frames, closed, passed, facts[1]]))
                @tactics.first_assum(signature => {
                  let initialized = @drule.match_mp(thm("rtl_initial_state_rules"))(
                    unusedglob_conjoin([facts[0], target_symbol, target_function, signature]),
                  )
                  seq([
                    @tactics.exists_tac(@kernel.rand(@kernel.concl(initialized))),
                    @tactics.accept_tac(@bool.conj(initialized, state)),
                  ])
                })
              })
            })(choose_main)
          })
        }))(available)
      }),
    ])),
  )
  let rel = "unusedglob_match_states((p : \{prog}), (tp : \{prog}), (used : \{unusedglob_set}))"
  let all = unusedglob_programs + "∀ used : \{unusedglob_set}, "
  lemma(
    "unusedglob_transf_final_states",
    all + "∀ s1 : Rtl_state, ∀ s2 : Rtl_state, ∀ r : Word[32], \{rel}(s1, s2) → rtl_final_state(s1, r) → rtl_final_state(s2, r)",
    seq([
      gens, @tactics.disch_tac,
      @tactics.disch_then(tailcall_inversion("rtl_final_state", [])),
      tailcall_assume_head("unusedglob_match_states",
        tailcall_inversion("unusedglob_match_states", tailcall_constructor_rules(["rtl_state"])),
      ),
      tailcall_assume_head("unusedglob_match_stacks",
        tailcall_inversion("unusedglob_match_stacks", tailcall_constructor_rules(["list"])),
      ),
      tailcall_assume_head("val_inject", h => seq([
        @tactics.subst1_tac(rewrite([thm("val_inject_int_l")], h)),
        @tactics.match_accept_tac(thm("rtl_final_state_rules")),
      ])),
    ]),
  )
  let unfold = [
    thm("rtl_semantics"), thm("smallstep_semantics"), thm("smallstep_semantics_gen"),
    thm("smallstep_run"), thm("smallstep_initial_state"), thm("smallstep_final_state"),
    thm("smallstep_step"), thm("smallstep_globalenv"), thm("smallstep_symbolenv"),
  ]
  let diagram = spec([tm("rtl_semantics((p : \{prog}))"), tm("rtl_semantics((tp : \{prog}))"), tm(rel)],
    thm("smallstep_forward_simulation_step"))
  lemma(
    "unusedglob_transf_program_correct_1",
    context + "smallstep_forward_simulation(rtl_semantics(p), rtl_semantics(tp))",
    with_match((valid, transf) => {
      let preserve = apply(section("unusedglob_init_meminj_preserves_globals"), [valid, transf])
      let symbols = apply(section("unusedglob_globals_symbols_inject"), [valid, transf, preserve])
      let public = @bool.conjunct1(rewrite([thm("symbols_inject")], symbols))
      let initial = apply(section("unusedglob_transf_initial_states"), [valid, transf])
      let final_state = section("unusedglob_transf_final_states")
      let steps = apply(section("unusedglob_step_simulation"), [valid, transf])
      let result = apply(rewrite(unfold, diagram), [public, initial, final_state, steps])
      seq([rw(unfold), @tactics.accept_tac(result)])
    }),
  )
  lemma(
    "unusedglob_transf_program_correct",
    unusedglob_programs + "unusedglob_match_prog(p, tp) → smallstep_forward_simulation(rtl_semantics(p), rtl_semantics(tp))",
    seq([
      gens, rw([thm("unusedglob_match_prog")]),
      @tactics.disch_then(@tactics.x_choose_then(used)(matched => {
        let (valid, transf) = @bool.conj_pair(matched)
        @tactics.accept_tac(apply(section("unusedglob_transf_program_correct_1"), [valid, transf]))
      })),
    ]),
  )
}
