// Cminorgenproof.v, induction over Csharpminor allocations.
// See cminorgen.mbt for the license. The pending predicate bundles
// exactly the invariants needed for the not-yet-allocated suffix.
// Each step restores one name to the compilation environment.

///|
let cminorgen_allocation_args : String = (
  #|∀ ge : Csharpminor_genv, ∀ tm : Mem, ∀ sp : Positive, ∀ tf : Cminor_function,
  #|∀ ce : Cminorgen_compilenv, ∀ le : Csharpminor_temp_env, ∀ te : Cminor_env,
  #|∀ lo : Positive, ∀ cs : Cminorgen_callstack,
)

///|
let cminorgen_pending_prefix : String = "cminorgen_pending(ge, tm, sp, tf, ce, le, te, lo, cs, "

///|
fn define_cminorgen_pending() -> Unit raise {
  let inj = op_injection_type
  let pre = cminorgen_allocation_args
  let pending = cminorgen_pending_prefix
  let frame = "Cminorgen_Frame(cminorgen_cenv_remove(ce, vars), tf, e, le, te, sp, lo, mem_nextblock(m))"
  def("cminorgen_pending",
    pre + (
      $|∀ f : \{inj}, ∀ e : Csharpminor_env, ∀ m : Mem, ∀ vars : List[(Positive, Int)],
      $|\{pending}f, e, m, vars) == (
      $|  cminorgen_stack_block(tm, sp, cminor_fn_stackspace(tf)) &&
      $|  list_norepet(MAP(FST, vars)) &&
      $|  cminorgen_cenv_compat(ce, vars, cminor_fn_stackspace(tf)) &&
      $|  cminorgen_cenv_separated(ce, vars) &&
      $|  cminorgen_cenv_mem_separated(ce, vars, f, sp, m) &&
      $|  cminorgen_unbound(e, vars) &&
      $|  cminorgen_match_callstack(ge, f, m, tm, CONS(\{frame}, cs), mem_nextblock(m), mem_nextblock(tm)) &&
      $|  mem_inject(f, m, tm))
    ))
  let v = "∀ ce : Cminorgen_compilenv, ∀ id : Positive, ∀ sz : Int, ∀ vs : List[(Positive, Int)], "
  let compat = "cminorgen_cenv_compat(ce, CONS((id, sz), vs), n)"
  let ranges = [thm("cminorgen_cenv_compat"), thm("cminorgen_cenv_range"), @lists.thm("MEM")]
  lemma("cminorgen_compat_head",
    v + (
      $|∀ n : Int, \{compat} →
      $|(∃ ofs : Int, ptree_get(id, ce) == SOME(ofs) && mem_inj_offset_aligned(ofs, sz) &&
      $| int_of_num(0) <= ofs && ofs + max(int_of_num(0), sz) <= n)
    ),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(h => {
        let head = @bool.spec(@common.tm("((id : Positive), (sz : Int))"), @simp.rewrite_rule(@list.List(ranges))(h))
        @tactics.accept_tac(@simp.rewrite_rule(@list.List([
          thm("cminorgen_slot"), @pair.thm("FST"), @pair.thm("SND"),
        ]))(head))
      }),
    ]))
  lemma("cminorgen_compat_tail",
    v + "∀ n : Int, \{compat} → cminorgen_cenv_compat(ce, vs, n)",
    seq([rw(ranges), op_meson([])]))
  lemma("cminorgen_separated_tail",
    v + "cminorgen_cenv_separated(ce, CONS((id, sz), vs)) → cminorgen_cenv_separated(ce, vs)",
    seq([rw([thm("cminorgen_cenv_separated"), @lists.thm("MEM")]), op_meson([])]))
}

///|
fn prove_cminorgen_pending_step() -> Unit raise {
  let inj = op_injection_type
  let pending = cminorgen_pending_prefix
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let apply = cminorgen_apply
  let bindings = @simp.rewrite_rule(@list.List([
    thm("cminorgen_pending"), @lists.thm("MAP"), @pair.thm("FST"),
    thm("list_norepet_cons_iff"), thm("cminorgen_unbound_cons"), thm("cminorgen_cenv_remove"),
  ]))
  lemma("cminorgen_pending_step",
    cminorgen_allocation_args + (
      $|∀ e : Csharpminor_env, ∀ m : Mem, ∀ id : Positive, ∀ sz : Int, ∀ vars : List[(Positive, Int)],
      $|∀ m' : Mem, ∀ b : Positive, ∀ f : \{inj},
      $|mem_alloc(m, int_of_num(0), sz) == (m', b) → \{pending}f, e, m, CONS((id, sz), vars)) →
      $|  (∃ g : \{inj}, \{pending}g, ptree_set(id, (b, sz), e), m', vars))
    ),
    seq([
      gens, @tactics.disch_then(alloc => @tactics.disch_then(h => {
        let parts = @bool.conjuncts_rule(bindings(h)).to_array()
        let block = parts[0]
        let fresh = parts[1]
        let compat = parts[3]
        let layout = parts[4]
        let separated = parts[5]
        let free = parts[6]
        let stack = parts[8]
        let inject = parts[9]
        @tactics.choose_then(slot => {
          let data = @bool.conjuncts_rule(slot).to_array()
          let offset = data[0]
          let mapped = apply("cminorgen_alloc_local", [alloc, inject, block] + data + [separated])
          let lookup = apply("cminorgen_cenv_remove_gso", [fresh])
          @tactics.choose_then(extension => {
            let facts = @bool.conjuncts_rule(extension).to_array()
            let inc = facts[1]
            let same = facts[2]
            let other = facts[3]
            let (_, parameters) = @basics.strip_comb(@kernel.concl(facts[0]))
            let g = parameters.unsafe_nth(0)
            let sub = @bool.spec(@common.tm("(ce : Cminorgen_compilenv)"), lookup)
            let lookup_tail = @kernel.trans(sub, offset)
            let next = apply("cminorgen_match_callstack_alloc_left",
              [stack, alloc, lookup_tail, inc, same, other, free])
            let disjoint = apply("cminorgen_mem_separated_alloc",
              [fresh, layout, separated, alloc, offset, same, other])
            seq([
              @tactics.exists_tac(g), rw([
                thm("cminorgen_pending"), block, parts[2], apply("cminorgen_compat_tail", [compat]),
                apply("cminorgen_separated_tail", [layout]), disjoint,
                apply("cminorgen_unbound_set", [fresh, parts[7]]), next, facts[0],
              ]),
            ])
          })(mapped)
        })(apply("cminorgen_compat_head", [compat]))
      })),
    ]))
}

///|
fn prove_cminorgen_alloc_variables() -> Unit raise {
  let tm = @common.tm
  let apply = cminorgen_apply
  let pending = cminorgen_pending_prefix
  let inj = op_injection_type
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let allocation = "csharpminor_alloc_variables(e, m, vars, e', m')"
  let pre = cminorgen_allocation_args
  let rest = "∀ f : \{inj}, \{pending}f, e, m, vars)"
  let result = "∃ g : \{inj}, \{pending}g, e', m', NIL)"
  let args = "∀ e : Csharpminor_env, ∀ m : Mem, ∀ vars : List[(Positive, Int)], ∀ e' : Csharpminor_env, ∀ m' : Mem, "
  lemma("cminorgen_match_callstack_alloc_variables_rec",
    args + "\{allocation} → (\{pre} \{rest} → (\{result}))",
    seq([
      @tactics.match_mp_tac(thm("csharpminor_alloc_variables_induct")),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([gens, @tactics.disch_tac, @tactics.exists_tac(tm("(f : \{inj})")), @simp.asm_rewrite_tac(@list.List([]))]),
        seq([
          gens, @tactics.disch_then(h => {
            let (alloc, ih) = @bool.conj_pair(h)
            seq([gens, @tactics.disch_then(start => {
              let stepped = apply("cminorgen_pending_step", [alloc, start])
              @tactics.choose_then(next => @tactics.accept_tac(@drule.match_mp(ih)(next)))(stepped)
            })])
          }),
        ]),
      ])),
    ]))
  let stack = "cminorgen_match_callstack(ge, f, m, tm, cs, mem_nextblock(m), mem_nextblock(tm))"
  let alloc = "mem_alloc(tm, int_of_num(0), cminor_fn_stackspace(tf)) == (tm', sp)"
  let empty = "csharpminor_empty_env"
  let vars = "∀ vars : List[(Positive, Int)], "
  let ctx = cminorgen_stack_args + vars + (
    #|∀ tf : Cminor_function, ∀ ce : Cminorgen_compilenv, ∀ le : Csharpminor_temp_env, ∀ te : Cminor_env,
    #|∀ cs : Cminorgen_callstack, ∀ tm' : Mem, ∀ sp : Positive,
  )
  let size = "cminor_fn_stackspace(tf)"
  let conditions = (
    $|\{alloc} → \{size} <= two_power_nat(64) - int_of_num(1) →
    $|list_norepet(MAP(FST, vars)) → cminorgen_cenv_compat(ce, vars, \{size}) →
    $|cminorgen_cenv_separated(ce, vars) →
    $|(∀ id : Positive, !MEM(id, MAP(FST, vars)) → ptree_get(id, ce) == NONE) →
    $|mem_inject(f, m, tm) → \{stack} → cminorgen_match_temps(f, le, te) →
  )
  let start = "cminorgen_pending(ge, tm', sp, tf, ce, le, te, mem_nextblock(m), cs, f, \{empty}, m, vars)"
  lemma("cminorgen_alloc_initial_separation",
    "∀ f : \{inj}, ∀ m : Mem, ∀ tm : Mem, " + vars + (
      $|∀ tf : Cminor_function, ∀ ce : Cminorgen_compilenv, ∀ tm' : Mem, ∀ sp : Positive,
      $|\{alloc} → mem_inject(f, m, tm) → cminorgen_cenv_mem_separated(ce, vars, f, sp, m)
    ),
    seq([
      rw([thm("cminorgen_cenv_mem_separated")]), strip,
      @tactics.first_assum(h => op_meson([apply("mem_fresh_block_alloc", [h]), thm("mem_valid_block_inject_2")])),
    ]))
  lemma("cminorgen_pending_initial",
    ctx + conditions + start,
    seq([
      gens, @tactics.disch_then(alloc => {
        let initial = apply("cminorgen_alloc_initial_separation", [alloc])
        let block = apply("cminorgen_stack_block_alloc", [alloc])
        seq([
          strip, @tactics.assume_tac(alloc), rw([thm("cminorgen_pending")]),
          @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
            op_meson([block]), op_meson([]), op_meson([]), op_meson([]), op_meson([initial]),
            rw([thm("cminorgen_unbound"), thm("csharpminor_empty_env"), thm("ptree_gempty")]),
            @tactics.first_assum(h => {
              let right = apply("cminorgen_match_callstack_alloc_right", [h, alloc])
              op_meson([right, thm("cminorgen_cenv_remove_all")])
            }),
            op_meson([thm("mem_alloc_right_inject")]),
          ])),
        ])
      }),
    ]))
  let frame = "Cminorgen_Frame(ce, tf, e', le, te, sp, mem_nextblock(m), mem_nextblock(m'))"
  lemma("cminorgen_match_callstack_alloc_variables",
    ctx + (
      $|∀ e' : Csharpminor_env, ∀ m' : Mem, csharpminor_alloc_variables(\{empty}, m, vars, e', m') →
      $|\{conditions}
      $|  (∃ g : \{inj},
      $|    cminorgen_match_callstack(ge, g, m', tm', CONS(\{frame}, cs), mem_nextblock(m'), mem_nextblock(tm')) &&
      $|    mem_inject(g, m', tm'))
    ),
    seq([
      gens, @tactics.disch_then(source => {
        let run = apply("cminorgen_match_callstack_alloc_variables_rec", [source])
        let init = @bool.specl(@list.List([
          tm("(ge : Csharpminor_genv)"), tm("(f : \{inj})"), tm("(m : Mem)"), tm("(tm : Mem)"),
          tm("(vars : List[(Positive, Int)])"), tm("(tf : Cminor_function)"), tm("(ce : Cminorgen_compilenv)"),
          tm("(le : Csharpminor_temp_env)"), tm("(te : Cminor_env)"), tm("(cs : Cminorgen_callstack)"),
          tm("(tm' : Mem)"), tm("(sp : Positive)"),
        ]), thm("cminorgen_pending_initial"))
        seq([
          strip, @tactics.thenl(@tactics.subgoal_then(tm(start), h => {
            let complete = @drule.match_mp(run)(h)
            let facts = @simp.rewrite_rule(@list.List([thm("cminorgen_pending"), thm("cminorgen_cenv_remove")]))(complete)
            @tactics.choose_then(done => {
              let parts = @bool.conjuncts_rule(done).to_array()
              let inject = parts[parts.length() - 1]
              let (_, args) = @basics.strip_comb(@kernel.concl(inject))
              seq([@tactics.exists_tac(args.unsafe_nth(0)), @tactics.accept_tac(@bool.conj(parts[parts.length() - 2], inject))])
            })(facts)
          }), @list.List([seq([cminorgen_premises(init), op_meson([])])])),
        ])
      }),
    ]))
}
