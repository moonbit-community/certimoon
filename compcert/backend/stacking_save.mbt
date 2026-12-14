// CompCert v3.18, backend/Stackingproof.v. See stacking.mbt for the license.
// A store consumes one aligned cell. The tail of the list owns the rest
// of the save area and must preserve this cell and the surrounding frame.

///|
let stacking_mach_env : String =
  "∀ rao : (Mach_function, Mach_code, Word[64]) -> Bool, ∀ ge : Mach_genv, "

///|
fn stacking_save_slot() -> @kernel.Thm raise {
  let tm = @common.tm
  let pos = "(pos : Int)"
  let ty = "mreg_type((r : Mreg))"
  let sz = "typesize(\{ty})"
  let start = "align(\{pos}, \{sz})"
  let next = "\{start} + \{sz}"
  let stop = "bounds_size_callee_save_area_rec((rl : List[Mreg]), \{next})"
  let size = @bool.spec(tm(ty), thm("typesize_pos"))
  let aligned = (name : String) => @bool.spec(tm(pos), @drule.match_mp(thm(name))(size))
  let room = kildall_spec_at(thm("bounds_size_callee_save_area_rec_incr"), ["(rl : List[Mreg])", next])
  let bounds = @tactics.prove(tm((
    $|(\{pos} <= \{start} && \{start} <= \{stop}) && (\{start} <= \{next} && \{next} <= \{stop})
  )), seq([@tactics.mp_tac(size), @tactics.mp_tac(aligned("align_le")), @tactics.mp_tac(room), @int.int_arith_tac]))
  let chunk = tm("chunk_of_type(\{ty})")
  let by_size = @simp.rewrite_rule(@list.List([thm("stacking_size_type_chunk")]))
  let multiple = by_size(@bool.spec(chunk, thm("align_size_chunk_divides")))
  let trans = @int.integer_rule(tm((
    #|∀ a : Int, ∀ b : Int, ∀ c : Int, int_divides(a, b) && int_divides(b, c) → int_divides(a, c)
  )))
  let alignment = @drule.match_mp(trans)(@bool.conj(multiple, aligned("align_divides")))
  let cell = by_size(@bool.spec(chunk, thm("range_contains")))
  @tactics.prove(tm((
    #|∀ sp : Positive, ∀ pos : Int, ∀ r : Mreg, ∀ rl : List[Mreg], ∀ p : Massert, ∀ m : Mem,
    #|m_pred(sepconj(sep_range(sp, pos, bounds_size_callee_save_area_rec(CONS(r, rl), pos)), p), m) →
    $|m_pred(sepconj(sep_contains(chunk_of_type(\{ty}), sp, \{start}, (v : Val) => T),
    $|  sepconj(sep_range(sp, \{next}, \{stop}), p)), m)
  )), seq([
    @tactics.repeat_tac(@tactics.gen_tac), rw([thm("bounds_size_callee_save_area_rec")]),
    @tactics.disch_then(area => {
      let body = cminorgen_apply("range_drop_left", [@bool.conjunct1(bounds), area])
      let split = cminorgen_apply("range_split", [@bool.conjunct2(bounds), body])
      @tactics.accept_tac(@bool.mp(@drule.match_mp(cell)(split), alignment))
    }),
  ]))
}

///|
fn stacking_mach_rule(index : Int, args : Array[String]) -> @kernel.Thm raise {
  let common = [
    "(rao : (Mach_function, Mach_code, Word[64]) -> Bool)", "(ge : Mach_genv)",
    "(cs : List[Mach_stackframe])", "(fb : Positive)", "Vptr((sp : Positive), integers_zero)",
  ]
  kildall_spec_at(@bool.conjuncts_rule(thm("mach_step_rules")).unsafe_nth(index), common + args)
}

///|
fn stacking_silent_step(step : @kernel.Thm, rest : @kernel.Thm) -> @tactics.Tactic raise {
  seq([
    @tactics.match_mp_tac(cminorgen_apply("smallstep_star_left", [step, rest])),
    rw([thm("eapp"), @lists.thm("APPEND")]),
  ])
}

///|
fn stacking_save_cons(slot : @kernel.Thm, typed : @kernel.Thm, ih : @kernel.Thm) -> @tactics.Tactic raise {
  let tm = @common.tm
  let r = "(h : Mreg)"
  let ty = "mreg_type(\{r})"
  let sz = "typesize(\{ty})"
  let pos = "align((pos : Int), \{sz})"
  let rs = "(rs : Mach_regset)"
  let code = "stacking_save_callee_save_rec((t : List[Mreg]), \{pos} + \{sz}, (k : Mach_code))"
  let store_step = stacking_mach_rule(2, [
    r, "(integers_repr(\{pos}) : Word[64])", ty, code, rs, "(m : Mem)", "(m1 : Mem)", rs,
  ])
  let store_step = @simp.rewrite_rule(@list.List([thm("destroyed_by_setstack"), thm("mach_undef_regs")]))(store_step)
  let spec = "(v : Val) => val_inject((j : \{op_injection_type}), (ls : Linear_locset)(R(\{r})), v)"
  let write = kildall_spec_at(thm("stacking_contains_set_stack"), [spec, "\{rs}(\{r})"])
  let assoc = @equal.land_conv(@simp.rewr_conv(@equal.gsym(stacking_assoc())))
  let rs2 = tm("(rs2 : Mach_regset)")
  let m2 = tm("(m2 : Mem)")
  let tail = @tactics.prove(tm((
    #|∀ r : Mreg, ∀ rl : List[Mreg],
    #|(∀ x : Mreg, MEM(x, CONS(r, rl)) → is_callee_save(x)) →
    #|(∀ x : Mreg, MEM(x, rl) → is_callee_save(x))
  )), seq([rw([@lists.thm("MEM")]), op_meson([])]))
  cminorgen_intros(3, pre => {
    let cell = @drule.match_mp(slot)(pre[1])
    let inject = @bool.spec(tm(r), cminorgen_apply("stacking_agree_reg", [pre[2]]))
    let result = cminorgen_apply("stacking_load_result_inject", [inject, @bool.spec(tm(r), typed)])
    let store = @bool.mp(@simp.rewrite_rule(@list.List([]))(@drule.match_mp(write)(cell)), result)
    @tactics.x_choose_then(tm("(m1 : Mem)"))(pair => {
      let (stored, rest) = @bool.conj_pair(pair)
      let first = @bool.mp(store_step, stored)
      let access = @simp.rewrite_rule(@list.List([thm("mach_store_stack"), thm("val_offset_ptr")]))(stored)
      let perms = cminorgen_apply("mem_perm_store_1", [cminorgen_apply("mem_storev_store", [access])])
      let regs = @drule.match_mp(tail)(pre[0])
      let tail_run = @drule.match_mp(@drule.match_mp(ih)(regs))(stacking_swap(2, rest))
      @tactics.x_choose_then(rs2)(@tactics.x_choose_then(m2)(out => {
        let facts = @bool.conjuncts_rule(out).to_array()
        let saved = @equal.conv_rule(assoc, stacking_swap(2, facts[1]))
        seq([
          @tactics.exists_tac(rs2), @tactics.exists_tac(m2),
          rw([thm("stacking_save_callee_save_rec"), thm("stacking_contains_callee_saves"), saved, facts[3]]),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            stacking_silent_step(first, facts[0]), op_meson([perms, facts[2]]),
          ])),
        ])
      }))(@drule.match_mp(tail_run)(pre[2]))
    })(store)
  })
}

///|
fn prove_stacking_save_rec() -> Unit raise {
  let slot = stacking_save_slot()
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let nil = seq([
    gens, cminorgen_intros(3, pre => seq([
      @tactics.exists_tac(@common.tm("(rs : Mach_regset)")), @tactics.exists_tac(@common.tm("(m : Mem)")),
      rw([thm("stacking_save_callee_save_rec"), thm("stacking_contains_callee_saves"), thm("sep_pure"),
        cminorgen_apply("sep_drop", [pre[1]]), pre[2], @equal.gsym(thm("e0")), thm("smallstep_star_refl")]),
    ])),
  ])
  // The RV64 stack store leaves rs unchanged, so the temporary-register
  // premise from the generic statement is vacuous on this target.
  lemma("stacking_save_callee_save_rec_correct", stacking_mach_env + (
    $|∀ j : \{op_injection_type}, ∀ cs : List[Mach_stackframe], ∀ fb : Positive, ∀ sp : Positive, ∀ ls : Linear_locset,
    #|(∀ ty : Typ, ∀ r : Mreg, MEM(r, destroyed_by_setstack(ty)) → ls(R(r)) == Vundef) →
    #|(∀ r : Mreg, val_has_type(ls(R(r)), mreg_type(r))) →
    #|(∀ k : Mach_code, ∀ l : List[Mreg], ∀ pos : Int, ∀ rs : Mach_regset, ∀ m : Mem, ∀ p : Massert,
    #|(∀ r : Mreg, MEM(r, l) → is_callee_save(r)) →
    #|m_pred(sepconj(sep_range(sp, pos, bounds_size_callee_save_area_rec(l, pos)), p), m) →
    #|stacking_agree_regs(j, ls, rs) →
    #|(∃ rs' : Mach_regset, ∃ m' : Mem,
    #|  smallstep_star(mach_step(rao), ge,
    #|    Mach_State(cs, fb, Vptr(sp, integers_zero), stacking_save_callee_save_rec(l, pos, k), rs, m), NIL,
    #|    Mach_State(cs, fb, Vptr(sp, integers_zero), k, rs', m')) &&
    #|  m_pred(sepconj(stacking_contains_callee_saves(j, sp, pos, l, ls), p), m') &&
    #|  (∀ ofs : Int, ∀ kind : Perm_kind, ∀ perm : Permission,
    #|    mem_perm(m, sp, ofs, kind, perm) → mem_perm(m', sp, ofs, kind, perm)) &&
    #|  stacking_agree_regs(j, ls, rs')))
  ), seq([
    gens, cminorgen_intros(2, h => seq([
      @tactics.gen_tac, @tactics.thenl(@lists.list_induct_tac, @list.List([
        nil, @tactics.pop_assum(ih => seq([gens, stacking_save_cons(slot, h[1], ih)])),
      ])),
    ])),
  ]))
}

///|
fn prove_stacking_save() -> Unit raise {
  let tm = @common.tm
  let gen = @tactics.gen_tac
  let gens = @tactics.repeat_tac(gen)
  let b = stacking_bounds
  let fe = stacking_env
  let start = "fe_ofs_callee_save(\{fe})"
  let rl = "bounds_used_callee_save(\{b})"
  let ls1 = "ltl_undef_regs(destroyed_at_function_entry, ltl_call_regs(ls))"
  let rs1 = "mach_undef_regs(destroyed_at_function_entry, rs)"
  let used = @bool.spec(tm("bounds_function_bounds((f : Linear_function))"), thm("bounds_used_callee_save_prop"))
  let typed = @tactics.prove(tm((
    #|∀ ls : Linear_locset, (∀ r : Mreg, val_has_type(ls(R(r)), mreg_type(r))) →
    $|(∀ r : Mreg, val_has_type(\{ls1}(R(r)), mreg_type(r)))
  )), seq([
    gen, @tactics.disch_tac, gen, @tactics.match_mp_tac(thm("stacking_undef_regs_type")),
    kildall_asm_rw([thm("ltl_call_regs")]),
  ]))
  let temp = @tactics.prove(tm((
    #|∀ ls : Linear_locset, ∀ ty : Typ, ∀ r : Mreg,
    $|MEM(r, destroyed_by_setstack(ty)) → \{ls1}(R(r)) == Vundef
  )), op_meson([thm("stacking_destroyed_by_setstack_function_entry"), thm("stacking_ltl_undef_regs_same")]))
  let not_clobbered = @tactics.prove(tm((
    #|∀ r : Mreg, is_callee_save(r) → !MEM(r, destroyed_at_function_entry)
  )), seq([
    @tactics.mp_tac(thm("stacking_destroyed_at_function_entry_caller_save")),
    rw([thm("stacking_no_callee_saves"), @equal.gsym(@lists.thm("EX_MEM"))]), op_meson([]),
  ]))
  let same = @tactics.prove(tm((
    #|∀ f : Linear_function, ∀ ls : Linear_locset, ∀ ls0 : Linear_locset, agree_callee_save(ls, ls0) →
    $|(∀ r : Mreg, MEM(r, \{rl}) → \{ls1}(R(r)) == ls0(R(r)))
  )), seq([
    gens, rw([thm("agree_callee_save")]), @tactics.disch_then(agree => seq([
      gen, @tactics.disch_then(mem => {
        let saved = @bool.mp(@bool.spec(tm("(r : Mreg)"), used), mem)
        let live = @drule.match_mp(not_clobbered)(saved)
        let read = @drule.match_mp(thm("stacking_ltl_undef_regs_others"))(live)
        seq([
          @tactics.mp_tac(@bool.spec(tm("R((r : Mreg))"), agree)),
          rw([thm("callee_save_loc"), saved, read, thm("ltl_call_regs")]),
        ])
      }),
    ])),
  ]))
  let fields = @bool.conjuncts_rule(@bool.spec(tm("bounds_function_bounds((f : Linear_function))"),
    thm("stacklayout_make_env_fields"))).to_array()
  let save = kildall_spec_at(thm("stacking_save_callee_save_rec_correct"), [
    "(rao : (Mach_function, Mach_code, Word[64]) -> Bool)", "(ge : Mach_genv)", "(j : \{op_injection_type})",
    "(cs : List[Mach_stackframe])", "(fb : Positive)", "(sp : Positive)",
    "ltl_undef_regs(destroyed_at_function_entry, ltl_call_regs((ls : Linear_locset)))",
  ])
  let save = @bool.mp(save, @bool.spec(tm("(ls : Linear_locset)"), temp))
  let rename = @simp.rewrite_rule(@list.List([thm("massert_eqv_eq")]))(thm("stacking_contains_callee_saves_exten"))
  lemma("stacking_save_callee_save_correct", stacking_mach_env + (
    $|∀ f : Linear_function, ∀ j : \{op_injection_type}, ∀ ls : Linear_locset, ∀ ls0 : Linear_locset,
    #|∀ rs : Mach_regset, ∀ sp : Positive, ∀ cs : List[Mach_stackframe], ∀ fb : Positive, ∀ k : Mach_code,
    #|∀ m : Mem, ∀ p : Massert,
    $|m_pred(sepconj(sep_range(sp, \{start}, bounds_size_callee_save_area(\{b}, \{start})), p), m) →
    #|(∀ r : Mreg, val_has_type(ls(R(r)), mreg_type(r))) →
    #|agree_callee_save(ls, ls0) → stacking_agree_regs(j, ls, rs) →
    #|(∃ rs' : Mach_regset, ∃ m' : Mem,
    #|  smallstep_star(mach_step(rao), ge,
    $|    Mach_State(cs, fb, Vptr(sp, integers_zero), stacking_save_callee_save(\{fe}, k), \{rs1}, m), NIL,
    #|    Mach_State(cs, fb, Vptr(sp, integers_zero), k, rs', m')) &&
    $|  m_pred(sepconj(stacking_contains_callee_saves(j, sp, \{start}, \{rl}, ls0), p), m') &&
    #|  (∀ ofs : Int, ∀ kind : Perm_kind, ∀ perm : Permission,
    #|    mem_perm(m, sp, ofs, kind, perm) → mem_perm(m', sp, ofs, kind, perm)) &&
    $|  stacking_agree_regs(j, \{ls1}, rs'))
  ), seq([
    gens, cminorgen_intros(4, pre => {
      let call = cminorgen_apply("stacking_agree_regs_call_regs", [pre[3]])
      let agree = @bool.spec(tm("destroyed_at_function_entry"), cminorgen_apply("stacking_agree_regs_undef_regs", [call]))
      let area = @simp.rewrite_rule(@list.List([thm("bounds_size_callee_save_area")]))(pre[0])
      let run = @bool.spec(tm("(k : Mach_code)"), @bool.mp(save, @drule.match_mp(typed)(pre[1])))
      let result = @drule.match_mp(@drule.match_mp(@drule.match_mp(run)(used))(area))(agree)
      let values = @drule.match_mp(@bool.spec(tm("(f : Linear_function)"), same))(pre[2])
      let equal = @drule.match_mp(rename)(values)
      seq([rw([thm("stacking_save_callee_save"), fields[6], equal, @class.thm("ETA_AX")]),
        @tactics.accept_tac(result)])
    }),
  ]))
}
