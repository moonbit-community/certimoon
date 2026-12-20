// CompCert v3.18, backend/Stackingproof.v. See stacking.mbt for the license.
// Each load restores one register. The tail can restore the same register
// again, so the induction distinguishes membership in the tail.

///|
fn define_stacking_agree_unused() -> Unit raise {
  def("stacking_agree_unused", (
    $|∀ f : Linear_function, ∀ j : \{op_injection_type}, ∀ ls0 : Linear_locset, ∀ rs : Mach_regset,
    #|stacking_agree_unused(f, j, ls0, rs) ==
    $|  (∀ r : Mreg, !bounds_mreg_within_bounds(\{stacking_bounds}, r) → val_inject(j, ls0(R(r)), rs(r)))
  ))
}


///|
fn prove_stacking_restore_rec() -> Unit raise {
  let tm = @common.tm
  let gen = @tactics.gen_tac
  let gens = @tactics.repeat_tac(gen)
  let j = "∀ j : \{op_injection_type}, "
  let b = stacking_bounds
  let r = "(h : Mreg)"
  let ty = "mreg_type(\{r})"
  let sz = "typesize(\{ty})"
  let start = "align((ofs : Int), \{sz})"
  let code = "stacking_restore_callee_save_rec((t : List[Mreg]), \{start} + \{sz}, (k : Mach_code))"
  let load_step = stacking_mach_rule(1, [
    "(integers_repr(\{start}) : Word[64])", ty, r, code, "(rs : Mach_regset)", "(m : Mem)", "(v : Val)",
  ])
  let used = @tactics.prove(tm((
    #|∀ f : Linear_function, ∀ h : Mreg, ∀ t : List[Mreg],
    $|(∀ r : Mreg, MEM(r, CONS(h, t)) → bounds_mreg_within_bounds(\{b}, r)) →
    $|bounds_mreg_within_bounds(\{b}, h) && (∀ r : Mreg, MEM(r, t) → bounds_mreg_within_bounds(\{b}, r))
  )), seq([rw([@lists.thm("MEM")]), op_meson([])]))
  let preserve = @tactics.prove(tm("∀ f : Linear_function, " + j + (
    #|∀ ls0 : Linear_locset, ∀ rs : Mach_regset, ∀ h : Mreg, ∀ v : Val,
    $|stacking_agree_unused(f, j, ls0, rs) → bounds_mreg_within_bounds(\{b}, h) →
    #|stacking_agree_unused(f, j, ls0, emap_set(h, v, rs))
  )), seq([
    rw([thm("stacking_agree_unused"), thm("emap_set")]), @tactics.repeat_tac(@tactics.strip_tac),
    @class.cond_cases_tac, op_meson([]),
  ]))
  let updated = @tactics.prove(tm(j + (
    #|∀ ls0 : Linear_locset, ∀ h : Mreg, ∀ t : List[Mreg], ∀ rs : Mach_regset, ∀ rs' : Mach_regset, ∀ v : Val,
    #|val_inject(j, ls0(R(h)), v) →
    #|(∀ r : Mreg, MEM(r, t) → val_inject(j, ls0(R(r)), rs'(r))) →
    #|(∀ r : Mreg, !MEM(r, t) → rs'(r) == emap_set(h, v, rs, r)) →
    #|(∀ r : Mreg, MEM(r, CONS(h, t)) → val_inject(j, ls0(R(r)), rs'(r))) &&
    #|(∀ r : Mreg, !MEM(r, CONS(h, t)) → rs'(r) == rs(r))
  )), seq([
    gens, cminorgen_intros(3, pre => seq([
      @tactics.conj_tac, gen, @tactics.mp_tac(@bool.spec(tm("(r : Mreg)"), pre[2])),
      rw([@lists.thm("MEM"), thm("emap_set")]), @class.cond_cases_tac, op_meson([pre[0], pre[1]]),
    ])),
  ]))
  let nil = seq([
    gens, cminorgen_intros(3, pre => seq([
      @tactics.exists_tac(tm("(rs : Mach_regset)")),
      rw([thm("stacking_restore_callee_save_rec"), @lists.thm("MEM"), pre[1],
        @equal.gsym(thm("e0")), thm("smallstep_star_refl")]),
    ])),
  ])
  let cons = @tactics.pop_assum(ih => seq([
    gens, cminorgen_intros(3, pre => {
      let cells = @simp.rewrite_rule(@list.List([thm("stacking_contains_callee_saves")]))(pre[0])
      let read = cminorgen_apply("stacking_contains_get_stack", [cminorgen_apply("sep_proj1", [cells])])
      let rest = cminorgen_apply("sep_proj2", [cells])
      let (head, tail) = @bool.conj_pair(@drule.match_mp(used)(pre[2]))
      let next = @drule.match_mp(@drule.match_mp(preserve)(pre[1]))(head)
      let last = tm("(rs' : Mach_regset)")
      let v = tm("(v : Val)")
      @tactics.x_choose_then(v)(pair => {
        let (load, injected) = @bool.conj_pair(@simp.rewrite_rule(@list.List([]))(pair))
        let run = kildall_spec_at(@drule.match_mp(ih)(rest), [
          "emap_set(\{r}, (v : Val), (rs : Mach_regset))", "(k : Mach_code)",
        ])
        let finish = @bool.mp(@bool.mp(run, @bool.spec(v, next)), tail)
        @tactics.x_choose_then(last)(out => {
          let facts = @bool.conjuncts_rule(out).to_array()
          let post = @drule.match_mp(@drule.match_mp(@drule.match_mp(updated)(injected))(facts[1]))(facts[2])
          seq([
            @tactics.exists_tac(last), rw([thm("stacking_restore_callee_save_rec"), facts[3]]),
            @tactics.thenl(@tactics.conj_tac, @list.List([
              stacking_silent_step(@bool.mp(load_step, load), facts[0]), @tactics.accept_tac(post),
            ])),
          ])
        })(finish)
      })(read)
    }),
  ]))
  lemma("stacking_restore_callee_save_rec_correct", stacking_mach_env + "∀ f : Linear_function, " + j + (
    #|∀ cs : List[Mach_stackframe], ∀ fb : Positive, ∀ sp : Positive, ∀ ls0 : Linear_locset, ∀ m : Mem,
    #|∀ l : List[Mreg], ∀ ofs : Int, ∀ rs : Mach_regset, ∀ k : Mach_code,
    #|m_pred(stacking_contains_callee_saves(j, sp, ofs, l, ls0), m) →
    #|stacking_agree_unused(f, j, ls0, rs) →
    $|(∀ r : Mreg, MEM(r, l) → bounds_mreg_within_bounds(\{b}, r)) →
    #|(∃ rs' : Mach_regset,
    #|  smallstep_star(mach_step(rao), ge,
    #|    Mach_State(cs, fb, Vptr(sp, integers_zero), stacking_restore_callee_save_rec(l, ofs, k), rs, m), NIL,
    #|    Mach_State(cs, fb, Vptr(sp, integers_zero), k, rs', m)) &&
    #|  (∀ r : Mreg, MEM(r, l) → val_inject(j, ls0(R(r)), rs'(r))) &&
    #|  (∀ r : Mreg, !MEM(r, l) → rs'(r) == rs(r)) &&
    #|  stacking_agree_unused(f, j, ls0, rs'))
  ), seq([
    gen, gen, gen, gen, gen, gen, gen, gen, gen,
    @tactics.thenl(@lists.list_induct_tac, @list.List([nil, cons])),
  ]))
}

///|
fn prove_stacking_restore() -> Unit raise {
  let tm = @common.tm
  let b = stacking_bounds
  let fe = stacking_env
  let fields = @bool.conjuncts_rule(@bool.spec(tm("bounds_function_bounds((f : Linear_function))"),
    thm("stacklayout_make_env_fields"))).to_array()
  let used = @bool.spec(tm("bounds_function_bounds((f : Linear_function))"), thm("bounds_used_callee_save_prop"))
  let within = @tactics.prove(tm((
    $|∀ f : Linear_function, ∀ r : Mreg, MEM(r, bounds_used_callee_save(\{b})) → bounds_mreg_within_bounds(\{b}, r)
  )), seq([rw([thm("bounds_mreg_within_bounds")]), op_meson([])]))
  let restore = kildall_spec_at(thm("stacking_restore_callee_save_rec_correct"), [
    "(rao : (Mach_function, Mach_code, Word[64]) -> Bool)", "(ge : Mach_genv)", "(f : Linear_function)",
  ])
  lemma("stacking_restore_callee_save_correct", stacking_mach_env + (
    $|∀ f : Linear_function, ∀ m : Mem, \{stacking_frame_args}
    #|∀ p : Massert, ∀ rs : Mach_regset, ∀ k : Mach_code, ∀ cs : List[Mach_stackframe], ∀ fb : Positive,
    $|\{stacking_frame_pre} → stacking_agree_unused(f, j, ls0, rs) →
    #|(∃ rs' : Mach_regset,
    #|  smallstep_star(mach_step(rao), ge,
    $|    Mach_State(cs, fb, Vptr(sp, integers_zero), stacking_restore_callee_save(\{fe}, k), rs, m), NIL,
    #|    Mach_State(cs, fb, Vptr(sp, integers_zero), k, rs', m)) &&
    #|  (∀ r : Mreg, is_callee_save(r) → val_inject(j, ls0(R(r)), rs'(r))) &&
    #|  (∀ r : Mreg, !is_callee_save(r) → rs'(r) == rs(r)))
  ), seq([
    @tactics.repeat_tac(@tactics.gen_tac), cminorgen_intros(2, pre => {
      let frame = @simp.rewrite_rule(@list.List([
        thm("stacking_frame_contents"), thm("stacking_frame_contents_1"),
      ]))(pre[0])
      let live = @simp.rewrite_rule(@list.List([stacking_assoc()]))(cminorgen_apply("mconj_proj1", [frame]))
      let cells = cminorgen_apply("sep_pick5", [live])
      let run = kildall_spec_at(@drule.match_mp(@drule.match_mp(restore)(cells))(pre[1]), [
        "(cs : List[Mach_stackframe])", "(fb : Positive)", "(k : Mach_code)",
      ])
      let last = tm("(rs' : Mach_regset)")
      @tactics.x_choose_then(last)(out => {
        let facts = @bool.conjuncts_rule(out).to_array()
        let unused = @simp.rewrite_rule(@list.List([
          thm("stacking_agree_unused"), thm("bounds_mreg_within_bounds"),
        ]))(facts[3])
        seq([
          @tactics.exists_tac(last), rw([thm("stacking_restore_callee_save"), fields[6], facts[0]]),
          @tactics.conj_tac, op_meson([unused, used, facts[1], facts[2]]),
        ])
      })(@bool.mp(run, @bool.spec(tm("(f : Linear_function)"), within)))
    }),
  ]))
}
