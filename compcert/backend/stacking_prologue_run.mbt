// CompCert v3.18, backend/Stackingproof.v, by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. See LICENSE.
//
// function_prologue_correct takes the return-address predicate and
// both global environments explicitly. It does not depend on the
// existence of a return address, which is only needed at calls.

///|
fn stacking_choose(
  names : Array[String], h : @kernel.Thm, finish : @tactics.ThmTactic,
) -> @tactics.Tactic raise {
  fn bind_at(i : Int, fact : @kernel.Thm) -> @tactics.Tactic raise {
    if i == names.length() {
      finish(fact)
    } else {
      @tactics.x_choose_then(@common.tm(names[i]))(next => bind_at(i + 1, next))(fact)
    }
  }
  bind_at(0, h)
}

///|
/// After saving registers, establish the two slot assertions without
/// writing any memory. Reassemble the live regions, then restore the
/// permission assertion across both link stores and the save loop.
fn stacking_finish_frame(
  ranges : @kernel.Thm, link : @kernel.Thm, ret : @kernel.Thm,
  saves : @kernel.Thm, aligned : Array[@kernel.Thm],
) -> @tactics.Tactic raise {
  let assoc = stacking_assoc()
  let group = @equal.land_conv(@simp.rewr_conv(@equal.gsym(assoc)))
  let whole = @equal.conv_rule(group, ranges)
  let before = cminorgen_apply("mconj_intro", [whole, whole])
  let post = @bool.conjuncts_rule(saves).to_array()
  let init = (name : String, h : @kernel.Thm, align : @kernel.Thm) => {
    let slots = cminorgen_apply("stacking_initial_" + name, [h, align])
    kildall_spec_at(slots, ["(j' : \{op_injection_type})", "(ls : Linear_locset)"])
  }
  let locals = init("local", stacking_swap(5, post[1]), aligned[1])
  let all = stacking_swap(2, init("outgoing", stacking_swap(2, locals), aligned[0]))
  let perms = (h : @kernel.Thm) => cminorgen_apply("stacking_store_stack_perm", [h])
  seq([
    rw([thm("stacking_frame_contents")]),
    @tactics.match_mp_tac(cminorgen_apply("stacking_frame_preserved", [before])),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([rw([thm("stacking_frame_contents_1"), assoc]), @tactics.accept_tac(all)]),
      op_meson([perms(link), perms(ret), post[2]]),
    ])),
  ])
}

///|
fn prove_stacking_prologue() -> Unit raise {
  let tm = @common.tm
  let fe = stacking_env
  let b = tm("bounds_function_bounds((f : Linear_function))")
  let aligned = @bool.conjuncts_rule(@bool.spec(b, thm("stacklayout_frame_env_aligned"))).to_array()
  let alloc = tm("mem_alloc((m1' : Mem), int_of_num(0), fe_size(\{fe}))")
  let pair = @bool.ispec(alloc, @pair.thm("PAIR_SURJECTIVE"))
  let save = kildall_spec_at(thm("stacking_save_callee_save_correct"), [
    "(rao : (Mach_function, Mach_code, Word[64]) -> Bool)", "(tge : Mach_genv)", "(f : Linear_function)",
    "(j' : \{op_injection_type})", "(ls : Linear_locset)", "(ls0 : Linear_locset)",
    "(rs : Mach_regset)", "(sp' : Positive)", "(cs : List[Mach_stackframe])",
    "(fb : Positive)", "(k : Mach_code)",
  ])
  let sp = "Vptr(sp', integers_zero)"
  let witnesses = [
    "(j' : \{op_injection_type})", "(rs' : Mach_regset)", "(m2' : Mem)", "(sp' : Positive)",
    "(m3' : Mem)", "(m4' : Mem)", "(m5' : Mem)",
  ]
  let output = (
    $|(∃ j' : \{op_injection_type}, ∃ rs' : Mach_regset, ∃ m2' : Mem, ∃ sp' : Positive,
    #| ∃ m3' : Mem, ∃ m4' : Mem, ∃ m5' : Mem,
    #|  mem_alloc(m1', int_of_num(0), mach_fn_stacksize(tf)) == (m2', sp') &&
    $|  mach_store_stack(m2', \{sp}, tptr, mach_fn_link_ofs(tf), parent) == SOME(m3') &&
    $|  mach_store_stack(m3', \{sp}, tptr, mach_fn_retaddr_ofs(tf), ra) == SOME(m4') &&
    #|  smallstep_star(mach_step(rao), tge,
    $|    Mach_State(cs, fb, \{sp}, stacking_save_callee_save(\{fe}, k), rs1, m4'), NIL,
    $|    Mach_State(cs, fb, \{sp}, k, rs', m5')) &&
    #|  stacking_agree_regs(j', ls1, rs') && stacking_agree_locs(f, ls1, ls0) &&
    $|  m_pred(sepconj(stacking_frame_contents(f, j', sp', ls1, ls0, parent, ra), \{stacking_frame_tail}), m5') &&
    $|  j'(sp) == SOME((sp', \{stacking_frame_lo})) && inject_incr(j, j'))
  )
  lemma("stacking_function_prologue_correct", (
    #|∀ rao : (Mach_function, Mach_code, Word[64]) -> Bool, ∀ ge : Linear_genv, ∀ tge : Mach_genv,
    #|∀ f : Linear_function, ∀ tf : Mach_function, stacking_transf_function(f) == OK(tf) →
    $|(∀ j : \{op_injection_type}, ∀ ls : Linear_locset, ∀ ls0 : Linear_locset, ∀ ls1 : Linear_locset,
    #| ∀ rs : Mach_regset, ∀ rs1 : Mach_regset, ∀ m1 : Mem, ∀ m1' : Mem, ∀ m2 : Mem, ∀ sp : Positive,
    #| ∀ parent : Val, ∀ ra : Val, ∀ cs : List[Mach_stackframe], ∀ fb : Positive, ∀ k : Mach_code, ∀ p : Massert,
    #| stacking_agree_regs(j, ls, rs) → agree_callee_save(ls, ls0) →
    #| lineartyping_agree_outgoing_arguments(linear_fn_sig(f), ls, ls0) →
    #| (∀ r : Mreg, val_has_type(ls(R(r)), mreg_type(r))) →
    $| ls1 == \{stacking_call_ls} → rs1 == mach_undef_regs(destroyed_at_function_entry, rs) →
    #| mem_alloc(m1, int_of_num(0), linear_fn_stacksize(f)) == (m2, sp) →
    #| val_has_type(parent, tptr) → val_has_type(ra, tptr) →
    $| \{stacking_injection_pre} → \{output})
  ), seq([
    @tactics.repeat_tac(@tactics.gen_tac), @tactics.disch_then(ok => seq([
      @tactics.repeat_tac(@tactics.gen_tac), cminorgen_intros(10, h => {
        let size = cminorgen_apply("stacking_size_no_overflow", [ok])
        let alloc_rule = cminorgen_apply("stacking_alloc_frame", [size, h[9], h[6]])
        let locs = cminorgen_apply("stacking_call_agree_locs", [h[1], h[2]])
        let store = (area : @kernel.Thm, index : Int, typed : @kernel.Thm) =>
          cminorgen_apply("stacking_store_link", [stacking_swap(index, area), aligned[index], typed])
        let facts = [cminorgen_apply("stacking_unfold_transf_function", [ok]),
          thm("mach_fn_stacksize"), thm("mach_fn_link_ofs"), thm("mach_fn_retaddr_ofs"), h[4], h[5]]
        stacking_choose([witnesses[2], witnesses[3]], pair, fresh =>
          stacking_choose([witnesses[0]], @drule.match_mp(alloc_rule)(fresh), mapped => {
            let pieces = @bool.conjuncts_rule(mapped).to_array()
            let (ranges, grow, image) = (pieces[0], pieces[1], pieces[2])
            let regs = cminorgen_apply("stacking_agree_regs_inject_incr", [h[0], grow])
            let split = cminorgen_apply("stacklayout_frame_env_separated", [ranges])
            stacking_choose([witnesses[4]], store(split, 3, h[7]), first => {
              let (link, rest) = @bool.conj_pair(first)
              stacking_choose([witnesses[5]], store(stacking_swap(3, rest), 4, h[8]), second => {
                let (ret, area) = @bool.conj_pair(second)
                let ready = stacking_swap(5, stacking_swap(4, area))
                let run = rtlgen_apply(save, [ready, h[3], h[1], regs])
                stacking_choose([witnesses[1], witnesses[6]], run, saved => {
                  let post = @bool.conjuncts_rule(saved).to_array()
                  seq([
                    rw(facts), seq(witnesses.map(x => @tactics.exists_tac(tm(x)))),
                    rw([fresh, link, ret, post[0], post[3], locs, image, grow]),
                    stacking_finish_frame(ranges, link, ret, saved, aligned),
                  ])
                })
              })
            })
          }))
      }),
    ])),
  ]))
}
