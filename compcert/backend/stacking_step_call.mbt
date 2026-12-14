// CompCert v3.18, backend/Stackingproof.v. See stacking_states.mbt.
// Calls push the current frame. Tail calls and returns first execute
// the restoration code, then use the two links and release the frame.

///|
fn stacking_call_target(
  hs : Array[@kernel.Thm], regs : @kernel.Thm, memory : @kernel.Thm, finish : @tactics.ThmTactic,
) -> @tactics.Tactic raise {
  let globals = cminorgen_apply("sep_proj2", [cminorgen_apply("sep_proj2", [memory])])
  let lookup = cminorgen_apply("stacking_find_function_translated", [
    stacking_hyp(hs, "stacking_match_prog"), regs, globals, stacking_hyp(hs, "linear_find_function"),
  ])
  stacking_choose(["(callee : Positive)", "(target : Mach_fundef)"], lookup, finish)
}

///|
/// Transfer ownership of the current frame to the pair of saved
/// continuations without touching memory.
fn stacking_push_frame(stacks : @kernel.Thm, frame : @kernel.Thm) -> @kernel.Thm raise {
  let args = linearize_args(@kernel.concl(stacks))
  let stack = linearize_mk("stacking_stack_contents", [args[1], args[2], args[3]])
  let cons = @simp.rewr_conv(thm("stacking_stack_contents_cons"))(stack)
  let group = @equal.land_conv(@simp.rewr_conv(@equal.gsym(stacking_assoc())))
  @equal.subs(@list.List([@equal.sym(cons)]), @equal.conv_rule(group, frame))
}

///|
fn stacking_step_call(offsets : @kernel.Thm) -> @tactics.Tactic raise {
  let arguments = @tactics.prove(@common.tm((
    #|∀ b : Bounds, ∀ sg : Signature, size_arguments(sg) <= bounds_bound_outgoing(b) →
    #| (∀ ofs : Int, ∀ ty : Typ, MEM(S(Outgoing, ofs, ty), regs_of_rpairs(loc_arguments(sg))) →
    #|    bounds_slot_within_bounds(b, Outgoing, ofs, ty))
  )), seq([
    rw([thm("bounds_slot_within_bounds")]),
    op_meson([thm("loc_arguments_bounded"),
      @int.int_arith(@common.tm("∀ x : Int, ∀ y : Int, ∀ z : Int, x <= y → y <= z → x <= z"))]),
  ]))
  g => {
    let hs = g.0.to_array().map(a => a.1)
    let h = (name : String) => stacking_hyp(hs, name)
    let tail = h("is_tail")
    let current = h("genv_find_funct_ptr")
    let ok = h("stacking_transf_function")
    let frame = h("m_pred")
    let regs = h("stacking_agree_regs")
    let suffix = cminorgen_apply("stacking_is_tail_transf_function", [ok, tail])
    let code = @simp.rewrite_rule(@list.List([thm("stacking_transl_code_eq"), thm("stacking_transl_instr")]))(suffix)
    let address = @drule.match_mp(offsets)(code)
    let args = @drule.match_mp(arguments)(stacking_bound(tail))
    let rest = cminorgen_apply("sep_proj2", [frame])
    stacking_call_target(hs, regs, rest, target =>
      stacking_choose(["(ofs : Word[64])"], address, ra => {
        let facts = @bool.conjuncts_rule(target).to_array()
        let fb = @kernel.rand(@equal.lhs(@kernel.concl(current)))
        let ptr = @bool.specl(@list.List([fb, @kernel.rand(@kernel.concl(ra))]), thm("Vptr_has_type"))
        let stacks = cminorgen_apply("stacking_match_stacks_cons", [
          cminorgen_apply("is_tail_cons_left", [tail]), current, ok,
          @kernel.refl(@equal.lhand(@kernel.concl(ra))), h("inj_sp"), ptr,
          h("stacking_agree_locs"), args, h("stacking_match_stacks"),
        ])
        let call = stacking_related(1, [stacks, facts[2], facts[1], regs, stacking_push_frame(stacks, frame)])
        stacking_single(call, 7, [facts[0], current, ra])
      }))(g)
  }
}

///|
fn stacking_step_exit(tailcall : Bool) -> @tactics.Tactic {
  g => {
    let hs = g.0.to_array().map(a => a.1)
    let h = (name : String) => stacking_hyp(hs, name)
    let apply = cminorgen_apply
    let plus = linearize_args(@basics.dest_conj(@basics.dest_exists(g.1).1).0)
    let state = linearize_args(plus[2])
    let k = @kernel.rand(state[3])
    let swap = @simp.rewrite_rule(@list.List([thm("massert_eqv_eq")]))(thm("sep_swap23"))
    let frame = @equal.conv_rule(@equal.land_conv(@simp.rewr_conv(swap)), h("m_pred"))
    let restore = apply("stacking_function_epilogue_correct", [
      h("stacking_transf_function"), frame, h("stacking_agree_regs"), h("stacking_agree_locs"),
      h("inj_sp"), h("mem_free"),
    ])
    let exit = @bool.specl(@list.List([@kernel.rand(plus[0]), plus[1], k, state[0], state[1]]), restore)
    stacking_choose(["(tr1 : Mach_regset)", "(mem1 : Mem)"], exit, post => {
      let out = @bool.conjuncts_rule(post).to_array()
      let regs = out[4]
      let memory = stacking_swap(2, out[6])
      let stacks = h("stacking_match_stacks")
      let finish = (next : @kernel.Thm, rule : Int, facts : Array[@kernel.Thm]) => {
        let silent = @common.tm("(NIL : List[Event])")
        let target = @kernel.rand(@kernel.concl(next))
        let right = @bool.specl(@list.List([silent, target, silent]), apply("smallstep_plus_right", [out[3]]))
        stacking_success(next, @tactics.thenl(cminorgen_premises(right), @list.List([
          stacking_mach(rule, facts + [h("genv_find_funct_ptr"), out[0], out[1], out[2]]),
          rw([thm("eapp"), @lists.thm("APPEND")]),
        ])))
      }
      if tailcall {
        let size = apply("lineartyping_wt_state_tailcall", [h("lineartyping_wt_state")])
        let possible = apply("zero_size_arguments_tailcall_possible", [size])
        let same = apply("stacking_match_stacks_change_sig", [stacks, possible])
        stacking_call_target(hs, regs, memory, target => {
          let facts = @bool.conjuncts_rule(target).to_array()
          finish(stacking_related(1, [same, facts[2], facts[1], regs, memory]), 8, [facts[0]])
        })
      } else {
        finish(stacking_related(2, [stacks, regs, memory]), 14, [])
      }
    })(g)
  }
}
