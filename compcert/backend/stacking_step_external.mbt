// CompCert v3.18, backend/Stackingproof.v, builtin and external calls.
// See stacking_states.mbt for the license.

///|
// An external call can change both the memory injection and the result.
// Group the current frame (if any) with the caller stack as the part
// that the parallel call must preserve. Undo this grouping afterwards.
fn stacking_call_layout(builtin : Bool, before : Bool, h : @kernel.Thm) -> @kernel.Thm raise {
  let assoc = stacking_assoc()
  let comm = @simp.rewrite_rule(@list.List([thm("massert_eqv_eq")]))(thm("sep_comm"))
  let top = (rule : @kernel.Thm, fact : @kernel.Thm) =>
    @equal.conv_rule(@equal.land_conv(@simp.rewr_conv(rule)), fact)
  let first = if builtin || !before { top(@equal.gsym(assoc), h) } else { h }
  let swapped = top(comm, first)
  if builtin || before { top(assoc, swapped) } else { swapped }
}

///|
// Unpack the two classes of registers written by a builtin.
fn stacking_builtin_bounds(tail : @kernel.Thm) -> (@kernel.Thm, @kernel.Thm, @kernel.Thm) raise {
  let (regs, slots) = @bool.conj_pair(stacking_bound(tail))
  let r = @common.tm("(r : Mreg)")
  let rule = @bool.spec(r, regs)
  let (out, lost) = @basics.dest_disj(@basics.dest_imp(@kernel.concl(rule)).0)
  let bound = (term : @kernel.Term, fact : @kernel.Thm) => @bool.gen(r, @bool.disch(term, @bool.mp(rule, fact)))
  (bound(out, @bool.disj1(@kernel.assume_rule(out), lost)), bound(lost, @bool.disj2(out, @kernel.assume_rule(lost))), slots)
}

///|
fn stacking_step_external(builtin : Bool) -> @tactics.Tactic raise {
  let tm = @common.tm
  let res = tm("(res : Builtin_res[Mreg])")
  let apply = cminorgen_apply
  g => {
    let hs = g.0.to_array().map(a => a.1)
    let fact = (name : String) => stacking_hyp(hs, name)
    let sep = fact("m_pred")
    let typed = fact("lineartyping_wt_state")
    let agree = fact("stacking_agree_regs")
    let stacks = fact("stacking_match_stacks")
    let prog = fact("stacking_match_prog")
    let senv = apply("stacking_senv_preserved", [prog])
    let lookup = fact("genv_find_funct_ptr")
    let args = if builtin {
      let valid = @simp.rewrite_rule(@list.List([@equal.gsym(@lists.thm("ALL_MEM"))]))(
        apply("lineartyping_wt_state_builtin", [typed]))
      let (_, _, slots) = stacking_builtin_bounds(fact("is_tail"))
      let state = apply("sep_proj2", [stacking_swap(2, sep)])
      apply("stacking_transl_builtin_args_correct", [
        fact("inj_sp"), agree, state, fact("eval_builtin_args"), valid, slots,
      ])
    } else {
      let outgoing = @bool.conjunct2(apply("lineartyping_wt_callstate_agree", [typed]))
      @simp.rewrite_rule(@list.List([thm("linear_funsig")]))(
        apply("stacking_transl_external_arguments", [stacks, agree, outgoing, apply("sep_proj1", [sep])]))
    }
    stacking_choose(["(vargs2 : List[Val])"], args, values => {
      let (eval, vinj) = @bool.conj_pair(values)
      let call = apply("external_call_parallel_rule", [
        fact("external_call"), stacking_call_layout(builtin, true, sep), vinj,
      ])
      stacking_choose(["(j2 : \{op_injection_type})", "(v2 : Val)", "(tm2 : Mem)"], call, after => {
        let fields = @bool.conjuncts_rule(after).to_array()
        let invoked = apply("external_call_symbols_preserved", [senv, fields[0]])
        let result = fields[1]
        let restored = stacking_call_layout(builtin, false, fields[2])
        let incr = fields[3]
        let next = apply("stacking_match_stacks_change_meminj", [incr, stacks])
        let current = apply("stacking_agree_regs_inject_incr", [agree, incr])
        let saved = if builtin { stacking_swap(2, restored) } else { restored }
        let frames = apply("stacking_stack_contents_change_meminj", [incr, saved])
        if builtin {
          let symbols = apply("stacking_symbols_preserved", [prog])
          let values = apply("eval_builtin_args_preserved", [symbols, eval])
          let tail = fact("is_tail")
          let (written, destroyed, _) = stacking_builtin_bounds(tail)
          let kill = tm("destroyed_by_builtin((ef : External_function))")
          let vres = tm("(vres : Val)")
          let undef = @bool.spec(kill, apply("stacking_agree_regs_undef_regs", [current]))
          let regs = @bool.spec(res, apply("stacking_agree_regs_set_res", [undef, result]))
          let locs = apply("stacking_agree_locs_undef_regs", [fact("stacking_agree_locs"), destroyed])
          let updated = @bool.spec(vres, apply("stacking_agree_locs_set_res", [locs, written]))
          let frame = apply("stacking_frame_contents_incr", [stacking_swap(2, frames), incr])
          let killed = @bool.spec(kill, apply("stacking_frame_undef_regs", [frame]))
          let stored = @bool.specl(@list.List([res, vres]), apply("stacking_frame_set_res", [killed]))
          let extended = @simp.rewrite_rule(@list.List([thm("inject_incr")]))(incr)
          let related = stacking_related(0, [
            next, fact("stacking_transf_function"), lookup, regs, updated,
            @drule.match_mp(extended)(fact("inj_sp")), apply("is_tail_cons_left", [tail]), stored,
          ])
          stacking_single(related, 9, [values, invoked])
        } else {
          let translated = @simp.rewrite_rule(@list.List([
            thm("stacking_transf_fundef"), thm("transf_partial_fundef"), @ind_types.injectivity("res"),
          ]))(fact("stacking_transf_fundef"))
          let target = @simp.rewrite_rule(@list.List([@equal.sym(translated)]))(lookup)
          let undef = apply("stacking_agree_regs_undef_caller_save_regs", [current])
          let pair = tm("loc_result(ef_sig((ef : External_function)))")
          let regs = @bool.spec(pair, apply("stacking_agree_regs_set_pair", [undef, result]))
          stacking_single(stacking_related(2, [next, regs, frames]), 16, [target, eval, invoked])
        }
      })
    })(g)
  }
}
