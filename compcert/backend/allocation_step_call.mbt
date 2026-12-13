// CompCert v3.18, backend/Allocproof.v, step_simulation for Icall
// and Itailcall. See allocation.mbt for the license.

///|
// The continuation is valid for every returned value, location map and
// memory. Reestablish the equations for the result, then run the suffix
// of the caller's block and branch to its analyzed successor.
fn allocation_call_resume(
  g : @tactics.Goal, saved : @kernel.Thm, subset : @kernel.Thm,
) -> @tactics.Tactic raise {
  let fact = (s : String) => cminorgen_fact(g, s)
  let remove = fact("allocation_remove_equations_res")
  let result = allocation_args(@equal.lhs(@kernel.concl(remove)))[1]
  let track = cminorgen_fact(g, "allocation_track_moves", index=1)
  let wf = allocation_wf_fact(g, allocation_args(@equal.lhs(@kernel.concl(track)))[1])
  seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.disch_then(less => @tactics.disch_then(typed => @tactics.disch_then(agree => {
      let restored = cminorgen_apply("allocation_function_return_satisf", [
        @kernel.refl(result), remove, saved, fact("ALL"), fact("allocation_no_caller_saves"), less, agree,
      ])
      let wt = cminorgen_apply("rtltyping_wt_regset_assign", [fact("rtltyping_wt_regset"), typed])
      goal => {
        let star = allocation_args(@basics.dest_conj(@basics.dest_exists(goal.1).1).0)
        allocation_moves(star[1], star[2], track, wf, restored, wt, (run, sat) => {
          let after = cminorgen_apply("allocation_satisf_incr", [sat, subset])
          seq([
            @tactics.exists_tac(allocation_args(@kernel.concl(after))[1]),
            @tactics.thenl(@tactics.conj_tac, @list.List([
              @tactics.accept_tac(allocation_branch(run)), @tactics.accept_tac(after),
            ])),
          ])
        })(goal)
      }
    }))),
  ])
}

///|
// Build the two suspended frames from the same successor and save the
// location map after executing the moves that set up the arguments.
fn allocation_call_frame(
  g : @tactics.Goal, block : Array[@kernel.Term], ret : @kernel.Thm, saved : @kernel.Thm,
  finish : (@kernel.Thm) -> @tactics.Tactic raise,
) -> @tactics.Tactic raise {
  let fact = (s : String) => cminorgen_fact(g, s)
  let analyze = fact("allocation_analyze")
  let code = cminorgen_fact(g, "ptree_get", index=1)
  let pc = @kernel.rand(@kernel.rand(@equal.rhs(@kernel.concl(code))))
  let edge = @bool.spec(pc, cminorgen_apply("allocation_analyze_successors", [analyze, code]))
  let next = @drule.match_mp(@simp.rewrite_rule(@list.List([
    thm("allocation_successors_block_shape"), @lists.thm("MEM"),
  ]))(edge))(fact("pmap_get"))
  @tactics.choose_then(h => {
    let (transfer, subset) = @bool.conj_pair(h)
    let frame = @bool.specl(@list.List([block[2], @kernel.rand(block[3]), block[4]]),
      cminorgen_apply("allocation_match_stackframes_cons", [
        fact("allocation_match_stackframes"), fact("allocation_transf_function"), analyze, transfer,
        fact("rtltyping_wt_function"), fact("rtltyping_wt_regset"), ret,
      ]))
    let continuation = @basics.dest_imp(@kernel.concl(frame)).0
    seq([@tactics.subgoal_then(continuation, cont => finish(@bool.mp(frame, cont))),
      allocation_call_resume(g, saved, subset)])
  })(next)
}

///|
// The tail call drops the local frame. The argument registers and the
// function operand are caller-save, so restoring the parent preserves
// their values. The return types must agree with the old continuation.
fn allocation_tail_enter(
  g : @tactics.Goal, prefix : @kernel.Thm, operands : Array[@kernel.Term],
  found : @kernel.Thm, sig : @kernel.Thm, less : @kernel.Thm,
  finish : (@kernel.Thm, @kernel.Thm, @kernel.Thm, @kernel.Thm, @kernel.Thm) -> @tactics.Tactic raise,
) -> @tactics.Tactic raise {
  let fact = (s : String) => cminorgen_fact(g, s)
  let fun = fact("allocation_transf_function")
  let stack_size = cminorgen_apply("allocation_stacksize_transf_function", [fun])
  let fn_sig = cminorgen_apply("allocation_sig_transf_function", [fun])
  let result = @equal.subs(@list.List([@equal.sym(sig), @equal.sym(fn_sig)]), fact("sig_res"))
  let stack = cminorgen_apply("allocation_match_stackframes_change_sig", [
    fact("allocation_match_stackframes"), result,
  ])
  let parent = @kernel.mk_comb(@common.tm("ltl_parent_locset"), operands[1])
  let saved = @bool.specl(@list.List([parent, operands[7]]), thm("allocation_return_regs_agree_callee_save"))
  let ls = @kernel.rand(@kernel.concl(saved))
  let lookup = @bool.mp(@bool.specl(@list.List([
    operands[0], operands[5], parent, operands[7],
  ]), thm("allocation_find_function_tailcall")), fact("allocation_ros_compatible_tailcall"))
  let vals = @bool.mp(@bool.specl(@list.List([
    operands[4], parent, operands[7],
  ]), thm("allocation_return_regs_arg_values")), fact("tailcall_is_possible"))
  let args = @equal.subs(@list.List([@equal.sym(vals)]), less)
  let release = cminorgen_apply("mem_free_parallel_extends", [fact("mem_extends"), fact("mem_free")])
  @tactics.choose_then(h => {
    let (free, ext) = @bool.conj_pair(h)
    let freed = @equal.subs(@list.List([@equal.sym(stack_size)]), free)
    let m = @kernel.rand(@equal.rhs(@kernel.concl(freed)))
    let step = @bool.mp(allocation_ltl_rule(7, operands + [ls, m]), cminorgen_join([
      @kernel.refl(ls), @kernel.trans(lookup, found), sig, freed,
    ]))
    finish(allocation_advance(prefix, step), stack, args, saved, ext)
  })(release)
}

///|
fn allocation_step_call(i : Int) -> @tactics.Tactic raise {
  guard i == 7 || i == 8 else { raise Failure("unexpected allocation call step") }
  g => allocation_begin_block(g, (prefix, sat) => {
    let fact = (s : String) => cminorgen_fact(g, s)
    let b = allocation_args(@kernel.rand(@kernel.concl(prefix)))
    let code = allocation_args(b[3])
    let call = allocation_args(code[0])
    let ge = allocation_args(@kernel.concl(prefix))[1]
    let typing = @simp.rewrite_rule(@list.List([thm("rtltyping_wt_instr")]))(fact("rtltyping_wt_instr"))
    let types = @bool.conjuncts_rule(typing).to_array()
    let args = @kernel.rand(@equal.lhs(@kernel.concl(types[1])))
    let wt = @bool.spec(args, cminorgen_apply("rtltyping_wt_regset_list", [fact("rtltyping_wt_regset")]))
    let typed = @equal.subs(@list.List([types[1]]), wt)
    let add = fact("allocation_add_equations_args")
    let less = cminorgen_apply("allocation_add_equations_args_lessdef", [add, sat, typed])
    let before = cminorgen_apply("allocation_add_equations_args_satisf", [add, sat])
    let ros = fact("allocation_add_equation_ros")
    let lookup = cminorgen_apply("allocation_find_function_translated", [
      fact("allocation_match_prog"), fact("rtl_find_function"), ros, before,
    ])
    @tactics.choose_then(h => {
      let (found, translated) = @bool.conj_pair(h)
      let sig = @bool.conjunct2(cminorgen_apply("allocation_transf_fundef_wt", [translated]))
      let tfd = @kernel.rand(@equal.rhs(@kernel.concl(found)))
      let sp = if i == 7 { b[2] } else { allocation_args(b[2])[0] }
      let operands = [ge, b[0], b[1], sp, call[0], call[1], code[1], b[4], b[5], tfd]
      let finish = (run : @kernel.Thm, stack : @kernel.Thm, values : @kernel.Thm, agree : @kernel.Thm, ext : @kernel.Thm) => {
        let lift = (v : @kernel.Thm) => @equal.subs(@list.List([@equal.sym(sig)]), v)
        let matched = cminorgen_apply("allocation_match_states_call", [
          lift(stack), translated, lift(values), agree, ext, lift(typed),
        ])
        rtlgen_step_result(@tactics.accept_tac(run), matched)
      }
      if i == 8 {
        allocation_tail_enter(g, prefix, operands, found, sig, less, finish)
      } else {
        let step = @bool.mp(allocation_ltl_rule(6, operands), @bool.conj(found, sig))
        let run = allocation_advance(prefix, step)
        let saved = cminorgen_apply("allocation_add_equation_ros_satisf", [ros, before])
        allocation_call_frame(g, b, types[2], saved, stack => {
          let frames = allocation_args(@kernel.concl(stack))
          let parent = @kernel.mk_comb(@common.tm("ltl_parent_locset"), frames[3])
          let agree = @tactics.prove(@basics.list_mk_comb(@common.tm("agree_callee_save"),
            @list.List([parent, b[4]])), rw([thm("ltl_parent_locset"), thm("agree_callee_save")]))
          finish(run, stack, less, agree, fact("mem_extends"))
        })
      }
    })(lookup)
  })(g)
}
