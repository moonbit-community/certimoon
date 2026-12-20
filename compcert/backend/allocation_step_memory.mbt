// CompCert v3.18, backend/Allocproof.v. See allocation.mbt for the license.
// Live operations and loads first consume the equations on operands.
// Their results satisfy the equations for the second move sequence.
// A store has no result, but changes both memories.

///|
fn allocation_preserved(g : @tactics.Goal, name : String, eval : @kernel.Thm) -> @kernel.Thm raise {
  let symbols = cminorgen_apply("allocation_symbols_preserved", [cminorgen_fact(g, "allocation_match_prog")])
  let preserved = cminorgen_apply(name + "_preserved", [symbols])
  @simp.rewrite_rule(@list.List([@equal.gsym(preserved)]))(eval)
}

///|
// Read the state reached by a plus or star, together with the operands
// of the instruction now at the head of the block.
fn allocation_current(
  run : @kernel.Thm,
) -> (@kernel.Term, Array[@kernel.Term], Array[@kernel.Term], @kernel.Term) raise {
  let ge = allocation_args(@kernel.concl(run))[1]
  let state = allocation_args(@kernel.rand(@kernel.concl(run)))
  let code = allocation_args(state[3])
  (ge, state, allocation_args(code[0]), code[1])
}

///|
fn allocation_after_def(
  g : @tactics.Goal, run : @kernel.Thm, step : @kernel.Thm, sat : @kernel.Thm,
  ext : @kernel.Thm, wt : @kernel.Thm,
) -> @tactics.Tactic raise {
  let ge = allocation_args(@kernel.concl(run))[1]
  let block = @kernel.rand(@kernel.concl(step))
  let mv2 = allocation_args(allocation_args(block)[3])[0]
  allocation_moves(ge, block, cminorgen_fact(g, "allocation_track_moves", index=1),
    allocation_wf_fact(g, mv2), sat, wt, (suffix, after) => {
      let all = allocation_append(allocation_advance(run, step), suffix)
      allocation_next(g, allocation_branch(all), after, ext, wt)
    })
}

///|
fn allocation_step_live(load : Bool) -> @tactics.Tactic {
  g => allocation_begin_block(g, (run, sat) => {
    let fact = (name : String) => cminorgen_fact(g, name)
    let (ge, b, op, tail) = allocation_current(run)
    let ext = fact("mem_extends")
    let (args, assign) = @bool.conj_pair(cminorgen_apply("allocation_transfer_use_def_satisf", [
      fact("allocation_transfer_use_def"), sat,
    ]))
    if load {
      let address = cminorgen_apply("eval_addressing_lessdef", [args, fact("eval_addressing")])
      let read = fact("mem_loadv")
      let wt = allocation_wt_result(g, "iload", read)
      @tactics.choose_then(addr => {
        let eval = allocation_preserved(g, "eval_addressing", @bool.conjunct1(addr))
        let loaded = cminorgen_apply("mem_loadv_extends", [ext, read, @bool.conjunct2(addr)])
        @tactics.choose_then(value => {
          let (access, less) = @bool.conj_pair(value)
          let post = @drule.match_mp(assign)(less)
          let ls = allocation_args(@kernel.concl(post))[1]
          let a = @kernel.rand(@equal.rhs(@kernel.concl(eval)))
          let v = @kernel.rand(@equal.rhs(@kernel.concl(access)))
          let rule = allocation_ltl_rule(2, [
            ge, b[0], b[1], b[2], op[0], op[1], op[2], op[3], tail, b[4], b[5], a, v, ls,
          ])
          let step = @bool.mp(rule, cminorgen_join([eval, access, @kernel.refl(ls)]))
          allocation_after_def(g, run, step, post, ext, wt)
        })(loaded)
      })(address)
    } else {
      let src = fact("eval_operation")
      let wt = allocation_wt_result(g, "iop", src)
      let result = cminorgen_apply("eval_operation_lessdef", [args, ext, src])
      @tactics.choose_then(value => {
        let eval = allocation_preserved(g, "eval_operation", @bool.conjunct1(value))
        let post = @drule.match_mp(assign)(@bool.conjunct2(value))
        let ls = allocation_args(@kernel.concl(post))[1]
        let v = @kernel.rand(@equal.rhs(@kernel.concl(eval)))
        let rule = allocation_ltl_rule(1, [
          ge, b[0], b[1], b[2], op[0], op[1], op[2], tail, b[4], b[5], v, ls,
        ])
        let step = @bool.mp(rule, @bool.conj(eval, @kernel.refl(ls)))
        allocation_after_def(g, run, step, post, ext, wt)
      })(result)
    }
  })(g)
}

///|
fn allocation_clobber(g : @tactics.Goal, sat : @kernel.Thm) -> @kernel.Thm raise {
  cminorgen_apply("allocation_can_undef_satisf", [cminorgen_fact(g, "allocation_can_undef"), sat])
}

///|
fn allocation_step_store(g : @tactics.Goal) -> @tactics.Goalstate raise {
  allocation_begin_block(g, (run, sat) => {
    let fact = (name : String) => cminorgen_fact(g, name)
    let (ge, b, op, tail) = allocation_current(run)
    let operands = [fact("allocation_add_equations"), sat]
    let args = cminorgen_apply("allocation_add_equations_lessdef", operands)
    let cons = @tactics.prove(@common.tm((
      #|∀ ls : Ltl_locset, ∀ r : Mreg, ∀ rl : List[Mreg],
      #|ltl_reglist(ls, CONS(r, rl)) == CONS(ls(R(r)), ltl_reglist(ls, rl))
    )), rw([thm("ltl_reglist"), @lists.thm("MAP")]))
    let (src, regs) = @bool.conj_pair(@simp.rewrite_rule(@list.List([
      cons, @lists.thm("MAP"), thm("val_lessdef_list_cons"),
    ]))(args))
    let address = cminorgen_apply("eval_addressing_lessdef", [regs, fact("eval_addressing")])
    let post = allocation_clobber(g, cminorgen_apply("allocation_add_equations_satisf", operands))
    let ls = allocation_args(@kernel.concl(post))[1]
    @tactics.choose_then(addr => {
      let eval = allocation_preserved(g, "eval_addressing", @bool.conjunct1(addr))
      let store = cminorgen_apply("mem_storev_extends", [
        fact("mem_extends"), fact("mem_storev"), @bool.conjunct2(addr), src,
      ])
      @tactics.choose_then(h => {
        let (access, ext) = @bool.conj_pair(h)
        let m = @kernel.rand(@equal.rhs(@kernel.concl(access)))
        let a = @kernel.rand(@equal.rhs(@kernel.concl(eval)))
        let rule = allocation_ltl_rule(5, [
          ge, b[0], b[1], b[2], op[0], op[1], op[2], op[3], tail, b[4], b[5], a, ls, m,
        ])
        let step = @bool.mp(rule, cminorgen_join([eval, access, @kernel.refl(ls)]))
        let done = allocation_branch(allocation_advance(run, step))
        allocation_next(g, done, post, ext, fact("rtltyping_wt_regset"))
      })(store)
    })(address)
  })(g)
}

///|
// Builtins can produce a trace and change memory. Preserve both
// evaluations across global environments before writing the result.
fn allocation_step_builtin(g : @tactics.Goal) -> @tactics.Goalstate raise {
  allocation_begin_block(g, (run, sat) => {
    let fact = (name : String) => cminorgen_fact(g, name)
    let (ge, b, op, tail) = allocation_current(run)
    let src = fact("external_call")
    let wt = allocation_wt_result(g, "ibuiltin", src)
    let (base, result) = @bool.conj_pair(cminorgen_apply("allocation_add_equations_builtin_eval", [
      fact("rtltyping_wt_regset"), fact("allocation_add_equations_builtin"),
      fact("mem_extends"), sat, fact("eval_builtin_args"), src,
    ]))
    let prog = fact("allocation_match_prog")
    let symbols = cminorgen_apply("allocation_symbols_preserved", [prog])
    let envs = cminorgen_apply("allocation_senv_preserved", [prog])
    @tactics.choose_then(@tactics.choose_then(@tactics.choose_then(h => {
      let fields = @bool.conjuncts_rule(h).to_array()
      let eval = cminorgen_apply("eval_builtin_args_preserved", [symbols, fields[0]])
      let call = cminorgen_apply("external_call_symbols_preserved", [envs, fields[1]])
      let post = cminorgen_apply("allocation_parallel_set_builtin_res_satisf", [
        fact("allocation_remove_equations_builtin_res"), cminorgen_fact(g, "ALL", index=1),
        fact("ALL"), allocation_clobber(g, base), fields[2],
      ])
      let ls = allocation_args(@kernel.concl(post))[1]
      let args = allocation_args(@kernel.concl(call))
      let step = @bool.mp(allocation_ltl_rule(8, [
        ge, b[0], b[1], b[2], op[0], op[1], op[2], tail, b[4], b[5],
        args[2], args[4], args[5], ls, args[6],
      ]), cminorgen_join([eval, call, @kernel.refl(ls)]))
      allocation_after_def(g, run, step, post, fields[3], wt)
    })))(result)
  })(g)
}
