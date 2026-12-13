// CompCert v3.18, backend/Allocproof.v, step_simulation.
// See allocation.mbt for the license. The target's final program
// counter selects the dataflow edge used to rebuild match_states.

///|
fn allocation_next(
  g : @tactics.Goal, run : @kernel.Thm, sat : @kernel.Thm, ext : @kernel.Thm, wt : @kernel.Thm,
) -> @tactics.Tactic raise {
  let fact = (name : String) => cminorgen_fact(g, name)
  let pc = allocation_args(@kernel.rand(@kernel.concl(run)))[3]
  let pair = cminorgen_fact(g, "ptree_get", index=1)
  let follows = @bool.spec(pc, cminorgen_apply("allocation_satisf_successors", [
    fact("allocation_analyze"), pair,
  ]))
  let mem = @basics.dest_imp(@basics.strip_forall(@kernel.concl(follows)).1).0
  let edge = if tailcall_head("Alloc_BSjumptable", @kernel.rand(@equal.rhs(@kernel.concl(pair)))) {
    let nth = cminorgen_apply("list_nth_z_in", [fact("list_nth_z")])
    let unfold = @simp.rewrite_conv(@list.List([thm("allocation_successors_block_shape")]))(mem)
    @kernel.eq_mp(@equal.sym(unfold), nth)
  } else {
    @tactics.prove(mem, seq([
      rw([thm("allocation_successors_block_shape"), @lists.thm("MEM")]),
      @class.cond_cases_tac, rw([]),
    ]))
  }
  let next = rtlgen_apply(follows, [edge, fact("pmap_get"), sat])
  @tactics.choose_then(h => {
    let matched = cminorgen_apply("allocation_match_states_intro", [
      fact("allocation_match_stackframes"), fact("allocation_transf_function"),
      fact("allocation_analyze"), @bool.conjunct1(h), @bool.conjunct2(h),
      ext, fact("rtltyping_wt_function"), wt,
    ])
    rtlgen_step_result(@tactics.accept_tac(run), matched)
  })(next)
}

///|
fn allocation_wt_result(g : @tactics.Goal, kind : String, eval : @kernel.Thm) -> @kernel.Thm raise {
  cminorgen_apply("rtltyping_wt_exec_" + kind, [
    cminorgen_fact(g, "rtltyping_wt_instr"), eval, cminorgen_fact(g, "rtltyping_wt_regset"),
  ])
}

///|
// Nop, move, dead operation and dead load all lower to moves and a
// branch. The source may still write a register that is dead on exit.
fn allocation_step_skip(i : Int) -> @tactics.Tactic {
  g => allocation_begin_block(g, (run, sat) => {
    let fact = (name : String) => cminorgen_fact(g, name)
    let done = allocation_branch(run)
    let ext = fact("mem_extends")
    if i == 0 {
      return allocation_next(g, done, sat, ext, fact("rtltyping_wt_regset"))
    }
    let (kind, eval) = if i == 5 { ("iload", fact("mem_loadv")) } else { ("iop", fact("eval_operation")) }
    let typed = allocation_wt_result(g, kind, eval)
    let after = if i == 1 {
      let moved = @simp.rewrite_rule(@list.List([
        thm("eval_operation"), thm("eval_operation_with_symbols"), @lists.thm("MAP"),
        @ind_types.injectivity("option"),
      ]))(eval)
      @simp.rewrite_rule(@list.List([moved]))(cminorgen_apply("allocation_subst_reg_satisf", [sat]))
    } else {
      let v = @kernel.rand(@equal.rhs(@kernel.concl(eval)))
      @bool.spec(v, cminorgen_apply("allocation_reg_unconstrained_satisf", [
        fact("allocation_reg_unconstrained"), sat,
      ]))
    }
    allocation_next(g, done, after, ext, typed)
  })(g)
}

///|
// Branches do not have a second move sequence. Check that the operand
// determining the successor is preserved before clobbering registers.
fn allocation_step_branch(table : Bool) -> @tactics.Tactic {
  g => allocation_begin_block(g, (run, sat) => {
    let fact = (name : String) => cminorgen_fact(g, name)
    let (ge, b, op, tail) = allocation_current(run)
    let ext = fact("mem_extends")
    let wt = fact("rtltyping_wt_regset")
    if table {
      let (base, bound) = @bool.conj_pair(@simp.rewrite_rule(@list.List([
        thm("allocation_add_equation_spec"), thm("allocation_ekind"),
        thm("allocation_ereg"), thm("allocation_eloc"), thm("allocation_sel_val"),
      ]))(sat))
      let index = cminorgen_fact(g, "pmap_get", index=1)
      let equal = @simp.rewrite_rule(@list.List([
        index, thm("val_lessdef_cases"), @ind_types.distinctness("val"),
      ]))(bound)
      let nth = fact("list_nth_z")
      let post = allocation_clobber(g, base)
      let ls = allocation_args(@kernel.concl(post))[1]
      let n = @kernel.rand(@equal.rhs(@kernel.concl(index)))
      let pc = @kernel.rand(@equal.rhs(@kernel.concl(nth)))
      let step = @bool.mp(allocation_ltl_rule(11, [
        ge, b[0], b[1], b[2], op[0], op[1], tail, b[4], b[5], n, pc, ls,
      ]), cminorgen_join([equal, nth, @kernel.refl(ls)]))
      allocation_next(g, allocation_advance(run, step), post, ext, wt)
    } else {
      let operands = [fact("allocation_add_equations"), sat]
      let args = cminorgen_apply("allocation_add_equations_lessdef", operands)
      let cond = cminorgen_apply("eval_condition_lessdef", [args, ext, fact("eval_condition")])
      let taken = @kernel.rand(@equal.rhs(@kernel.concl(cond)))
      let post = allocation_clobber(g, cminorgen_apply("allocation_add_equations_satisf", operands))
      let ls = allocation_args(@kernel.concl(post))[1]
      let pc = @class.mk_cond(taken, op[2], op[3])
      let step = @bool.mp(allocation_ltl_rule(10, [
        ge, b[0], b[1], b[2], op[0], op[1], op[2], op[3], tail, b[4], taken, pc, ls, b[5],
      ]), cminorgen_join([cond, @kernel.refl(pc), @kernel.refl(ls)]))
      allocation_next(g, allocation_advance(run, step), post, ext, wt)
    }
  })(g)
}
