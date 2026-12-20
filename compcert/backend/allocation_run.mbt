// CompCert v3.18, backend/Allocproof.v. See allocation.mbt for the license.
// Compose the nonempty LTL execution that starts a matched block with
// silent move sequences and the actual instruction. A suspended caller
// instead needs a possibly empty sequence from its saved continuation.

///|
fn allocation_args(t : @kernel.Term) -> Array[@kernel.Term] {
  @basics.strip_comb(t).1.to_array()
}

///|
fn allocation_append(run : @kernel.Thm, more : @kernel.Thm) -> @kernel.Thm raise {
  let name = if tailcall_head("smallstep_plus", @kernel.concl(run)) {
    "smallstep_plus_append"
  } else {
    "smallstep_star_append"
  }
  let nil = @simp.rewrite_rule(@list.List([thm("e0")]))
  @simp.rewrite_rule(@list.List([nil(thm("E0_left")), nil(thm("E0_right"))]))(
    cminorgen_apply(name, [run, more]))
}

///|
fn allocation_plus(step : @kernel.Thm, run : @kernel.Thm) -> @kernel.Thm raise {
  allocation_append(cminorgen_apply("smallstep_plus_one", [step]), run)
}

///|
fn allocation_advance(run : @kernel.Thm, step : @kernel.Thm) -> @kernel.Thm raise {
  allocation_append(run, cminorgen_apply("smallstep_star_one", [step]))
}

///|
fn allocation_ltl_rule(index : Int, args : Array[@kernel.Term]) -> @kernel.Thm raise {
  let rule = @bool.conjuncts_rule(thm("ltl_step_rules")).unsafe_nth(index)
  @bool.specl(@list.List(args), rule)
}

///|
fn allocation_branch(run : @kernel.Thm) -> @kernel.Thm raise {
  let ge = allocation_args(@kernel.concl(run))[1]
  let fields = allocation_args(@kernel.rand(@kernel.concl(run)))
  let code = allocation_args(fields[3])
  let step = allocation_ltl_rule(9, [
    ge, fields[0], fields[1], fields[2], @kernel.rand(code[0]), code[1], fields[4], fields[5],
  ])
  allocation_advance(run, step)
}

///|
fn allocation_moves(
  ge : @kernel.Term, block : @kernel.Term, track : @kernel.Thm, wf : @kernel.Thm,
  sat : @kernel.Thm, wt : @kernel.Thm,
  finish : (@kernel.Thm, @kernel.Thm) -> @tactics.Tactic raise,
) -> @tactics.Tactic raise {
  let b = allocation_args(block)
  let moves = allocation_args(b[3])
  let ctx = allocation_args(@kernel.concl(sat))
  let env = allocation_args(@kernel.concl(wt))[0]
  let e = @kernel.rand(@equal.lhs(@kernel.concl(track)))
  let exec = @bool.specl(@list.List([
    ge, moves[0], env, ctx[0], b[0], b[1], b[2], moves[1], b[5], e, ctx[2], b[4],
  ]), thm("allocation_exec_moves"))
  let result = @bool.mp(@bool.mp(@bool.mp(@bool.mp(exec, track), wf), sat), wt)
  @tactics.choose_then(pair => finish(@bool.conjunct1(pair), @bool.conjunct2(pair)))(result)
}

///|
fn allocation_wf_fact(g : @tactics.Goal, mv : @kernel.Term) -> @kernel.Thm raise {
  for (_, h) in g.0 {
    let t = @kernel.concl(h)
    if tailcall_head("allocation_wf_moves", t) && @kernel.rand(t) == mv {
      return h
    }
  }
  raise Failure("no well-formedness proof for " + @common.show(mv))
}

///|
fn allocation_begin_block(
  g : @tactics.Goal,
  finish : (@kernel.Thm, @kernel.Thm) -> @tactics.Tactic raise,
) -> @tactics.Tactic raise {
  let progress = @basics.dest_conj(@basics.dest_exists(g.1).1).0
  let args = allocation_args(progress)
  let ge = args[1]
  let state = allocation_args(args[2])
  let at = cminorgen_fact(g, "ptree_get")
  let bb = @kernel.rand(@equal.rhs(@kernel.concl(at)))
  let start = @bool.mp(allocation_ltl_rule(0, [
    ge, state[0], state[1], state[2], state[3], state[4], state[5], bb,
  ]), at)
  let mv = allocation_args(bb)[0]
  let wf = allocation_wf_fact(g, mv)
  allocation_moves(ge, @kernel.rand(@kernel.concl(start)),
    cminorgen_fact(g, "allocation_track_moves"), wf,
    cminorgen_fact(g, "allocation_satisf"), cminorgen_fact(g, "rtltyping_wt_regset"),
    (run, sat) => finish(allocation_plus(start, run), sat))
}
