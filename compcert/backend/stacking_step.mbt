// CompCert v3.18, backend/Stackingproof.v. See stacking_states.mbt.
// Shared proof steps for the 17 cases of Linear.step.

///|
/// Look up a premise by its predicate or by the function on the left
/// of an equation. Stack data and index lookups have variable heads,
/// so distinguish their results by constructor.
fn stacking_hyp(hs : Array[@kernel.Thm], name : String) -> @kernel.Thm raise {
  for h in hs {
    let t = @kernel.concl(h)
    if tailcall_head(name, t) { return h }
    if @basics.is_eq(t) {
      let lhs = @equal.lhand(t)
      if tailcall_head(name, lhs) { return h }
      if @kernel.is_var(@basics.strip_comb(lhs).0) {
        let rhs = @kernel.rand(t)
        if name == "inj_sp" && tailcall_head("SOME", rhs) { return h }
        if name == "index" && tailcall_head("Vint", rhs) { return h }
      }
    }
  }
  raise Failure("Stacking step missing " + name)
}

///|
/// The translated instruction is in the function because the current
/// continuation is a suffix. Specialize the bound to that instruction.
fn stacking_bound(tail : @kernel.Thm) -> @kernel.Thm raise {
  let in_code = cminorgen_apply("is_tail_in", [tail])
  let bound = @simp.rewrite_rule(@list.List([thm("bounds_function_within_bounds")]))(
    thm("bounds_function_is_within_bounds"))
  @simp.rewrite_rule(@list.List([thm("bounds_instr_within_bounds")]))(
    @drule.match_mp(bound)(in_code))
}

///|
/// Construct the successor using the running, call or return rule.
fn stacking_related(index : Int, facts : Array[@kernel.Thm]) -> @kernel.Thm raise {
  let rule = @bool.conjuncts_rule(thm("stacking_match_states_rules")).to_array()[index]
  @drule.match_mp(rule)(unusedglob_conjoin(facts))
}

///|
fn stacking_success(related : @kernel.Thm, run : @tactics.Tactic) -> @tactics.Tactic raise {
  seq([
    @tactics.exists_tac(@kernel.rand(@kernel.concl(related))),
    @tactics.thenl(@tactics.conj_tac, @list.List([run, @tactics.accept_tac(related)])),
  ])
}

///|
/// Apply the Mach rule to its nontrivial premises. Several rules finish
/// with an equation defining the new register set, now reflexive.
fn stacking_mach(index : Int, facts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  let rule = @bool.conjuncts_rule(thm("mach_step_rules")).to_array()[index]
  let curried = @simp.rewrite_rule(@list.List([@equal.gsym(@theorems.thm("IMP_IMP"))]))(rule)
  let step = rtlgen_apply(curried, facts)
  if @basics.is_imp(@kernel.concl(@bool.spec_all(step))) {
    let clobbers = match index {
      4 => [thm("stacking_transl_destroyed_by_op")]
      5 => [thm("stacking_transl_destroyed_by_load"), thm("stacking_simplify_load_destroyed")]
      6 => [thm("stacking_transl_destroyed_by_store"), thm("stacking_simplify_store_destroyed")]
      _ => []
    }
    seq([@tactics.match_mp_tac(step), rw(clobbers)])
  } else {
    @tactics.match_accept_tac(step)
  }
}

///|
fn stacking_single(related : @kernel.Thm, index : Int, facts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  stacking_success(related, seq([
    @tactics.match_mp_tac(thm("smallstep_plus_one")), stacking_mach(index, facts),
  ]))
}
