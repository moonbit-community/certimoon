// Keep the arithmetic context local. In particular, don't split all
// the parser alternatives while establishing a single bound.

///|
fn sd_under(
  goal : @kernel.Term,
  facts : Array[@kernel.Thm],
  tac : @tactics.Tactic,
) -> @kernel.Thm raise {
  @tactics.tac_proof(
    (@list.List(facts.map(t => ("", t))), goal),
    seq([tac, @logic.show_goal("decoder transition")]),
  ) catch {
    Failure(s) => raise Failure(s + " while proving " + @logic.show(goal))
    e => raise e
  }
}

///|
fn sd_flat(u : @kernel.Thm) -> Array[@kernel.Thm] raise {
  if @basics.is_conj(@kernel.concl(u)) {
    let (a, b) = @bool.conj_pair(u)
    sd_flat(a) + sd_flat(b)
  } else {
    [u]
  }
}

///|
fn sd_unfold(name : String, t : @kernel.Thm) -> Array[@kernel.Thm] raise {
  sd_fields(@simp.pure_once_rewrite_rule(ths([thm(name)]))(t))
}

///|
fn sd_fill(
  goal : @kernel.Term,
  facts : Array[@kernel.Thm],
  solve : (@kernel.Term) -> @kernel.Thm raise,
) -> @kernel.Thm raise {
  for u in facts {
    if @basics.aconv(goal, @kernel.concl(u)) {
      return u
    }
  }
  if @basics.is_conj(goal) {
    let (a, b) = @basics.dest_conj(goal)
    return @bool.conj(sd_fill(a, facts, solve), sd_fill(b, facts, solve))
  }
  solve(goal)
}

///|
fn sd_apply(
  rule : @kernel.Thm,
  facts : Array[@kernel.Thm],
  solve~ : (@kernel.Term) -> @kernel.Thm raise = goal => {
    raise Failure("missing " + @logic.show(goal))
  },
) -> @kernel.Thm raise {
  @bool.mp(rule, sd_fill(@basics.dest_imp(@kernel.concl(rule)).0, facts, solve))
}

///|
#callsite(autofill(loc))
fn sd_closed(
  name : String,
  stmt : @kernel.Term,
  proof : @kernel.Thm,
  doc~ : String = "",
  loc~ : SourceLoc,
) -> Unit raise {
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  assert_true(@basics.aconv(stmt, @kernel.concl(proof)))
  @logic.record(name, proof, kind="theorem", doc~, loc~)
}

///|
fn sd_recover(
  ex : @kernel.Thm,
  f : (@kernel.Thm) -> @kernel.Thm raise,
) -> @kernel.Thm raise {
  let (vars, body) = @basics.strip_exists(@kernel.concl(ex))
  let mut result = f(@kernel.assume_rule(body))
  let mut tail = body
  for v in vars.to_array().rev() {
    tail = @bool.mk_exists(v, tail)
    result = @bool.choose_rule(v, @kernel.assume_rule(tail), result)
  }
  @bool.prove_hyp(ex, result)
}

///|
fn sd_instance(
  name : String,
  env : Array[(String, String)],
) -> @kernel.Thm raise {
  @kernel.inst_rule(
    @list.List(env.map(p => (tm(p.1), tm(p.0)))),
    @bool.spec_all(thm(name)),
  )
}

///|
fn sd_arithmetic(
  facts : Array[@kernel.Thm],
  goal : @kernel.Term,
) -> @kernel.Thm raise {
  sd_under(goal, facts, @int.asm_arith_tac)
}

///|
fn sd_decide(
  test_ : @kernel.Term,
  branch_ : (Bool, @kernel.Thm) -> @kernel.Thm raise,
) -> @kernel.Thm raise {
  let cases = @class.taut(@bool.mk_disj(test_, @bool.mk_neg(test_)))
  @bool.disj_cases(
    cases,
    branch_(true, @kernel.assume_rule(test_)),
    branch_(false, @kernel.assume_rule(@bool.mk_neg(test_))),
  )
}
