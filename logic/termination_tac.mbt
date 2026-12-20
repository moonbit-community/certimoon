// Proof-producing combinators. Only normalize the code and bound slots.
// Unfolding APPEND or doing arithmetic in the assertions here would change
// the cut points chosen by the client of sym_prove.

///|
fn term_cost(th : @kernel.Thm) -> @kernel.Thm raise {
  let cost = @equal.thenc(
    @simp.rewrite_conv(ths([@arith.thm("MAX")])),
    @equal.thenc(@calc_num.num_reduce_conv, @simp.rewrite_conv(ths([]))),
  )
  @equal.conv_rule(@equal.rand_conv(cost), th)
}

///|
fn term_join(th : @kernel.Thm) -> @kernel.Thm raise {
  let app = @simp.pure_rewrite_conv(ths([@lists.thm("APPEND")]))
  term_cost(@equal.conv_rule(@equal.rator_conv(@equal.rand_conv(app)), th))
}

///|
/// Prove step_bound(code,b) for a literal list or registered program.
/// Calls and loops require a separate proof at the corresponding cut.
pub fn step_bound(code : @kernel.Term) -> @kernel.Thm raise {
  if program_def(code) is Some(d) {
    let eq = @simp.pure_rewrite_conv(ths([d]))(code)
    let body = step_bound(@equal.rhs(@kernel.concl(eq)))
    return @equal.conv_rule(
      @equal.rator_conv(@equal.rand_conv(_ => @equal.sym(eq))),
      body,
    )
  }
  let ops = @basics.dest_list(code).to_array()
  let mut rest = thm("step_bound_nil")
  for i = ops.length() - 1; i >= 0; i = i - 1 {
    let op = ops[i]
    let args = @basics.strip_comb(op).1.to_array()
    let head = match head_name(op) {
      "If" =>
        @drule.match_mp(@bool.ispec(args[0], thm("step_bound_if")))(
          @bool.conj(step_bound(args[1]), step_bound(args[2])),
        )
      "Block" =>
        @drule.match_mp(@bool.ispec(args[0], thm("step_bound_block")))(
          step_bound(args[1]),
        )
      name => {
        let rule = "step_bound_" +
          (if name == "EConstNum" { "const" } else { name.to_lower() })
        guard thms.contains(rule) else {
          raise Failure("step_bound: need a bound for " + name)
        }
        let item = @lists.mk_list(@list.List([op]), @kernel.type_of(op))
        @drule.part_match(
          t => @kernel.rand(@kernel.rator(t)),
          @bool.gen_all(thm(rule)),
        )(item)
      }
    }
    rest = term_join(
      @drule.match_mp(thm("step_bound_seq"))(@bool.conj(head, rest)),
    )
  }
  rest
}

///|
/// Discharge termination for a specialized sl_triple_g over scalar code.
pub fn term_of_bound(
  specs : @kernel.Thm,
  safe : @kernel.Thm,
) -> @kernel.Thm raise {
  let code = triple_l_terms(@kernel.concl(safe)).1
  @drule.match_mp(thm("sl_term_of_bound"))(
    @bool.conj(specs, @bool.conj(safe, step_bound(code))),
  )
}

///|
/// Use a safety postcondition as the next fragment's precondition.
pub fn term_seq(
  specs : @kernel.Thm,
  safe : @kernel.Thm,
  first : @kernel.Thm,
  rest : @kernel.Thm,
) -> @kernel.Thm raise {
  term_join(
    @drule.match_mp(thm("sl_term_seq"))(
      @bool.conj(specs, @bool.conj(safe, @bool.conj(first, rest))),
    ),
  )
}

///|
/// Pair a specialized safety proof with the matching sl_term proof.
pub fn total_g(safe : @kernel.Thm, term : @kernel.Thm) -> @kernel.Thm raise {
  let args = @basics.strip_comb(@kernel.concl(safe)).1.to_array()
  let goal = @basics.list_mk_icomb(
    "sl_total_g",
    @list.List(args + [@kernel.rand(@kernel.concl(term))]),
  )
  let eq = @simp.pure_once_rewrite_conv(ths([thm("sl_total_g")]))(goal)
  @kernel.eq_mp(@equal.sym(eq), @bool.conj(safe, term))
}

///|
/// Freeze a free natural variable in a body total triple and its head
/// label. The two VCs are the decrease on re-entry and the initial rank.
/// The body proof may use the hypothesis rank <= limit.
pub fn loop_term(
  specs : @kernel.Thm,
  body : @kernel.Thm,
  rank : @kernel.Term,
  limit : @kernel.Term,
  pre : @kernel.Term,
  decrease : @tactics.Tactic,
  entry : @tactics.Tactic,
) -> @kernel.Thm raise {
  guard args_of(@kernel.concl(body), "sl_total_g", 10) is Some(a) else {
    raise Failure("loop_term: expected a total body triple")
  }
  guard args_of(a[8], "CONS", 2) is Some([first, rest]) else {
    raise Failure("loop_term: expected a loop label")
  }
  let args = a[:5].to_owned() +
    [
      @kernel.mk_abs(rank, a[5]),
      @kernel.mk_abs(rank, first),
      a[6],
      a[7],
      rest,
      limit,
      a[9],
      pre,
    ]
  let rule = @bool.ispecl(@list.List(args), thm("sl_loop_term"))
  let (prem, init) = @basics.dest_conj(@basics.dest_imp(@kernel.concl(rule)).0)
  let (all, dec) = @basics.dest_conj(@basics.dest_conj(prem).1)
  let (r, obligation) = @basics.dest_forall(all)
  let le = @kernel.vsubst(
    @list.List([(rank, r)]),
    @basics.dest_imp(obligation).0,
  )
  let beta = @equal.try_conv(@equal.redepth_conv(@equal.beta_conv))
  let frozen = @bool.gen(rank, @bool.disch(le, body))
  let body_proof = @kernel.eq_mp(
    @equal.sym(beta(all)),
    @equal.conv_rule(beta, frozen),
  )
  let dec_th = @tactics.prove(dec, seq([beta_goal(), decrease]))
  let init_th = @tactics.prove(init, seq([beta_goal(), entry]))
  term_cost(
    @bool.mp(
      rule,
      @bool.conj(@bool.conj(specs, @bool.conj(body_proof, dec_th)), init_th),
    ),
  )
}

///|
/// Apply the native call rule to a total callee theorem quantified over
/// its argument list. The function table equation fixes the actual code.
pub fn call_term(
  specs : @kernel.Thm,
  spec : @kernel.Thm,
  native : @kernel.Thm,
  body : @kernel.Thm,
  stack : @kernel.Term,
  locals : @kernel.Term,
  zeros : @kernel.Term,
  init : @tactics.Tactic,
  arity : @tactics.Tactic,
) -> @kernel.Thm raise {
  let (_, triple) = @basics.dest_forall(@kernel.concl(body))
  guard args_of(triple, "sl_total_g", 10) is Some(b) else {
    raise Failure("call_term: expected a total callee triple")
  }
  let s = @basics.strip_comb(@kernel.concl(spec)).1.to_array()
  let n = s.length()
  guard n >= 3 && args_of(s[n - 3], "sfunc_ind", 2) is Some([_, j]) else {
    raise Failure("call_term: expected a direct call spec")
  }
  guard args_of(@equal.rhs(@kernel.concl(native)), "Func_native", 4)
    is Some([_, tf, ts, bs]) else {
    raise Failure("call_term: expected a native function")
  }
  guard args_of(tf, "Tf", 2) is Some(types) else {
    raise Failure("call_term: expected a function type")
  }
  let args = b[:4].to_owned() +
    [j, s[n - 2], s[n - 1], stack, locals] +
    types +
    [ts, bs, zeros, b[9]]
  let rule = @bool.ispecl(@list.List(args), thm("sl_call_term"))
  let need = @basics.conjuncts(@basics.dest_imp(@kernel.concl(rule)).0).to_array()
  let ar = @tactics.prove(need[4], arity)
  let zs = @tactics.prove(need[3], init)
  term_cost(
    @bool.mp(
      rule,
      @bool.conj(
        specs,
        @bool.conj(
          spec,
          @bool.conj(native, @bool.conj(zs, @bool.conj(ar, body))),
        ),
      ),
    ),
  )
}

///|
/// Compose total triples, reducing just the appended instruction lists
/// and the sum of the two bounds.
pub fn total_seq(
  specs : @kernel.Thm,
  left : @kernel.Thm,
  right : @kernel.Thm,
) -> @kernel.Thm raise {
  let th = @drule.match_mp(thm("sl_total_seq"))(
    @bool.conj(specs, @bool.conj(left, right)),
  )
  let app = @equal.rand_conv(
    @simp.pure_rewrite_conv(ths([@lists.thm("APPEND")])),
  )
  term_cost(
    @equal.conv_rule(
      @equal.rator_conv(@equal.rator_conv(@equal.rator_conv(app))),
      th,
    ),
  )
}

///|
/// Wrap a total arm with its block. Keep 2+b visible for if_term.
pub fn block_term(
  specs : @kernel.Thm,
  body : @kernel.Thm,
  stack : @kernel.Term,
  result : @kernel.Term,
) -> @kernel.Thm raise {
  guard args_of(@kernel.concl(body), "sl_total_g", 10) is Some(a) else {
    raise Failure("block_term: expected a total body triple")
  }
  guard args_of(a[5], "st", 3) is Some([_, lc, r]) else {
    raise Failure("block_term: expected st(NIL,lc,R)")
  }
  let args = a[:5].to_owned() + [stack, lc, r, a[6], result, a[7], a[8], a[9]]
  @bool.mp(
    @bool.ispecl(@list.List(args), thm("sl_term_block")),
    @bool.conj(specs, body),
  )
}

///|
/// Combine conditional block bounds under c ≠ 0 and c = 0 respectively.
pub fn if_term(yes : @kernel.Thm, no : @kernel.Thm) -> @kernel.Thm raise {
  term_cost(@drule.match_mp(thm("sl_term_if"))(@bool.conj(yes, no)))
}
