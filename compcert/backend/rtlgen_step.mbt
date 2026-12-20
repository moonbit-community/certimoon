// CompCert v3.18, backend/RTLgenproof.v. See rtlgen.mbt for the license.
// The two call and two tail-call forms give 25 subgoals for 23 source
// transitions. Invert the source transition and the graph fragment once.

///|
let rtlgen_diagram : String = rtlgen_prog_params + rtlgen_prog + (
  #| → (∀ s1 : Cminorsel_state, ∀ t : List[Event], ∀ s2 : Cminorsel_state,
  #|     cminorsel_step(genv_globalenv(p), s1, t, s2) →
  #|     (∀ r1 : Rtl_state, rtlgen_match_states(likely, s1, r1) →
  #|       (∃ r2 : Rtl_state,
  #|         (smallstep_plus(rtl_step, genv_globalenv(tp), r1, t, r2) ||
  #|           (smallstep_star(rtl_step, genv_globalenv(tp), r1, t, r2) && rtlgen_lt_state(s2, s1))) &&
  #|         rtlgen_match_states(likely, s2, r2))))
)

///|
fn rtlgen_step_cases() -> @tactics.Tactic raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let inv = cminorgen_invert("rtlgen_tr_stmt", [
    @ind_types.distinctness("cminorsel_stmt"), @ind_types.injectivity("cminorsel_stmt"),
    @ind_types.distinctness("option"), @ind_types.injectivity("option"),
  ])
  seq([
    gens, @tactics.disch_then(prog => seq([
      @tactics.assume_tac(prog),
      @tactics.assume_tac(cminorgen_apply("rtlgen_expr_genvs_preserved", [prog])),
    ])),
    @tactics.repeat_tac(@tactics.strip_tac),
    cminorgen_invert("cminorsel_step", []),
    cminorgen_invert("rtlgen_match_states", [
      @ind_types.distinctness("cminorsel_state"), @ind_types.injectivity("cminorsel_state"),
    ]),
    @tactics.try_tac(inv),
  ])
}

///|
fn rtlgen_step_start(g : @tactics.Goal) -> Array[@kernel.Term] raise {
  let body = @basics.dest_exists(g.1).1
  let run = @basics.dest_disj(@basics.dest_conj(body).0).0
  @basics.strip_comb(@basics.strip_comb(run).1.unsafe_nth(2)).1.to_array()
}

///|
fn rtlgen_step_eval(
  g : @tactics.Goal, kind : String, env : @kernel.Thm, ext : @kernel.Thm,
  finish : (Array[@kernel.Thm]) -> @tactics.Tactic raise,
) -> @tactics.Tactic raise {
  let src = cminorgen_fact(g, "cminorsel_eval_" + kind)
  let ge = cminorgen_fact(g, "rtlgen_expr_genvs")
  let correct = cminorgen_apply("rtlgen_transl_" + kind + "_correct", [src, ge])
  let rel = if kind == "condexpr" { "condition" } else { kind }
  let tr = cminorgen_fact(g, "rtlgen_tr_" + rel)
  let args = @basics.strip_comb(@kernel.concl(tr)).1.to_array()
  let cs = rtlgen_step_start(g)[0]
  let params = [@kernel.rand(@kernel.concl(ext)), cs, @kernel.rand(args[0]), args[1]]
  if kind == "exitexpr" {
    params.append([args[3], args[4]])
  } else {
    params.append([args[2], args[4], args[5], args[6]])
  }
  params.push(@kernel.rand(@kernel.concl(env)))
  if kind == "expr" { params.push(args[7]) }
  let prop = thm("rtlgen_transl_" + kind + "_prop")
  let run = @bool.specl(@list.List(params), @simp.rewrite_rule(@list.List([prop]))(correct))
  let wf = cminorgen_fact(g, "rtlgen_map_wf")
  let result = @bool.mp(@bool.mp(@bool.mp(@bool.mp(run, wf), tr), env), ext)
  let unpack = @tactics.choose_then(h => @tactics.choose_then(facts => {
    let fields = @bool.conjuncts_rule(facts).to_array()
    if kind == "expr" {
      fields[1] = @simp.rewrite_rule(@list.List([thm("cminor_set_optvar")]))(fields[1])
    }
    seq([@tactics.assume_tac(fields[0]), finish(fields)])
  })(h))
  if kind == "exitexpr" { @tactics.choose_then(unpack)(result) } else { unpack(result) }
}

///|
fn rtlgen_step_result(transition : @tactics.Tactic, next : @kernel.Thm) -> @tactics.Tactic {
  g => {
    let expected = @basics.dest_conj(@basics.dest_exists(g.1).1).1
    let matched = @drule.part_match(t => @kernel.rator(t), next)(@kernel.rator(expected))
    seq([
      @tactics.exists_tac(@kernel.rand(@kernel.concl(matched))),
      @tactics.thenl(@tactics.conj_tac, @list.List([transition, @tactics.accept_tac(matched)])),
    ])(g)
  }
}

///|
fn rtlgen_plus(steps : @kernel.Thm, next : @kernel.Thm) -> @tactics.Tactic raise {
  rtlgen_step_result(seq([
    @tactics.disj1_tac, rw([thm("e0")]),
    @tactics.match_accept_tac(@simp.rewrite_rule(@list.List([thm("e0")]))(steps)),
  ]), next)
}

///|
fn rtlgen_silent(run : @tactics.Tactic, next : @kernel.Thm) -> @tactics.Tactic raise {
  let less = seq([
    rw([thm("rtlgen_lt_state"), thm("rtlgen_measure_state"), thm("rtlgen_size_stmt"), thm("rtlgen_size_cont")]),
    @int.arith_tac,
  ])
  rtlgen_step_result(seq([
    @tactics.disj2_tac, @tactics.thenl(@tactics.conj_tac, @list.List([run, less])),
  ]), next)
}

///|
fn rtlgen_star(steps : @kernel.Thm, next : @kernel.Thm) -> @tactics.Tactic raise {
  let rewrite = @simp.rewrite_rule(@list.List([thm("e0")]))
  rtlgen_silent(seq([rw([thm("e0")]), @tactics.match_accept_tac(rewrite(steps))]), next)
}

///|
fn rtlgen_stutter(next : @kernel.Thm) -> @tactics.Tactic raise {
  rtlgen_star(thm("smallstep_star_refl"), next)
}

///|
// Assignments, stores and builtins all resume the same continuation.
fn rtlgen_match_skip(g : @tactics.Goal, env : @kernel.Thm, ext : @kernel.Thm) -> @kernel.Thm raise {
  let cont = cminorgen_fact(g, "rtlgen_tr_cont")
  rtlgen_flow_state(g, rtlgen_flow_leaf(cont, None), cont, env, ext)
}

///|
fn prove_rtlgen_step() -> Unit raise {
  let flow = rtlgen_step_flow
  let call = rtlgen_step_call
  let leave = rtlgen_step_return
  lemma("rtlgen_transl_step_correct", rtlgen_diagram, @tactics.thenl(
    rtlgen_step_cases(), @list.List([
      stage("skip sequence", flow(0)), stage("skip block", flow(1)),
      stage("implicit return", leave(2)), stage("assignment", rtlgen_step_assign),
      stage("store", rtlgen_step_store()),
      stage("indirect call", call(5, false)), stage("direct call", call(5, true)),
      stage("indirect tail call", call(6, false)), stage("direct tail call", call(6, true)),
      stage("builtin", rtlgen_step_builtin()), stage("sequence", flow(8)),
      stage("conditional", flow(9)), stage("loop", flow(10)), stage("block", flow(11)),
      stage("exit sequence", flow(12)), stage("exit block zero", flow(13)),
      stage("exit block successor", flow(14)), stage("switch", flow(15)),
      stage("empty return", leave(16)), stage("return value", leave(17)),
      stage("label", flow(18)), stage("goto", flow(19)),
      stage("internal function", call(20, false)), stage("external function", call(21, false)),
      stage("resume caller", call(22, false)),
    ]),
  ))
}
