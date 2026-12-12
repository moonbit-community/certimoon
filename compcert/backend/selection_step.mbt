// CompCert v3.18, Selectionproof.v, simulation diagram. See selection.mbt
// for the license. When a call becomes a builtin the two source steps
// entering it and resuming the caller are silent. The middle step
// carries the observable trace. An if-converted branch can instead
// leave the source some bounded number of silent steps behind.

///|
fn define_selection_measure() -> Unit raise {
  def("selection_measure", (
    #|(selection_measure : (Cminor_state) -> Num)(Cminor_State(f, s, k, sp, e, m)) == 1 &&
    #|selection_measure(Cminor_Callstate(fd, args, k, m)) == 0 &&
    #|selection_measure(Cminor_Returnstate(v, k, m)) == 2
  ))
}

///|
let selection_diagram : String = selection_prog_params + selection_prog + (
  #| → (∀ s1 : Cminor_state, ∀ t : List[Event], ∀ s2 : Cminor_state,
  #|  cminor_step(genv_globalenv(p), s1, t, s2) →
  $|  (∀ t1 : Cminorsel_state, \{selection_states}s1, t1) → cminortyping_wt_state(s1) →
  #|    (∃ t2 : Cminorsel_state, smallstep_plus(cminorsel_step, genv_globalenv(tp), t1, t, t2) &&
  $|      \{selection_states}s2, t2)) ||
  $|    (selection_measure(s2) < selection_measure(s1) && t == e0 && \{selection_states}s2, t1)) ||
  #|    (∃ t2 : Cminorsel_state, ∃ n : Num, cminorsel_step(genv_globalenv(tp), t1, t, t2) &&
  #|      smallstep_eventually(cminor_step, cminor_final_state, genv_globalenv(p), n, s2,
  $|        (s3 : Cminor_state) => \{selection_states}s3, t2)))))
)

///|
fn selection_step_cases() -> @tactics.Tactic raise {
  seq([
    @tactics.repeat_tac(@tactics.strip_tac),
    cminorgen_invert("cminor_step", []),
    cminorgen_invert("selection_match_states", [
      @ind_types.distinctness("cminor_state"), @ind_types.injectivity("cminor_state"),
      @ind_types.distinctness("fundef"), @ind_types.injectivity("fundef"),
      @ind_types.distinctness("cminor_cont"), @ind_types.injectivity("cminor_cont"),
    ]),
  ])
}

///|
/// Evaluate a statement operand or an argument list in the empty let
/// environment. Tail calls evaluate the operands before freeing the frame.
fn selection_step_eval(g : @tactics.Goal, kind : String, index? : Int = 0) -> @kernel.Thm raise {
  let fact = (s : String) => cminorgen_fact(g, s)
  let prog = fact("selection_match_prog")
  let symbols = cminorgen_apply("selection_symbols_preserved", [prog])
  let flags = @basics.strip_comb(@kernel.concl(prog)).1.to_array()
  let (ge, state) = cminorgen_target(g)
  let args = @list.List([ge, flags[0], flags[1], state[4], @common.tm("(NIL : Cminorsel_letenv)"), state[5]])
  let rule = cminorgen_apply("selection_sel_" + kind + "_correct", [cminorgen_fact(g, "cminor_eval_" + kind, index~)])
  let ev = @bool.mp(@bool.specl(args, rule), symbols)
  @bool.mp(@bool.mp(ev, fact("selection_env_lessdef")), fact("mem_extends"))
}

///|
fn selection_one_step(
  matched : @kernel.Thm, rule : Int, premises : Array[@kernel.Thm],
) -> @tactics.Tactic raise {
  let step = cminorgen_constructor("cminorsel_step", rule, premises)
  seq([
    @tactics.disj1_tac, @tactics.exists_tac(@kernel.rand(@kernel.concl(matched))),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([@tactics.match_mp_tac(thm("smallstep_plus_one")), @tactics.match_accept_tac(step)]),
      @tactics.match_accept_tac(matched),
    ])),
  ])
}

///|
/// After an assignment, store, builtin or call the continuation of the
/// translated skip can be chosen freely. Use the caller's map and types.
fn selection_match_skip(
  g : @tactics.Goal, env : @kernel.Thm, mem : @kernel.Thm,
) -> @kernel.Thm raise {
  let fact = (name : String) => cminorgen_fact(g, name)
  let cont = fact("selection_match_cont")
  let args = @basics.strip_comb(@kernel.concl(cont)).1.to_array()
  let tm = @common.tm
  let lhs = @basics.list_mk_comb(tm("selection_sel_stmt"), @list.List([
    args[0], args[1], args[2], args[3], args[4], args[5], args[6],
    tm("Cminor_Sskip"), tm("CminorSel_Sskip"),
  ]))
  let skip = @simp.rewrite_conv(@list.List([@bool.conjunct1(thm("selection_sel_stmt"))]))(lhs)
  cminorgen_constructor("selection_match_states", 0, [
    fact("linkorder_program"), fact("selection_sel_function"), fact("cminortyping_type_function"),
    cont, skip, env, mem,
  ])
}

///|
/// Ordered as in Cminor.step. The last two rules each have an extra
/// case for a call that was compiled into a builtin.
fn prove_selection_step() -> Unit raise {
  let ctl = selection_step_control
  let call = selection_step_call
  let expr = selection_step_if
  let leave = selection_step_leave
  lemma("selection_sel_step_correct", selection_diagram,
    @tactics.thenl(selection_step_cases(), @list.List([
      stage("skip sequence", ctl(0)), stage("skip block", ctl(1)),
      stage("implicit return", leave(2)), stage("assignment", expr(3)),
      stage("store", expr(4)), stage("call", call(5)),
      stage("tail call", call(6)), stage("builtin", call(7)),
      stage("sequence", ctl(8)), stage("conditional", expr(9)),
      stage("loop", ctl(10)), stage("block", ctl(11)),
      stage("exit sequence", ctl(12)), stage("exit block zero", ctl(13)),
      stage("exit block successor", ctl(14)), stage("switch", ctl(15)),
      stage("empty return", leave(16)), stage("return value", leave(17)),
      stage("label", ctl(18)), stage("goto", ctl(19)),
      stage("internal function", selection_step_entry()),
      stage("external function", call(21)), stage("inlined external function", call(22)),
      stage("resume caller", selection_step_resume(false)),
      stage("resume inlined caller", selection_step_resume(true)),
    ])))
}
