// CompCert v3.18, Cminorgenproof.v, the switch step.
// See cminorgen.mbt for the license.

///|
fn prove_cminorgen_switch_argument() -> Unit raise {
  lemma("cminorgen_switch_argument_inject", (
    $|∀ long : Bool, ∀ v : Val, ∀ n : Int, switch_argument(long, v, n) →
    $| (∀ f : \{op_injection_type}, ∀ tv : Val, val_inject(f, v, tv) → switch_argument(long, tv, n))
  ), seq([
    @tactics.match_mp_tac(thm("switch_argument_induct")),
    rw([thm("val_inject_int_l"), thm("val_inject_long_l")]),
    @tactics.repeat_tac(@tactics.strip_tac), subst_vars(), rw([thm("switch_argument_rules")]),
  ]))
}

///|
/// The descent runs at least once. Append the switch step itself and
/// the silent path to the entry of the selected statement suffix.
fn cminorgen_switch_run(
  enter : @kernel.Thm, dispatch : @kernel.Thm, ascend : @kernel.Thm, leave : @kernel.Thm, matched : @kernel.Thm,
) -> @tactics.Tactic raise {
  let args = @basics.strip_comb(@kernel.concl(enter)).1
  let end_state = @kernel.rand(@kernel.concl(matched))
  let e0 = @common.tm("e0")
  let after = @drule.match_mp(@drule.match_mp(cminorgen_silent_trans("star"))(ascend))(
    cminorgen_apply("smallstep_plus_star", [leave]))
  let join = @bool.specl(@list.List([e0, end_state, e0]), cminorgen_apply("smallstep_plus_star_trans", [enter]))
  let mid = @basics.strip_comb(@kernel.concl(ascend)).1.unsafe_nth(2)
  let left = @bool.ispecl(@list.List([
    @common.tm("cminor_step"), args.unsafe_nth(1), args.unsafe_nth(4), e0, mid, e0, end_state, e0,
  ]), thm("smallstep_star_left"))
  let silent = rw([thm("e0"), thm("eapp"), @lists.thm("APPEND")])
  seq([
    @tactics.disj1_tac, @tactics.exists_tac(end_state), rw([matched, @equal.sym(thm("e0"))]),
    @tactics.thenl(cminorgen_premises(join), @list.List([
      @tactics.thenl(cminorgen_premises(left), @list.List([
        seq([rw([thm("e0")]), @tactics.match_accept_tac(dispatch)]), @tactics.accept_tac(after), silent,
      ])), silent,
    ])),
  ])
}

///|
fn cminorgen_switch_step(g : @tactics.Goal) -> @tactics.Goalstate raise {
  let fact = (s : String) => cminorgen_fact(g, s)
  let (ge, state) = cminorgen_target(g)
  let env = [ge, state[0], state[3], state[4], state[5]]
  let tr = fact("cminorgen_transl_stmt")
  let cont = fact("cminorgen_match_cont")
  let k = @basics.strip_comb(@kernel.concl(cont)).1
  let suffix = @kernel.rand(@kernel.dest_eq(@kernel.concl(tr)).0)
  let labels = @kernel.rand(suffix)
  let arg = fact("switch_argument")
  let selected = @bool.specl(@list.List([@kernel.rand(@kernel.concl(arg)), labels]), thm("cminorgen_switch_table_select"))
  let descent = @bool.specl(@list.List([k.unsafe_nth(2), k.unsafe_nth(3), state[2]]), thm("cminorgen_switch_descent"))
  let ascent = @bool.specl(@list.List(env + [k.unsafe_nth(2), k.unsafe_nth(3)]), thm("cminorgen_switch_ascent"))
  let jump = @drule.match_mp(ascent)(selected)
  let translated = @simp.rewrite_rule(@list.List([thm("cminorgen_transl_stmt")]))(tr)
  cminorgen_binds(1, translated, (xs, rest) => cminorgen_evaluate(g, xs[0], (ev, inj) => {
    let lifted = cminorgen_apply("cminorgen_switch_argument_inject", [arg, inj])
    let dispatch = cminorgen_constructor("cminor_step", 15, [ev, lifted])
    @tactics.choose_then(entry => {
      let (first, run) = @bool.conj_pair(entry)
      let enter = @bool.specl(@list.List(env), run)
      seq([@tactics.assume_tac(first), @tactics.choose_then(next => {
        let (ascend, last) = @bool.conj_pair(next)
        let end_case = cminorgen_apply("cminorgen_switch_match_states", [
          last, fact("cminorgen_transl_funbody"), fact("mem_inject"), fact("cminorgen_match_callstack"), cont,
        ])
        @tactics.choose_then(finish => {
          let (leave, matched) = @bool.conj_pair(finish)
          cminorgen_switch_run(enter, dispatch, ascend, leave, matched)
        })(@bool.spec(ge, end_case))
      })(@drule.match_mp(jump)(first))])
    })(@drule.match_mp(descent)(rest))
  }))(g)
}
