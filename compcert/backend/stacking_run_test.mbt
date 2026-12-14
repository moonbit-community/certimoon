// Exercise the whole-program simulation on the terminating run from
// linear_test.mbt. Both functions need 32 bytes. The caller has one
// local slot and the callee has four bytes of stack data.

///|
fn stacking_check_run(
  program : String, main : String, callee : String, retcode : String, execution : @kernel.Thm,
) -> Unit raise {
  let th = @compcert_backend.thm
  let tm = @common.tm
  let slot = "integers_repr(int_of_num(16))"
  let body = stacking_mach_function((
    #|[Mach_Mlabel(XH), Mach_Mgoto(XO(XH)), Mach_Mreturn, Mach_Mlabel(XO(XH)),
    $| Mach_Mop(Ointconst(\{retcode}), NIL, R5), Mach_Msetstack(R5, \{slot}, Tint),
    $| Mach_Mgetstack(\{slot}, Tint, R6), Mach_Mop(Omove, [R6], R10),
    $| Mach_Mcond(Ccompimm(Ceq, \{retcode}), [R10], XI(XH)), Mach_Mreturn, Mach_Mlabel(XI(XH)),
    #| Mach_Mcall(signature_main, INR(XO(XH))), Mach_Mreturn]
  ), "int_of_num(32)")
  let helper = stacking_mach_function((
    $|[Mach_Mstore(Mint32, Ainstack(\{slot}), NIL, R10),
    $| Mach_Mload(Mint32, Ainstack(\{slot}), NIL, R10), Mach_Mreturn]
  ), "int_of_num(32)")
  let dest = "(Mkprogram([(XH, Gfun(Internal(\{body}))), (XO(XH), Gfun(Internal(\{helper})))], [XH], XH) : Mach_program)"
  let translations = [
    stacking_check_function(main, "OK(\{body})"), stacking_check_function(callee, "OK(\{helper})"),
  ]
  let ok = compiler_linear_check("stacking_transf_program(\{program}) == OK(\{dest})", [
    "stacking_transf_program", "stacking_transf_fundef", "transform_partial_program",
    "transform_partial_program2", "transf_globdefs", "transf_partial_fundef", "bind",
    "prog_defs", "prog_public", "prog_main",
  ].map(th) + translations)
  let simulation = @drule.match_mp(th("stacking_transf_program_correct"))(ok)
  let goal = tm((
    #|∀ rao : (Mach_function, Mach_code, Word[64]) -> Bool,
    #|(∀ f : Mach_function, ∀ sg : Signature, ∀ ros : Sum[Mreg, Positive], ∀ c : Mach_code,
    #|  is_tail(CONS(Mach_Mcall(sg, ros), c), mach_fn_code(f)) → (∃ ofs : Word[64], rao(f, c, ofs))) →
    $| (∃ s : Mach_state, ∃ v : Mach_state, mach_initial_state(\{dest}, s) &&
    $|  smallstep_star(mach_step(rao), genv_globalenv(\{dest}), s, NIL, v) && mach_final_state(v, \{retcode}))
  ))
  // Use the witnesses from the simulation to transport the initial
  // state, the trace and the result. No concrete offsets are assumed.
  let view = @simp.rewrite_rule(@list.List([
    "linear_semantics", "mach_semantics", "smallstep_semantics", "smallstep_semantics_gen",
    "smallstep_star_run", "smallstep_initial_state", "smallstep_final_state", "smallstep_step",
    "smallstep_globalenv",
  ].map(th)))
  let pair = (h : @kernel.Thm, f : @tactics.ThmTactic) =>
    @tactics.choose_then(k => @tactics.choose_then(f)(k))(h)
  let proof = @tactics.prove(goal, @tactics.every(@list.List([
    @tactics.gen_tac, @tactics.disch_then(offsets => {
      let sim = @drule.match_mp(simulation)(offsets)
      let relation = @simp.rewrite_rule(@list.List([th("smallstep_forward_simulation")]))(sim)
      pair(relation, props => {
        let fields = @bool.conjuncts_rule(view(@simp.rewrite_rule(@list.List([
          th("smallstep_fsim_properties"),
        ]))(props))).to_array()
        let star = view(@drule.match_mp(th("smallstep_simulation_star"))(props))
        pair(execution, run => {
          let linear = @bool.conjuncts_rule(run).to_array()
          pair(@drule.match_mp(fields[1])(linear[0]), initial => {
            let (start, matched) = @bool.conj_pair(initial)
            let after = @drule.match_mp(@drule.match_mp(star)(linear[1]))(matched)
            pair(after, finish => {
              let (steps, related) = @bool.conj_pair(finish)
              let result = @drule.match_mp(@drule.match_mp(fields[2])(related))(linear[2])
              @tactics.every(@list.List([
                @tactics.exists_tac(@kernel.rand(@kernel.concl(start))),
                @tactics.exists_tac(@kernel.rand(@kernel.concl(related))),
                @tactics.accept_tac(@bool.conj(start, @bool.conj(steps, result))),
              ]))
            })
          })
        })
      })
    }),
  ])))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}
