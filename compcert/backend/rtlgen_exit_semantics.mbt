// CompCert v3.18, backend/RTLgenproof.v. Execution of exit
// expressions. See rtlgen.mbt for the license.

///|
fn define_rtlgen_exit_semantics() -> Unit raise {
  def("rtlgen_transl_exitexpr_prop", (
    $|∀ tge : \{rtlgen_tge}, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem,
    #|∀ le : Cminorsel_letenv, ∀ a : Cminorsel_exitexpr, ∀ x : Num,
    #|rtlgen_transl_exitexpr_prop(tge, sp, e, m, le, a, x) ==
    #|  (∀ tm : Mem, ∀ cs : List[Rtl_stackframe], ∀ f : Rtl_function, ∀ map : Rtlgen_mapping,
    $|   ∀ ns : Positive, ∀ nexits : List[Positive], ∀ rs : \{rtlgen_rs},
    #|   rtlgen_map_wf(map) → rtlgen_tr_exitexpr(rtl_fn_code(f), map, a, ns, nexits) →
    #|   rtlgen_match_env(map, e, le, rs) → mem_extends(m, tm) →
    $|   (∃ nd : Positive, ∃ rs' : \{rtlgen_rs}, ∃ tm' : Mem,
    #|     smallstep_star(rtl_step, tge, State(cs, f, sp, ns, rs, tm), e0, State(cs, f, sp, nd, rs', tm')) &&
    #|     list_nth_z(nexits, int_of_num(x)) == SOME(nd) &&
    #|     rtlgen_match_env(map, e, le, rs') && mem_extends(m, tm')))
  ))
}

///|
// The source lookup first selects a translated node, then the RTL
// table instruction takes one silent step to that node.
fn rtlgen_exit_jump(g : @tactics.Goal, prefix : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  let code = cminorgen_fact(g, "ptree_get")
  let table = @simp.rewrite_rule(@list.List([thm("rtlgen_tr_jumptable")]))(
    cminorgen_fact(g, "rtlgen_tr_jumptable"))
  let target = @drule.match_mp(table)(cminorgen_fact(g, "list_nth_z"))
  let integer = @tactics.prove(@common.tm(
    "∀ n : Word[32], ∀ v : Val, val_lessdef(Vint(n), v) == (v == Vint(n))"),
    rw([thm("val_lessdef_cases"), @ind_types.distinctness("val"), @equal.gsym(@ind_types.distinctness("val"))]))
  let value = @simp.rewrite_rule(@list.List([integer]))(prefix[2])
  @tactics.choose_then(h => {
    let (lookup, dest) = @bool.conj_pair(h)
    let step = cminorgen_constructor("rtl_step", 8, [code, value, lookup])
    let exec : @tactics.Tactic = goal => {
      let silent = @common.tm("e0")
      let rule = @bool.specl(@list.List([silent, @kernel.rand(goal.1), silent]),
        cminorgen_apply("smallstep_star_right", [prefix[0]]))
      @tactics.thenl(cminorgen_premises(rule), @list.List([
        seq([rw([thm("e0")]), @tactics.match_accept_tac(step)]), rw([thm("E0_left")]),
      ]))(goal)
    }
    let nd = @kernel.rand(@kernel.rand(@kernel.concl(dest)))
    seq([@tactics.exists_tac(nd), rtlgen_flow_end(prefix, [
      exec, @tactics.accept_tac(dest), @tactics.accept_tac(prefix[1]), @tactics.accept_tac(prefix[4]),
    ])])
  })(target)
}

///|
// Execute a selected branch or the body of a let expression. Only the
// latter changes the let environment, which is restored on exit.
fn rtlgen_exit_body(
  cond : Bool, ih : @kernel.Thm, prefix : Array[@kernel.Thm],
  wf : @kernel.Thm, graph : @kernel.Thm, env : @kernel.Thm,
) -> @tactics.Tactic raise {
  let ext = prefix[prefix.length() - 1]
  let run = if cond { cminorgen_apply("smallstep_plus_star", [prefix[0]]) } else { prefix[0] }
  let state = @basics.strip_comb(@kernel.rand(@kernel.concl(run))).1.to_array()
  let args = @basics.strip_comb(@kernel.concl(graph)).1.to_array()
  let params = [state[5], state[0], state[1], args[1], state[3], args[4], state[4]]
  let prop = @simp.rewrite_rule(@list.List([thm("rtlgen_transl_exitexpr_prop")]))(ih)
  let rest = @bool.specl(@list.List(params), prop)
  let execution = @bool.mp(@bool.mp(@bool.mp(@bool.mp(rest, wf), graph), env), ext)
  @tactics.choose_then(node => @tactics.choose_then(regs => @tactics.choose_then(result => {
    let fields = @bool.conjuncts_rule(result).to_array()
    let matched = if cond { fields[2] } else {
      cminorgen_apply("rtlgen_match_env_unbind_letvar", [fields[2]])
    }
    let finish = @basics.strip_comb(@kernel.rand(@kernel.concl(fields[0]))).1.to_array()
    let both = cminorgen_apply("smallstep_star_trans", [run, fields[0]])
    seq([
      @tactics.exists_tac(finish[3]), @tactics.exists_tac(finish[4]), @tactics.exists_tac(finish[5]),
      rw([fields[1], matched, fields[3]]), @tactics.match_mp_tac(both), rw([thm("E0_left")]),
    ])
  })(regs))(node))(execution)
}

///|
fn rtlgen_exit_case(i : Int) -> @tactics.Tactic {
  g => {
    let fact = (key : String) => cminorgen_fact(g, key)
    let wf = fact("rtlgen_map_wf")
    let env = fact("rtlgen_match_env")
    let ext = fact("mem_extends")
    // Removing the exit-node binder leaves the same two witnesses
    // as the expression execution diagram.
    let expr_goal = (g.0, @basics.dest_exists(g.1).1)
    if i == 0 {
      let start = rtlgen_expr_start(expr_goal)
      return seq([
        @tactics.exists_tac(start[3]), @tactics.exists_tac(start[4]), @tactics.exists_tac(start[5]),
        rw([thm("smallstep_star_refl"), fact("list_nth_z"), env, ext]),
      ])(g)
    }
    let cond = i == 2
    let kind = if cond { "condexpr" } else { "expr" }
    let sub = cminorgen_apply("rtlgen_transl_" + kind + "_correct", [
      fact("cminorsel_eval_" + kind), fact("rtlgen_expr_genvs"),
    ])
    let entry = fact(if cond { "rtlgen_tr_condition" } else { "rtlgen_tr_expr" })
    rtlgen_expr_run(expr_goal, kind, sub, wf, entry, env, ext, prefix => {
      if i == 1 { return rtlgen_exit_jump(g, prefix) }
      let ih = fact("rtlgen_transl_exitexpr_prop")
      let graph = fact("rtlgen_tr_exitexpr")
      if cond {
        let (head, args) = @basics.strip_comb(@kernel.concl(graph))
        let selected = args.to_array()
        selected[2] = @basics.strip_comb(@kernel.concl(ih)).1.unsafe_nth(5)
        let state = @kernel.rand(@kernel.concl(prefix[0]))
        selected[3] = @basics.strip_comb(state).1.unsafe_nth(3)
        let goal = @basics.list_mk_comb(head, @list.List(selected))
        seq([
          @tactics.subgoal_then(goal, chosen => rtlgen_exit_body(true, ih, prefix, wf, chosen, prefix[1])),
          @class.cond_cases_tac, @simp.asm_rewrite_tac(@list.List([])),
        ])
      } else {
        let bound = cminorgen_apply("rtlgen_match_env_bind_letvar", [prefix[1], prefix[2]])
        @tactics.first_assum(fresh => {
          let wf1 = cminorgen_apply("rtlgen_add_letvar_wf", [wf, fresh])
          rtlgen_exit_body(false, ih, prefix, wf1, graph, bound)
        })
      }
    })(g)
  }
}

///|
fn prove_rtlgen_exit_semantics() -> Unit raise {
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let cases = seq([
    @tactics.match_mp_tac(thm("cminorsel_eval_exitexpr_induct")),
    @tactics.repeat_tac(@tactics.conj_tac), strip, g => {
      let ge = cminorgen_fact(g, "rtlgen_expr_genvs")
      @tactics.repeat_tac(@tactics.first_x_assum(ih =>
        @tactics.assume_tac(@drule.match_mp(ih)(ge))))(g)
    },
    rw([thm("rtlgen_transl_exitexpr_prop")]), strip,
    cminorgen_invert("rtlgen_tr_exitexpr", [
      @ind_types.injectivity("cminorsel_exitexpr"), @ind_types.distinctness("cminorsel_exitexpr"),
    ]),
  ])
  lemma("rtlgen_transl_exitexpr_correct", cminorsel_eval_context + (
    #|∀ a : Cminorsel_exitexpr, ∀ x : Num, cminorsel_eval_exitexpr(ge, sp, e, m, le, a, x) →
    $|  (∀ tge : \{rtlgen_tge}, rtlgen_expr_genvs(ge, tge) → rtlgen_transl_exitexpr_prop(tge, sp, e, m, le, a, x))
  ), @tactics.thenl(cases, @list.List([
    stage("XEexit", rtlgen_exit_case(0)), stage("XEjumptable", rtlgen_exit_case(1)),
    stage("XEcondition", rtlgen_exit_case(2)), stage("XElet", rtlgen_exit_case(3)),
  ])))
}
