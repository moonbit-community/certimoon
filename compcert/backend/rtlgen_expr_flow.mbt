// CompCert v3.18, backend/RTLgenproof.v. See rtlgen.mbt for the license.
// Branches, let-bindings and argument lists in the mutual expression
// induction. A conditional execution takes at least one RTL step.

///|
fn rtlgen_flow_end(
  fields : Array[@kernel.Thm], proofs : Array[@tactics.Tactic],
) -> @tactics.Tactic raise {
  let rs = @kernel.rand(@kernel.concl(fields[1]))
  let tm = @kernel.rand(@kernel.concl(fields[fields.length() - 1]))
  seq([@tactics.exists_tac(rs), @tactics.exists_tac(tm),
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List(proofs))])
}

///|
fn rtlgen_flow_compose(
  i : Int, first : Array[@kernel.Thm], last : Array[@kernel.Thm],
) -> @tactics.Tactic raise {
  let cond = i == 11 || i == 12
  let run = if i == 3 { cminorgen_apply("smallstep_plus_star", [first[0]]) } else { first[0] }
  let trans = match i {
    11 => "smallstep_plus_trans"
    12 => "smallstep_star_plus_trans"
    _ => "smallstep_star_trans"
  }
  let exec = seq([@tactics.match_mp_tac(cminorgen_apply(trans, [run, last[0]])), rw([thm("E0_left")])])
  let env = if i == 4 || i == 12 {
    cminorgen_apply("rtlgen_match_env_unbind_letvar", [last[1]])
  } else {
    last[1]
  }
  let fields = [exec, @tactics.accept_tac(env)]
  let keep1 = first[first.length() - 2]
  let keep2 = last[last.length() - 2]
  let mem = @lists.thm("MEM")
  if i == 9 {
    // The tail protected the register allocated for the head.
    fields.push(seq([rw([@lists.thm("MAP"), thm("val_lessdef_list_cons"), last[2]]),
      op_meson([first[2], @simp.rewrite_rule(@list.List([mem]))(keep2)])]))
  } else if !cond {
    fields.push(@tactics.accept_tac(last[2]))
  }
  fields.push(op_meson([keep1, @simp.rewrite_rule(@list.List([mem]))(keep2)]))
  fields.push(@tactics.accept_tac(last[last.length() - 1]))
  rtlgen_flow_end(last, fields)
}

///|
/// Turn the translated argument list into an execution of Icond.
fn rtlgen_flow_test(g : @tactics.Goal, args : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  let code = cminorgen_fact(g, "ptree_get")
  let eval = cminorgen_apply("eval_condition_lessdef",
    [args[2], args[4], cminorgen_fact(g, "eval_condition")])
  let cond = @bool.conjuncts_rule(thm("rtl_step_rules")).to_array()[7]
  let exec : @tactics.Tactic = goal => {
    let target = @kernel.rand(goal.1)
    let pc = @basics.strip_comb(target).1.unsafe_nth(3)
    let step = @drule.match_mp(cond)(@bool.conj(code, @bool.conj(eval, @kernel.refl(pc))))
    let silent = @common.tm("e0")
    let rule = @bool.specl(@list.List([silent, target, silent]),
      cminorgen_apply("smallstep_plus_right", [args[0]]))
    @tactics.thenl(cminorgen_premises(rule), @list.List([
      seq([rw([thm("e0")]), @tactics.match_accept_tac(step)]), rw([thm("E0_left")]),
    ]))(goal)
  }
  rtlgen_flow_end(args, [exec, @tactics.accept_tac(args[1]),
    @tactics.accept_tac(args[3]), @tactics.accept_tac(args[4])])
}

///|
fn rtlgen_expr_flow(i : Int) -> @tactics.Tactic raise {
  guard [3, 4, 8, 9, 10, 11, 12].contains(i) else { raise Failure("unexpected RTLgen expression case") }
  g => {
    let wf = cminorgen_fact(g, "rtlgen_map_wf")
    let env = cminorgen_fact(g, "rtlgen_match_env")
    let ext = cminorgen_fact(g, "mem_extends")
    if i == 8 {
      let start = rtlgen_expr_start(g)
      return seq([@tactics.exists_tac(start[4]), @tactics.exists_tac(start[5]),
        rw([thm("smallstep_star_refl"), env, ext, @lists.thm("MAP"), thm("val_lessdef_list_nil")])])(g)
    }
    let prop = (kind : String, index : Int) => cminorgen_fact(g, "rtlgen_transl_" + kind + "_prop", index~)
    let tr = (kind : String, index : Int) =>
      cminorgen_fact(g, if kind == "condexpr" { "rtlgen_tr_condition" } else { "rtlgen_tr_" + kind }, index~)
    let cond = i == 3 || i == 11
    let kind = if cond { "condexpr" } else if i == 10 { "exprlist" } else { "expr" }
    let entry = tr(kind, match i { 4 => 1; 11 => 2; _ => 0 })
    rtlgen_expr_run(g, kind, prop(kind, 0), wf, entry, env, ext, first => {
      if i == 10 { return rtlgen_flow_test(g, first) }
      let body = match i { 3 | 4 => "expr"; 9 => "exprlist"; _ => "condexpr" }
      let ih = prop(body, if i == 4 || i == 11 { 1 } else { 0 })
      let done = (last : Array[@kernel.Thm]) => rtlgen_flow_compose(i, first, last)
      let more = first[first.length() - 1]
      if cond {
        // The same boolean chooses both the expression and its entry.
        let (head, args) = @basics.strip_comb(@kernel.concl(tr(body, 0)))
        let selected = args.to_array()
        selected[3] = @basics.strip_comb(@kernel.concl(ih)).1.unsafe_nth(5)
        let end_state = @kernel.rand(@kernel.concl(first[0]))
        selected[4] = @basics.strip_comb(end_state).1.unsafe_nth(3)
        let goal = @basics.list_mk_comb(head, @list.List(selected))
        seq([@tactics.subgoal_then(goal, chosen =>
          rtlgen_expr_run(g, body, ih, wf, chosen, first[1], more, done)),
          @class.cond_cases_tac, @simp.asm_rewrite_tac(@list.List([]))])
      } else if i == 9 {
        rtlgen_expr_run(g, body, ih, wf, tr(body, 0), first[1], more, done)
      } else {
        let bound = cminorgen_apply("rtlgen_match_env_bind_letvar", [first[1], first[2]])
        @tactics.first_assum(fresh => {
          let wf1 = cminorgen_apply("rtlgen_add_letvar_wf", [wf, fresh])
          rtlgen_expr_run(g, body, ih, wf1, tr(body, 0), bound, more, done)
        })
      }
    })(g)
  }
}
