// CompCert v3.18, backend/RTLgenproof.v. Structural cases of
// transl_step_correct. See rtlgen.mbt for the license.

///|
fn rtlgen_flow_state(
  g : @tactics.Goal, graph : @kernel.Thm, cont : @kernel.Thm,
  env : @kernel.Thm, ext : @kernel.Thm,
) -> @kernel.Thm raise {
  cminorgen_constructor("rtlgen_match_states", 0, [
    cminorgen_fact(g, "rtlgen_map_wf"), graph, cminorgen_fact(g, "rtlgen_tr_fun"), cont, env, ext,
  ])
}

///|
fn rtlgen_flow_same(
  g : @tactics.Goal, graph : @kernel.Thm, cont : @kernel.Thm,
) -> @kernel.Thm raise {
  rtlgen_flow_state(g, graph, cont, cminorgen_fact(g, "rtlgen_match_env"), cminorgen_fact(g, "mem_extends"))
}

///|
// A skip enters the normal continuation directly. An exit enters its
// selected block continuation, even when it discards a pending sequence.
fn rtlgen_flow_leaf(cont : @kernel.Thm, lookup : @kernel.Thm?) -> @kernel.Thm raise {
  let args = @basics.strip_comb(@kernel.concl(cont)).1.to_array()
  let rules = @bool.conjuncts_rule(thm("rtlgen_tr_stmt_rules")).to_array()
  let tail = [args[3], args[4], args[5], args[6], args[7]]
  match lookup {
    None => @bool.specl(@list.List([args[0], args[1]] + tail), rules[0])
    Some(h) => {
      let (lhs, rhs) = @kernel.dest_eq(@kernel.concl(h))
      let n = @kernel.rand(@kernel.rand(lhs))
      let params = [args[0], args[1], n, @kernel.rand(rhs)] + tail
      @bool.mp(@bool.specl(@list.List(params), rules[12]), h)
    }
  }
}

///|
fn rtlgen_flow_pop(i : Int) -> @tactics.Tactic raise {
  let reduce = match i {
    13 => seq([
      @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([
        thm("list_nth_z"), @ind_types.injectivity("option"),
      ]))), subst_vars(),
    ])
    14 => {
      let succ = @tactics.prove(@common.tm((
        #|∀ n : Num, ∀ nd : Positive, ∀ nexits : List[Positive],
        #|  list_nth_z(CONS(nd, nexits), int_of_num(SUC(n))) == list_nth_z(nexits, int_of_num(n))
      )), seq([
        rw([thm("list_nth_z"), @int.thm("INT_OF_NUM_EQ"), @nums.thm("NOT_SUC")]),
        rw([@equal.gsym(@int.thm("INT_OF_NUM_SUC")),
          @int.arith_rule(@common.tm("∀ x : Int, ∀ y : Int, x + y - y == x"))]),
      ]))
      @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([succ])))
    }
    _ => @tactics.all_tac
  }
  seq([
    cminorgen_invert("rtlgen_tr_cont", [
      @ind_types.distinctness("cminorsel_cont"), @ind_types.injectivity("cminorsel_cont"),
    ]), reduce, g => {
      let cont = cminorgen_fact(g, "rtlgen_tr_cont")
      let graph = match i {
        0 => cminorgen_fact(g, "rtlgen_tr_stmt")
        1 | 13 => rtlgen_flow_leaf(cont, None)
        _ => rtlgen_flow_leaf(cont, Some(cminorgen_fact(g, "list_nth_z")))
      }
      rtlgen_stutter(rtlgen_flow_same(g, graph, cont))(g)
    },
  ])
}

///|
fn rtlgen_flow_nop(g : @tactics.Goal, at : @kernel.Thm, next : @kernel.Thm) -> @tactics.Tactic raise {
  let ge = @kernel.rand(@kernel.concl(cminorgen_fact(g, "rtlgen_expr_genvs")))
  let src = rtlgen_step_start(g)
  let rule = cminorgen_constructor("rtl_step", 0, [at])
  let step = @bool.specl(@list.List([ge, src[0], src[2], src[4], src[5]]), rule)
  rtlgen_plus(cminorgen_apply("smallstep_plus_one", [step]), next)
}

///|
// On the first iteration the entry Inop jumps into the loop body.
// The pending Kseq starts subsequent iterations at the back edge.
fn rtlgen_flow_enter(i : Int) -> @tactics.Tactic {
  g => {
    let graph = cminorgen_fact(g, "rtlgen_tr_stmt")
    let cont = cminorgen_fact(g, "rtlgen_tr_cont")
    let seq_cont = (next : @kernel.Thm) => cminorgen_constructor("rtlgen_tr_cont", 0, [next, cont])
    if i == 10 {
      let entry = cminorgen_fact(g, "ptree_get", index=1)
      let back = cminorgen_fact(g, "ptree_get")
      let nd = @basics.strip_comb(@kernel.concl(cont)).1.unsafe_nth(3)
      let again = @bool.spec(nd, cminorgen_constructor("rtlgen_tr_stmt", 10, [graph, back, back]))
      return rtlgen_flow_nop(g, entry, rtlgen_flow_same(g, graph, seq_cont(again)))(g)
    }
    let after = match i {
      8 => seq_cont(cminorgen_fact(g, "rtlgen_tr_stmt", index=1))
      11 => cminorgen_constructor("rtlgen_tr_cont", 1, [cont])
      _ => cont
    }
    rtlgen_stutter(rtlgen_flow_same(g, graph, after))(g)
  }
}

///|
fn rtlgen_flow_branch(i : Int) -> @tactics.Tactic {
  g => {
    let fact = (name : String) => cminorgen_fact(g, name)
    let cont = fact("rtlgen_tr_cont")
    let kind = if i == 9 { "condexpr" } else { "exitexpr" }
    rtlgen_step_eval(g, kind, fact("rtlgen_match_env"), fact("mem_extends"), fields => {
      if i == 15 {
        let graph = rtlgen_flow_leaf(cont, Some(fields[1]))
        return rtlgen_star(fields[0], rtlgen_flow_state(g, graph, cont, fields[2], fields[3]))
      }
      let (head, args) = @basics.strip_comb(@kernel.concl(fact("rtlgen_tr_stmt")))
      let yes = @basics.strip_comb(@kernel.concl(cminorgen_fact(g, "rtlgen_tr_stmt", index=1))).1
      let selected = args.to_array()
      let flag = @kernel.rand(@kernel.concl(fact("cminorsel_eval_condexpr")))
      selected[2] = @class.mk_cond(flag, yes.unsafe_nth(2), selected[2])
      let dst = @kernel.rand(@kernel.concl(fields[0]))
      selected[3] = @basics.strip_comb(dst).1.unsafe_nth(3)
      let goal = @basics.list_mk_comb(head, @list.List(selected))
      seq([
        @tactics.subgoal_then(goal, chosen =>
          rtlgen_plus(fields[0], rtlgen_flow_state(g, chosen, cont, fields[1], fields[3]))),
        @class.cond_cases_tac, @simp.asm_rewrite_tac(@list.List([])),
      ])
    })(g)
  }
}

///|
fn rtlgen_flow_goto() -> @tactics.Tactic {
  g => {
    let frame = cminorgen_fact(g, "rtlgen_tr_fun")
    let lookup = cminorgen_fact(g, "ptree_get")
    let find = cminorgen_fact(g, "cminorsel_find_label")
    let call = cminorgen_apply("rtlgen_tr_cont_call_cont", [cminorgen_fact(g, "rtlgen_tr_cont")])
    let cases = @simp.once_rewrite_rule(@list.List([thm("rtlgen_tr_fun_cases")]))(frame)
    seq([@tactics.strip_assume_tac(cases), h => {
      let body = cminorgen_fact(h, "rtlgen_tr_stmt")
      let label = cminorgen_apply("rtlgen_tr_find_label", [lookup, find, body, call])
      @tactics.choose_then(a => @tactics.choose_then(b => @tactics.choose_then(hit => {
        let (at, rest) = @bool.conj_pair(hit)
        let (graph, cont) = @bool.conj_pair(rest)
        rtlgen_flow_nop(h, at, rtlgen_flow_same(h, graph, cont))
      })(b))(a))(label)(h)
    }])(g)
  }
}

///|
fn rtlgen_step_flow(i : Int) -> @tactics.Tactic raise {
  match i {
    0 | 1 | 12 | 13 | 14 => rtlgen_flow_pop(i)
    8 | 10 | 11 | 18 => rtlgen_flow_enter(i)
    9 | 15 => rtlgen_flow_branch(i)
    19 => rtlgen_flow_goto()
    _ => raise Failure("unexpected RTLgen control-flow case")
  }
}
