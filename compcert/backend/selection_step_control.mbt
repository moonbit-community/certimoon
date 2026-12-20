// CompCert v3.18, Selectionproof.v, structural cases of sel_step_correct.
// See selection.mbt for the license.

///|
// These steps change the statement and continuation. The function,
// stack pointer, environments and related memories are unchanged.
fn selection_control_frame(
  g : @tactics.Goal, tr : @kernel.Thm, cont : @kernel.Thm,
) -> @kernel.Thm raise {
  let fact = (name : String) => cminorgen_fact(g, name)
  let matched = cminorgen_constructor("selection_match_states", 0, [
    fact("linkorder_program"), fact("selection_sel_function"), fact("cminortyping_type_function"),
    cont, tr, fact("selection_env_lessdef"), fact("mem_extends"),
  ])
  @bool.spec(cminorgen_target(g).1[3], matched)
}

///|
fn selection_control_output(result : @kernel.Thm) -> @kernel.Thm raise {
  @equal.sym(@simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))(result))
}

///|
// A block exit may decrement its depth, and a switch computes a new
// depth. Read the resulting Sexit from the source successor in the diagram.
fn selection_control_exit(g : @tactics.Goal) -> @kernel.Thm raise {
  let cont = cminorgen_fact(g, "selection_match_cont")
  let args = @basics.strip_comb(@kernel.concl(cont)).1.to_array()
  let (_, body) = @basics.dest_exists(@basics.dest_disj(g.1).0)
  let source = @kernel.rand(@kernel.rator(@basics.dest_conj(body).1))
  let stmt = @basics.strip_comb(source).1.unsafe_nth(1)
  let lhs = @basics.list_mk_comb(@common.tm("selection_sel_stmt"), @list.List([
    args[0], args[1], args[2], args[3], args[4], args[5], args[6], stmt, @common.tm("CminorSel_Sskip"),
  ]))
  let tr = @simp.rewrite_conv(@list.List([thm("selection_sel_stmt")]))(lhs)
  selection_control_frame(g, tr, cont)
}

///|
fn selection_control_pop(i : Int) -> @tactics.Tactic {
  g => {
    let tr = cminorgen_fact(g, "selection_sel_stmt")
    let result = @simp.rewrite_rule(@list.List([thm("selection_sel_stmt")]))(tr)
    seq([
      rw([selection_control_output(result)]),
      // Remove the completed instruction before exposing a suspended
      // selection_sel_stmt premise from the sequence continuation.
      @tactics.undisch_tac(@kernel.concl(tr)), @tactics.disch_then(_ => @tactics.all_tac),
      cminorgen_invert("selection_match_cont", [
        @ind_types.distinctness("cminor_cont"), @ind_types.injectivity("cminor_cont"),
      ]),
      next => {
        let fact = (name : String) => cminorgen_fact(next, name)
        let matched = match i {
          0 => selection_control_frame(next, fact("selection_sel_stmt"), fact("selection_match_cont"))
          1 | 13 => @bool.spec(cminorgen_target(next).1[3],
            selection_match_skip(next, fact("selection_env_lessdef"), fact("mem_extends")))
          _ => selection_control_exit(next)
        }
        selection_one_step(matched, i, [])(next)
      },
    ])(g)
  }
}

///|
fn selection_control_enter(i : Int) -> @tactics.Tactic {
  g => {
    let tr = cminorgen_fact(g, "selection_sel_stmt")
    let cont = cminorgen_fact(g, "selection_match_cont")
    let start = @simp.rewrite_rule(@list.List([thm("selection_sel_stmt")]))(tr)
    cminorgen_binds(if i == 8 { 2 } else { 1 }, start, (xs, result) => {
      let eq = selection_control_output(result)
      // Selection translates the second statement first, then passes
      // it to the first statement as its approximate continuation.
      let next = match i {
        8 => cminorgen_constructor("selection_match_cont", 0, [xs[0], cont])
        10 => cminorgen_constructor("selection_match_cont", 0, [
          @simp.rewrite_rule(@list.List([eq]))(tr), cont,
        ])
        11 => cminorgen_constructor("selection_match_cont", 1, [cont])
        _ => cont
      }
      let matched = selection_control_frame(g, xs[xs.length() - 1], next)
      seq([rw([eq]), selection_one_step(matched, i, [])])
    })(g)
  }
}

///|
fn selection_control_switch(g : @tactics.Goal) -> @tactics.Goalstate raise {
  let fact = (name : String) => cminorgen_fact(g, name)
  let tr = @simp.rewrite_rule(@list.List([thm("selection_sel_stmt")]))(fact("selection_sel_stmt"))
  let value = selection_step_eval(g, "expr")
  let matched = selection_control_exit(g)
  @tactics.choose_then(h => {
    let (ev, ld) = @bool.conj_pair(h)
    let step = cminorgen_apply("selection_switch_stmt_correct", [fact("switch_argument"), tr, ev, ld])
    seq([
      @tactics.disj1_tac, @tactics.exists_tac(@kernel.rand(@kernel.concl(matched))),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([@tactics.match_mp_tac(thm("smallstep_plus_one")), @tactics.match_accept_tac(step)]),
        @tactics.accept_tac(matched),
      ])),
    ])
  })(value)(g)
}

///|
// Label search restarts at the function body with the call continuation.
// The type checker fixes the same environment as the current frame.
fn selection_control_goto(g : @tactics.Goal) -> @tactics.Goalstate raise {
  let fact = (name : String) => cminorgen_fact(g, name)
  let result = @simp.rewrite_rule(@list.List([thm("selection_sel_stmt")]))(fact("selection_sel_stmt"))
  let cont = fact("selection_match_cont")
  let frame = @basics.strip_comb(@kernel.concl(cont)).1.to_array()
  let call = cminorgen_apply("selection_call_cont_commut", [cont])
  let restart = @bool.specl(@list.List([frame[4], frame[5], frame[6]]),
    cminorgen_apply("selection_match_cont_other", [call]))
  let found = fact("cminor_find_label")
  let lbl = @basics.strip_comb(@equal.lhs(@kernel.concl(found))).1.unsafe_nth(0)
  let fields = cminorgen_apply("selection_sel_function_inv", [fact("selection_sel_function")])
  @tactics.choose_then(h => {
    let (checked, body) = @bool.conj_pair(h)
    let same = @kernel.trans(@equal.sym(checked), fact("cminortyping_type_function"))
    let env = @simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))(same)
    let selected = @simp.rewrite_rule(@list.List([env]))(body)
    let commute = cminorgen_apply("selection_find_label_commut", [selected, restart])
    let lookup = @simp.rewrite_rule(@list.List([found]))(@bool.spec(lbl, commute))
    let hit = cminorgen_apply("selection_match_label_hit", [lookup])
    @tactics.choose_then(s => @tactics.choose_then(k => @tactics.choose_then(out => {
      let facts = @bool.conjuncts_rule(out).to_array()
      let matched = selection_control_frame(g, facts[1], facts[2])
      seq([rw([selection_control_output(result)]), selection_one_step(matched, 19, [facts[0]])])
    })(k))(s))(hit)
  })(@bool.conjunct1(fields))(g)
}

///|
fn selection_step_control(i : Int) -> @tactics.Tactic raise {
  match i {
    0 | 1 | 12 | 13 | 14 => selection_control_pop(i)
    8 | 10 | 11 | 18 => selection_control_enter(i)
    15 => selection_control_switch
    19 => selection_control_goto
    _ => raise Failure("selection: expected a structural step")
  }
}
