// CompCert v3.18, Selectionproof.v, sel_step_correct. Assignment,
// store and the two forms of conditional. See selection.mbt for the license.

///|
/// A statement evaluates its operands in the empty let environment.
fn selection_step_operand(
  g : @tactics.Goal,
  index : Int,
  witness : String,
  finish : (@kernel.Thm, @kernel.Thm) -> @tactics.Tactic raise,
) -> @tactics.Tactic raise {
  let result = selection_step_eval(g, "expr", index~)
  @tactics.x_choose_then(@common.tm("(\{witness} : Val)"))(h => {
    let (ev, less) = @bool.conj_pair(h)
    finish(ev, less)
  })(result)
}

///|
fn selection_frame_at(
  g : @tactics.Goal, matched : @kernel.Thm,
) -> @kernel.Thm raise {
  let ev = cminorgen_fact(g, "cminor_eval_expr")
  let sp = @basics.strip_comb(@kernel.concl(ev)).1.unsafe_nth(1)
  @bool.spec(sp, matched)
}

///|
fn selection_step_assignment(g : @tactics.Goal) -> @tactics.Tactic raise {
  let env = cminorgen_fact(g, "selection_env_lessdef")
  let mem = cminorgen_fact(g, "mem_extends")
  selection_step_operand(g, 0, "tv", (ev, less) => {
    let set = cminorgen_apply("selection_set_var_lessdef", [env, less])
    let written = @bool.spec(@common.tm("(id : Positive)"), set)
    let matched = selection_frame_at(g, selection_match_skip(g, written, mem))
    selection_one_step(matched, 3, [ev])
  })
}

///|
fn selection_step_store(g : @tactics.Goal) -> @tactics.Tactic raise {
  let fact = (name : String) => cminorgen_fact(g, name)
  let apply = cminorgen_apply
  selection_step_operand(g, 1, "taddr", (addr, ptr) =>
    selection_step_operand(g, 0, "tv", (ev, less) => {
      let store = apply("mem_storev_extends", [fact("mem_extends"), fact("mem_storev"), ptr, less])
      @tactics.choose_then(h => {
        let (write, mem) = @bool.conj_pair(h)
        let step = apply("selection_eval_store", [addr, ev, write])
        let matched = selection_frame_at(g, selection_match_skip(g, fact("selection_env_lessdef"), mem))
        seq([
          @tactics.disj1_tac, @tactics.exists_tac(@kernel.rand(@kernel.concl(matched))),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            seq([@tactics.match_mp_tac(thm("smallstep_plus_one")), @tactics.match_accept_tac(step)]),
            @tactics.accept_tac(matched),
          ])),
        ])
      })(store)
    }))
}

///|
/// With two translated branches the target evaluates the same boolean.
/// Choose the corresponding target statement before splitting on b.
fn selection_step_branch(g : @tactics.Goal, tr : @kernel.Thm) -> @tactics.Tactic raise {
  let fact = (name : String) => cminorgen_fact(g, name)
  let truth = fact("val_bool_of_val")
  let apply = cminorgen_apply
  let matched = (branch : @kernel.Thm) =>
    selection_frame_at(g, cminorgen_constructor("selection_match_states", 0, [
      fact("linkorder_program"), fact("selection_sel_function"), fact("cminortyping_type_function"),
      fact("selection_match_cont"), branch, fact("selection_env_lessdef"), fact("mem_extends"),
    ]))
  cminorgen_binds(2, tr, (xs, result) => selection_step_operand(g, 0, "tv", (ev, less) => {
    let test_value = apply("selection_bool_of_val_lessdef", [truth, less])
    let cond = apply("selection_eval_condexpr_of_expr", [ev, test_value])
    let step = cminorgen_constructor("cminorsel_step", 9, [cond])
    let eq = @simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))(result)
    let yes = matched(xs[0])
    let no = matched(xs[1])
    let stmt = (h : @kernel.Thm) => @kernel.rand(@equal.rhs(@kernel.concl(h)))
    let choice = @class.mk_cond(@kernel.rand(@kernel.concl(truth)), stmt(xs[0]), stmt(xs[1]))
    let target = @kernel.vsubst(@list.List([(choice, stmt(xs[0]))]), @kernel.rand(@kernel.concl(yes)))
    seq([
      rw([@equal.sym(eq)]), @tactics.disj1_tac, @tactics.exists_tac(target),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([@tactics.match_mp_tac(thm("smallstep_plus_one")), @tactics.match_accept_tac(step)]),
        seq([@class.cond_cases_tac, rw([yes, no])]),
      ])),
    ])
  }))
}

///|
/// The converted assignment takes one step. Its source branch may need
/// several silent steps to reach the two related skip states.
fn selection_step_converted(
  g : @tactics.Goal, converted : @kernel.Thm,
) -> @tactics.Tactic raise {
  let fact = (name : String) => cminorgen_fact(g, name)
  let apply = cminorgen_apply
  let tm = @common.tm
  let symbols = apply("selection_symbols_preserved", [fact("selection_match_prog")])
  let mem = fact("mem_extends")
  let typed = @simp.rewrite_rule(@list.List([thm("cminortyping_wt_state")]))(fact("cminortyping_wt_state"))
  @tactics.choose_then(h => {
    guard @bool.conjuncts_rule(h).to_array() is [fn_type, stmt_type, _, vars, defined] else {
      raise Failure("selection conditional typing")
    }
    // Both environments were returned by the same successful type check.
    let same = @bool.conjunct1(@simp.rewrite_rule(@list.List([
      thm("cminortyping_wt_function"), fact("cminortyping_type_function"), @ind_types.injectivity("res"),
    ]))(fn_type))
    let align = @simp.rewrite_rule(@list.List([@equal.sym(same), thm("cminortyping_wt_stmt")]))
    guard @bool.conjuncts_rule(align(stmt_type)).to_array() is [_, left, right] else {
      raise Failure("selection conditional branches")
    }
    let simulation = apply("selection_if_conversion_correct", [
      symbols, converted, defined, align(vars), left, right, fact("cminor_eval_expr"),
      fact("val_bool_of_val"), fact("selection_env_lessdef"), mem,
    ])
    let cont = @kernel.concl(fact("selection_match_cont"))
    let tf = @kernel.rand(@equal.rhs(@kernel.concl(fact("selection_sel_function"))))
    let result = @bool.specl(@list.List([@equal.lhand(cont), tf, @kernel.rand(cont)]), simulation)
    let n = tm("(n : Num)")
    let e1 = tm("(e1 : Cminor_env)")
    let e2 = tm("(e2 : Cminor_env)")
    @tactics.x_choose_then(n)(@tactics.x_choose_then(e1)(@tactics.x_choose_then(e2)(out => {
      guard @bool.conjuncts_rule(out).to_array() is [step, eventually, env] else {
        raise Failure("selection if-conversion result")
      }
      let matched = selection_frame_at(g, selection_match_skip(g, env, mem))
      let silent = @simp.rewrite_rule(@list.List([thm("selection_eventually")]))(eventually)
      let transfer = apply("smallstep_eventually_implies", [silent])
      seq([
        @tactics.disj2_tac, @tactics.disj2_tac,
        @tactics.exists_tac(@kernel.rand(@kernel.concl(step))), @tactics.exists_tac(n),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          @tactics.accept_tac(step),
          seq([
            @tactics.match_mp_tac(transfer), rw([]), @tactics.gen_tac,
            @tactics.disch_then(eq => @tactics.subst1_tac(eq)), @tactics.accept_tac(matched),
          ]),
        ])),
      ])
    })))(result)
  })(typed)
}

///|
fn selection_step_if(i : Int) -> @tactics.Tactic raise {
  let reduce = @simp.rewrite_rule(@list.List([thm("selection_sel_stmt"), @ind_types.injectivity("res")]))
  g => {
    let tr = reduce(cminorgen_fact(g, "selection_sel_stmt"))
    match i {
      3 => seq([rw([@equal.sym(tr)]), selection_step_assignment(g)])(g)
      4 => seq([rw([@equal.sym(tr)]), selection_step_store(g)])(g)
      9 => {
        // The translated statement matches on the result of if_conversion.
        let decision = @basics.strip_comb(@equal.lhs(@kernel.concl(tr))).1.unsafe_nth(0)
        @tactics.struct_cases_then(h => {
          let branch = @simp.rewrite_rule(@list.List([h, @ind_types.injectivity("res")]))(tr)
          // SOME(s) gives an assignment. NONE binds both translations.
          if @kernel.is_comb(@equal.rhs(@kernel.concl(h))) {
            seq([rw([@equal.sym(branch)]), selection_step_converted(g, h)])
          } else {
            selection_step_branch(g, branch)
          }
        })(@bool.ispec(decision, @ind_types.cases("option")))(g)
      }
      _ => raise Failure("unexpected Selection step")
    }
  }
}
