// CompCert v3.18, Selectionproof.v, call, tail call, builtin and external
// function cases of sel_step_correct. See selection.mbt for the license.

///|
/// Both an explicit Sbuiltin and a call compiled to Sbuiltin use the
/// same simulation of the builtin, including its trace. Only the latter
/// leaves the source at a Returnstate waiting to resume the caller.
fn selection_call_builtin(inlined : Bool) -> @tactics.Tactic {
  g => {
    let fact = (s : String) => cminorgen_fact(g, s)
    let symbols = cminorgen_apply("selection_senv_preserved", [fact("selection_match_prog")])
    let run = cminorgen_apply("selection_sel_builtin_correct", [
      symbols, fact("cminor_eval_exprlist"), fact("external_call"),
      fact("selection_env_lessdef"), fact("mem_extends"),
    ])
    let (_, state) = cminorgen_target(g)
    let args = @basics.strip_comb(state[1]).1.to_array()
    let step = @bool.specl(@list.List([args[0], args[1], args[2], state[0], state[2]]), run)
    @tactics.choose_then(env => @tactics.choose_then(post => {
      let (plus, effects) = @bool.conj_pair(post)
      let (related, mem) = @bool.conj_pair(effects)
      let matched = if inlined {
        let v = @basics.strip_comb(@kernel.concl(fact("external_call"))).1.unsafe_nth(5)
        let same = cminorgen_apply("lessdef_same", [@kernel.refl(v)])
        cminorgen_constructor("selection_match_states", 4, [
          fact("linkorder_program"), fact("selection_sel_function"),
          fact("cminortyping_type_function"), fact("selection_match_cont"), same, related, mem,
        ])
      } else {
        selection_match_skip(g, related, mem)
      }
      seq([
        @tactics.disj1_tac, @tactics.exists_tac(@kernel.rand(@kernel.concl(plus))),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          @tactics.accept_tac(plus), @tactics.match_accept_tac(matched),
        ])),
      ])
    })(env))(step)(g)
  }
}

///|
fn selection_call_external(g : @tactics.Goal) -> @tactics.Goalstate raise {
  let fact = (s : String) => cminorgen_fact(g, s)
  let translated = @simp.rewrite_rule(@list.List([
    thm("selection_match_fundef"), thm("selection_sel_fundef"),
    thm("transf_partial_fundef"), @ind_types.injectivity("res"),
  ]))(fact("selection_match_fundef"))
  let senv = cminorgen_apply("selection_senv_preserved", [fact("selection_match_prog")])
  let call = cminorgen_apply("external_call_mem_extends", [
    fact("external_call"), fact("mem_extends"), fact("val_lessdef_list"),
  ])
  @tactics.choose_then(h => seq([
    @tactics.subst1_tac(@equal.sym(@bool.conjunct2(h))),
    @tactics.choose_then(value => @tactics.choose_then(result => {
      let post = @bool.conjuncts_rule(result).to_array()
      let external = cminorgen_apply("external_call_symbols_preserved", [senv, post[0]])
      let matched = cminorgen_constructor("selection_match_states", 2, [
        fact("selection_match_call_cont"), post[1], post[2],
      ])
      selection_one_step(matched, 21, [external])
    })(value))(call),
  ]))(translated)(g)
}

///|
/// The callee may have been selected in a different compilation unit.
/// Save the current frame on a call, or free it and resume its caller
/// on a tail call.
fn selection_call_run(g : @tactics.Goal, tail : Bool, target : @kernel.Thm) -> @tactics.Tactic raise {
  let fact = (s : String) => cminorgen_fact(g, s)
  let lookup = cminorgen_apply("selection_functions_translated", [
    fact("selection_match_prog"), fact("genv_find_funct"),
  ])
  let fn_tr = fact("selection_sel_function")
  let cont = fact("selection_match_cont")
  let mem = fact("mem_extends")
  @tactics.choose_then(unit => @tactics.choose_then(functions => {
    let (found, info) = @bool.conj_pair(functions)
    let (related, linked) = @bool.conj_pair(info)
    let sg = cminorgen_apply("selection_match_fundef_sig", [related])
    @tactics.choose_then(evaluated => {
      let (args, less) = @bool.conj_pair(evaluated)
      let enter = (call : @kernel.Thm, memory : @kernel.Thm) =>
        cminorgen_constructor("selection_match_states", 1, [linked, related, call, less, memory])
      let premises = [target, args, found, sg]
      if tail {
        let caller = cminorgen_apply("selection_call_cont_commut", [cont])
        let size = cminorgen_apply("selection_stackspace_function_translated", [fn_tr])
        let released = cminorgen_apply("mem_free_parallel_extends", [mem, fact("mem_free")])
        @tactics.choose_then(h => {
          let (freed, post) = @bool.conj_pair(h)
          let target_free = @simp.rewrite_rule(@list.List([@equal.sym(size)]))(freed)
          selection_one_step(enter(caller, post), 6, premises + [target_free])
        })(released)
      } else {
        let (_, state) = cminorgen_target(g)
        let dst = @basics.strip_comb(state[1]).1.unsafe_nth(0)
        let saved = cminorgen_constructor("selection_match_call_cont", 1, [
          fact("linkorder_program"), fn_tr, fact("cminortyping_type_function"),
          cont, fact("selection_env_lessdef"),
        ])
        let caller = @bool.specl(@list.List([dst, state[3]]), saved)
        selection_one_step(enter(caller, mem), 5, premises)
      }
    })(selection_step_eval(g, "exprlist"))
  })(unit))(lookup)
}

///|
/// A successful function lookup forces the function value to be a
/// pointer. The less-defined relation therefore gives equality.
fn selection_call_indirect(tail : Bool) -> @tactics.Tactic {
  g => {
    let pointer = cminorgen_apply("genv_find_funct_inv", [cminorgen_fact(g, "genv_find_funct")])
    @tactics.choose_then(h => {
      let (eval, less) = @bool.conj_pair(h)
      @tactics.choose_then(ptr => {
        let equal = @simp.rewrite_rule(@list.List([
          ptr, thm("val_lessdef_cases"), @ind_types.distinctness("val"),
        ]))(less)
        let same = @kernel.trans(equal, @equal.sym(ptr))
        let value = @simp.rewrite_rule(@list.List([same]))(eval)
        let target = cminorgen_constructor("cminorsel_eval_expr_or_symbol", 0, [value])
        selection_call_run(g, tail, target)
      })(pointer)
    })(selection_step_eval(g, "expr"))(g)
  }
}

///|
fn selection_call_direct(tail : Bool, address : @kernel.Thm) -> @tactics.Tactic raise {
  @tactics.choose_then(h => g => {
    let (symbol, ptr) = @bool.conj_pair(h)
    let preserved = cminorgen_apply("selection_symbols_preserved", [cminorgen_fact(g, "selection_match_prog")])
    let found = @simp.rewrite_rule(@list.List([@equal.gsym(preserved)]))(symbol)
    let (_, state) = cminorgen_target(g)
    let params = @list.List([state[3], state[4], state[5], @common.tm("(NIL : Cminorsel_letenv)")])
    let rule = cminorgen_constructor("cminorsel_eval_expr_or_symbol", 1, [found])
    let target = @simp.rewrite_rule(@list.List([@equal.sym(ptr)]))(@bool.specl(params, rule))
    selection_call_run(g, tail, target)(g)
  })(address)
}

///|
/// Entering a builtin is silent on the source side and requires no
/// target step. The source measure decreases from one to zero.
fn selection_call_inline(external : @kernel.Thm) -> @tactics.Tactic {
  g => {
    let fact = (s : String) => cminorgen_fact(g, s)
    let matched = cminorgen_constructor("selection_match_states", 3, [
      fact("linkorder_program"), fact("selection_sel_function"),
      fact("cminortyping_type_function"), fact("selection_match_cont"),
      fact("cminor_eval_exprlist"), fact("selection_env_lessdef"), fact("mem_extends"),
    ])
    seq([
      @tactics.disj2_tac, @tactics.disj1_tac, rw([external, thm("selection_measure"), thm("e0")]),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        @tactics.conv_tac(@calc_num.num_reduce_conv), @tactics.match_accept_tac(matched),
      ])),
    ])(g)
  }
}

///|
fn selection_call_classify(tail : Bool) -> @tactics.Tactic {
  g => {
    let correct = cminorgen_apply("selection_classify_call_correct", [
      "linkorder_program", "cminor_eval_expr", "genv_find_funct",
    ].map(s => cminorgen_fact(g, s)))
    let kind = @basics.strip_comb(@kernel.concl(correct)).1.unsafe_nth(0)
    let emit = thm(if tail { "selection_sel_tailcall" } else { "selection_sel_call" })
    @tactics.struct_cases_then(eq => {
      let evidence = @simp.rewrite_rule(@list.List([eq]))(correct)
      let action = match @basics.strip_comb(@equal.rhs(@kernel.concl(eq))).0 {
        Const("Selection_Call_imm", _) => selection_call_direct(tail, evidence)
        Const("Selection_Call_builtin", _) if !tail => selection_call_inline(evidence)
        _ => selection_call_indirect(tail)
      }
      seq([rw([emit, eq]), action])
    })(@bool.ispec(kind, @ind_types.cases("selection_call_kind")))(g)
  }
}

///|
fn selection_step_call(i : Int) -> @tactics.Tactic raise {
  if i == 21 { return selection_call_external }
  if i == 22 { return selection_call_builtin(true) }
  let unfold : @tactics.Tactic = g => {
    let eq = @simp.rewrite_rule(@list.List([thm("selection_sel_stmt"), @ind_types.injectivity("res")]))(
      cminorgen_fact(g, "selection_sel_stmt"))
    @tactics.subst1_tac(@equal.sym(eq))(g)
  }
  let action = match i {
    5 | 6 => selection_call_classify(i == 6)
    7 => selection_call_builtin(false)
    _ => raise Failure("expected call step")
  }
  seq([unfold, action])
}
