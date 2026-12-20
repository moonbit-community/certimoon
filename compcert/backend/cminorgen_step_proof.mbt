// CompCert v3.18, Cminorgenproof.v, simulation diagram.
// See cminorgen.mbt for the license.

///|
/// match_state_seq has already exposed the first statement on the
/// target side. The corresponding source step decreases this depth.
fn define_cminorgen_measure() -> Unit raise {
  let depth = (
    #|(cminorgen_seq_left_depth : (Csharpminor_stmt) -> Num)(Csharpminor_Sskip) == 0 &&
    #|cminorgen_seq_left_depth(Csharpminor_Sset(id, a)) == 0 &&
    #|cminorgen_seq_left_depth(Csharpminor_Sstore(chunk, a, b)) == 0 &&
    #|cminorgen_seq_left_depth(Csharpminor_Scall(dst, sg, a, args)) == 0 &&
    #|cminorgen_seq_left_depth(Csharpminor_Sbuiltin(dst, ef, args)) == 0 &&
    #|cminorgen_seq_left_depth(Csharpminor_Sseq(s1, s2)) == SUC(cminorgen_seq_left_depth(s1)) &&
    #|cminorgen_seq_left_depth(Csharpminor_Sifthenelse(a, s1, s2)) == 0 &&
    #|cminorgen_seq_left_depth(Csharpminor_Sloop(s)) == 0 &&
    #|cminorgen_seq_left_depth(Csharpminor_Sblock(s)) == 0 &&
    #|cminorgen_seq_left_depth(Csharpminor_Sexit(n)) == 0 &&
    #|cminorgen_seq_left_depth(Csharpminor_Sswitch(long, a, sl)) == 0 &&
    #|cminorgen_seq_left_depth(Csharpminor_Sreturn(ret)) == 0 &&
    #|cminorgen_seq_left_depth(Csharpminor_Slabel(lbl, s)) == 0 &&
    #|cminorgen_seq_left_depth(Csharpminor_Sgoto(lbl)) == 0
  )
  let recdef = @recursion.new_recursive_definition(thm("csharpminor_stmt_recursion"))
  record("cminorgen_seq_left_depth", recdef(@common.tm(depth)), "definition")
  def("cminorgen_measure", (
    #|cminorgen_measure(Csharpminor_State(func, s, k, e, le, m)) == cminorgen_seq_left_depth(s) &&
    #|cminorgen_measure(Csharpminor_Callstate(fd, args, k, m)) == 0 &&
    #|cminorgen_measure(Csharpminor_Returnstate(v, k, m)) == 0
  ))
  lemma("cminorgen_measure_seq", (
    #|∀ func : Csharpminor_function, ∀ s1 : Csharpminor_stmt, ∀ s2 : Csharpminor_stmt, ∀ k : Csharpminor_cont,
    #|∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem,
    #|cminorgen_measure(Csharpminor_State(func, s1, Csharpminor_Kseq(s2, k), e, le, m)) <
    #|cminorgen_measure(Csharpminor_State(func, Csharpminor_Sseq(s1, s2), k, e, le, m))
  ), rw([thm("cminorgen_measure"), thm("cminorgen_seq_left_depth"), @arith.thm("LT_SUC_LE"), @arith.thm("LE_REFL")]))
}

///|
let cminorgen_diagram : String = (
  #|∀ p : Csharpminor_program, ∀ tp : Cminor_program, cminorgen_match_prog(p, tp) →
  #| (∀ s1 : Csharpminor_state, ∀ t : List[Event], ∀ s2 : Csharpminor_state,
  #|  csharpminor_step(genv_globalenv(p), s1, t, s2) →
  #|  (∀ t1 : Cminor_state, cminorgen_match_states(genv_globalenv(p), s1, t1) →
  #|    (∃ t2 : Cminor_state, smallstep_plus(cminor_step, genv_globalenv(tp), t1, t, t2) &&
  #|      cminorgen_match_states(genv_globalenv(p), s2, t2)) ||
  #|    cminorgen_measure(s2) < cminorgen_measure(s1) && t == e0 && cminorgen_match_states(genv_globalenv(p), s2, t1)))
)

///|
fn cminorgen_invert(name : String, rules : Array[@kernel.Thm]) -> @tactics.Tactic {
  @tactics.first_x_assum(h => {
    let (head, _) = @basics.strip_comb(@kernel.concl(h))
    guard head is Const(id, _) && name == id else { raise Failure("expected " + name) }
    let cases = @simp.once_rewrite_rule(@list.List([thm(name + "_cases")]))(h)
    seq([@tactics.mp_tac(cases), rw(rules), @tactics.strip_tac, subst_vars()])
  })
}

///|
fn cminorgen_step_cases() -> @tactics.Tactic raise {
  seq([
    @tactics.repeat_tac(@tactics.strip_tac),
    cminorgen_invert("csharpminor_step", []),
    cminorgen_invert("cminorgen_match_states", [
      @ind_types.distinctness("csharpminor_state"), @ind_types.injectivity("csharpminor_state"),
      @ind_types.distinctness("csharpminor_stmt"), @ind_types.injectivity("csharpminor_stmt"),
    ]),
  ])
}

///|
/// Use the head of a premise (or the left side of its equation) to
/// identify it after inversion, independently of generated binder names.
fn cminorgen_fact(g : @tactics.Goal, name : String, index? : Int = 0) -> @kernel.Thm raise {
  let mut i = index
  for (_, h) in g.0 {
    let t = @kernel.concl(h)
    let lhs = @kernel.dest_eq(t).0 catch { _ => t }
    let (head, _) = @basics.strip_comb(lhs)
    if head is Const(id, _) && name == id {
      if i == 0 { return h }
      i -= 1
    }
  }
  raise Failure("missing premise " + name)
}

///|
fn cminorgen_join(facts : Array[@kernel.Thm]) -> @kernel.Thm raise {
  let mut joined = facts[facts.length() - 1]
  for i = facts.length() - 2; i >= 0; i = i - 1 {
    joined = @bool.conj(facts[i], joined)
  }
  joined
}

///|
fn cminorgen_constructor(name : String, index : Int, facts : Array[@kernel.Thm]) -> @kernel.Thm raise {
  let rule = @bool.conjuncts_rule(thm(name + "_rules")).to_array()[index]
  if facts.is_empty() { rule } else { @drule.match_mp(rule)(cminorgen_join(facts)) }
}

///|
fn cminorgen_running(
  body : @kernel.Thm, tr : @kernel.Thm, mem : @kernel.Thm,
  stack : @kernel.Thm, cont : @kernel.Thm,
) -> @kernel.Thm raise {
  cminorgen_constructor("cminorgen_match_states", 0, [body, tr, mem, stack, cont])
}

///|
fn cminorgen_one_step(
  matched : @kernel.Thm, rule : Int, premises : Array[@kernel.Thm],
) -> @tactics.Tactic raise {
  let step = cminorgen_constructor("cminor_step", rule, premises)
  seq([
    @tactics.disj1_tac, @tactics.exists_tac(@kernel.rand(@kernel.concl(matched))),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([@tactics.match_mp_tac(thm("smallstep_plus_one")), @tactics.match_accept_tac(step)]),
      @tactics.accept_tac(matched),
    ])),
  ])
}

///|
fn cminorgen_should_stutter(g : @tactics.Goal) -> @tactics.Goalstate raise {
  let facts = ["cminorgen_transl_funbody", "cminorgen_transl_stmt", "mem_inject",
    "cminorgen_match_callstack", "cminorgen_match_cont"].map(name => cminorgen_fact(g, name))
  let matched = cminorgen_constructor("cminorgen_match_states", 0, facts)
  seq([@tactics.disj2_tac, rw([thm("cminorgen_measure_seq"), thm("e0"), matched])])(g)
}

///|
fn cminorgen_translation(
  tr : @kernel.Thm, n : Int,
  finish : (Array[@kernel.Thm], @kernel.Thm) -> @tactics.Tactic raise,
) -> @tactics.Tactic raise {
  let start = @simp.rewrite_rule(@list.List([thm("cminorgen_transl_stmt")]))(tr)
  let h = @equal.conv_rule(@equal.depth_conv(@ind_types.match_conv), start)
  cminorgen_binds(n, h, (xs, res) => {
    let eq = @equal.sym(@simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))(res))
    seq([rw([eq]), finish(xs, eq)])
  })
}

///|
fn cminorgen_structural_step(rule : Int) -> @tactics.Tactic {
  g => {
    let fact = (s : String) => cminorgen_fact(g, s)
    let tr = fact("cminorgen_transl_stmt")
    let body = fact("cminorgen_transl_funbody")
    let mem = fact("mem_inject")
    let stack = fact("cminorgen_match_callstack")
    let cont = fact("cminorgen_match_cont")
    let count = if rule == 8 { 2 } else if rule == 19 { 0 } else { 1 }
    cminorgen_translation(tr, count, (xs, eq) => {
      if rule == 19 {
        let found = cminorgen_apply("cminorgen_transl_find_label_body", [body, cont, fact("csharpminor_find_label")])
        return @tactics.choose_then(s => @tactics.choose_then(k => @tactics.choose_then(h => {
          let f = @bool.conjuncts_rule(h).to_array()
          cminorgen_one_step(cminorgen_running(body, f[1], mem, stack, f[2]), rule, [f[0]])
        })(k))(s))(found)
      }
      let mk = match rule {
        8 => cminorgen_constructor("cminorgen_match_cont", 1, [xs[1], cont])
        10 => cminorgen_constructor("cminorgen_match_cont", 1, [@simp.rewrite_rule(@list.List([eq]))(tr), cont])
        11 => cminorgen_constructor("cminorgen_match_cont", 3, [cont])
        _ => cont
      }
      cminorgen_one_step(cminorgen_running(body, xs[0], mem, stack, mk), rule, [])
    })(g)
  }
}

///|
fn cminorgen_skip(cont : @kernel.Thm) -> @kernel.Thm raise {
  let args = @basics.strip_comb(@kernel.concl(cont)).1
  let skip = @tactics.prove(@common.tm(cminorgen_label_args +
    "cminorgen_transl_stmt(ce, xe, Csharpminor_Sskip) == OK(Cminor_Sskip)"), rw([thm("cminorgen_transl_stmt")]))
  @bool.specl(@list.List([args.unsafe_nth(2), args.unsafe_nth(3)]), skip)
}

///|
fn cminorgen_context_of(g : @tactics.Goal) -> @kernel.Thm raise {
  cminorgen_apply("cminorgen_expr_context_intro",
    ["cminorgen_match_prog", "mem_inject", "cminorgen_match_callstack"].map(s => cminorgen_fact(g, s)))
}

///|
fn cminorgen_evaluate(
  g : @tactics.Goal, tr : @kernel.Thm, finish : (@kernel.Thm, @kernel.Thm) -> @tactics.Tactic raise,
  index? : Int = 0, args? : Bool = false,
) -> @tactics.Tactic raise {
  let kind = if args { "exprlist" } else { "expr" }
  let src = cminorgen_fact(g, "csharpminor_eval_" + kind, index~)
  let ih = cminorgen_apply("cminorgen_transl_" + kind + "_correct", [src])
  cminorgen_eval_injected(ih, cminorgen_context_of(g), tr, finish)
}

///|
fn cminorgen_assignment(g : @tactics.Goal) -> @tactics.Goalstate raise {
  let fact = (s : String) => cminorgen_fact(g, s)
  let cont = fact("cminorgen_match_cont")
  let tr = fact("cminorgen_transl_stmt")
  cminorgen_translation(tr, 1, (xs, _) => cminorgen_evaluate(g, xs[0], (ev, inj) => {
    let set = cminorgen_apply("cminorgen_match_callstack_set_temp", [inj, fact("cminorgen_match_callstack")])
    let stack = @bool.spec(@common.tm("(id : Positive)"), set)
    let matched = cminorgen_running(fact("cminorgen_transl_funbody"), cminorgen_skip(cont), fact("mem_inject"), stack, cont)
    cminorgen_one_step(matched, 3, [ev])
  }))(g)
}

///|
fn cminorgen_store(g : @tactics.Goal) -> @tactics.Goalstate raise {
  let fact = (s : String) => cminorgen_fact(g, s)
  let cont = fact("cminorgen_match_cont")
  let write = fact("mem_storev")
  cminorgen_translation(fact("cminorgen_transl_stmt"), 2, (xs, _) =>
    cminorgen_evaluate(g, xs[0], index=1, (addr, ptr) =>
      cminorgen_evaluate(g, xs[1], (ev, inj) => {
        let store = cminorgen_apply("mem_storev_mapped_inject", [fact("mem_inject"), write, ptr, inj])
        @tactics.choose_then(result => {
          let (dst, mem) = @bool.conj_pair(result)
          let stack = cminorgen_apply("cminorgen_match_callstack_storev", [write, dst, fact("cminorgen_match_callstack")])
          let matched = cminorgen_running(fact("cminorgen_transl_funbody"), cminorgen_skip(cont), mem, stack, cont)
          cminorgen_one_step(matched, 4, [addr, ev, dst])
        })(store)
      })))(g)
}

///|
fn cminorgen_conditional(g : @tactics.Goal) -> @tactics.Goalstate raise {
  let fact = (s : String) => cminorgen_fact(g, s)
  let choose = @tactics.prove(@common.tm(cminorgen_label_args + (
    #|∀ s1 : Csharpminor_stmt, ∀ s2 : Csharpminor_stmt, ∀ t1 : Cminor_stmt, ∀ t2 : Cminor_stmt, ∀ b : Bool,
    #|cminorgen_transl_stmt(ce, xe, s1) == OK(t1) && cminorgen_transl_stmt(ce, xe, s2) == OK(t2) →
    #|cminorgen_transl_stmt(ce, xe, if b { s1 } else { s2 }) == OK(if b { t1 } else { t2 })
  )), seq([
    @tactics.repeat_tac(@tactics.strip_tac), @class.cond_cases_tac, @simp.asm_rewrite_tac(@list.List([])),
  ]))
  cminorgen_translation(fact("cminorgen_transl_stmt"), 3, (xs, _) =>
    cminorgen_evaluate(g, xs[0], (ev, inj) => {
      let bool_val = cminorgen_apply("cminorgen_bool_of_val_inject", [fact("val_bool_of_val"), inj])
      let tr = @bool.spec(@kernel.rand(@kernel.concl(bool_val)), @drule.match_mp(choose)(@bool.conj(xs[1], xs[2])))
      let matched = cminorgen_running(fact("cminorgen_transl_funbody"), tr, fact("mem_inject"),
        fact("cminorgen_match_callstack"), fact("cminorgen_match_cont"))
      cminorgen_one_step(matched, 9, [ev, bool_val])
    }))(g)
}

///|
fn cminorgen_return_state(mem : @kernel.Thm, stack : @kernel.Thm, cont : @kernel.Thm, inj : @kernel.Thm) -> @kernel.Thm raise {
  cminorgen_constructor("cminorgen_match_states", 3, [mem, stack, cont, inj])
}

///|
fn cminorgen_undef(mem : @kernel.Thm) -> @kernel.Thm raise {
  let inj = @basics.strip_comb(@kernel.concl(mem)).1.unsafe_nth(0)
  @bool.specl(@list.List([inj, @common.tm("Vundef")]), thm("val_inject_undef_l"))
}

///|
fn cminorgen_release(g : @tactics.Goal, finish : (@kernel.Thm, @kernel.Thm, @kernel.Thm) -> @tactics.Tactic raise) -> @tactics.Tactic raise {
  let free = cminorgen_apply("cminorgen_match_callstack_freelist",
    ["mem_inject", "mem_free_list", "cminorgen_match_callstack"].map(s => cminorgen_fact(g, s)))
  @tactics.choose_then(h => {
    let facts = @bool.conjuncts_rule(h).to_array()
    finish(facts[0], facts[1], facts[2])
  })(free)
}

///|
fn cminorgen_return(value : Bool) -> @tactics.Tactic {
  g => {
    let cont = cminorgen_apply("cminorgen_match_call_cont", [cminorgen_fact(g, "cminorgen_match_cont")])
    cminorgen_translation(cminorgen_fact(g, "cminorgen_transl_stmt"), if value { 1 } else { 0 }, (xs, _) =>
      cminorgen_release(g, (free, stack, mem) => {
        if value {
          cminorgen_evaluate(g, xs[0], (ev, inj) =>
            cminorgen_one_step(cminorgen_return_state(mem, stack, cont, inj), 17, [ev, free]))
        } else {
          cminorgen_one_step(cminorgen_return_state(mem, stack, cont, cminorgen_undef(mem)), 16, [free])
        }
      }))(g)
  }
}

///|
fn cminorgen_target(g : @tactics.Goal) -> (@kernel.Term, Array[@kernel.Term]) raise {
  let (_, body) = @basics.dest_exists(@basics.dest_disj(g.1).0)
  let args = @basics.strip_comb(@basics.dest_conj(body).0).1
  (args.unsafe_nth(1), @basics.strip_comb(args.unsafe_nth(2)).1.to_array())
}

///|
fn cminorgen_skip_call(g : @tactics.Goal) -> @tactics.Goalstate raise {
  let (ge, state) = cminorgen_target(g)
  let fact = (s : String) => cminorgen_fact(g, s)
  let call = cminorgen_apply("cminorgen_match_is_call_cont", [fact("cminorgen_match_cont"), fact("csharpminor_is_call_cont")])
  let path = @bool.specl(@list.List([ge, state[0], state[3], state[4], state[5]]), call)
  cminorgen_translation(fact("cminorgen_transl_stmt"), 0, (_, _) =>
    @tactics.choose_then(k => {
      let h = @bool.conjuncts_rule(k).to_array()
      cminorgen_release(g, (free, stack, mem) => {
        let matched = cminorgen_return_state(mem, stack, h[2], cminorgen_undef(mem))
        let target = @kernel.rand(@kernel.concl(matched))
        let skip = cminorgen_constructor("cminor_step", 2, [h[1], free])
        let silent = @common.tm("(NIL : List[Event])")
        let run = @bool.specl(@list.List([silent, target, silent]), cminorgen_apply("smallstep_plus_right", [h[0]]))
        seq([
          @tactics.disj1_tac, @tactics.exists_tac(target), rw([matched]),
          @tactics.thenl(cminorgen_premises(run), @list.List([
            @tactics.match_accept_tac(skip), rw([thm("e0"), thm("eapp"), @lists.thm("APPEND")]),
          ])),
        ])
      })
    })(path))(g)
}

///|
fn prove_cminorgen_step() -> Unit raise {
  // Inversion of match_states splits the sequence step into two cases.
  // The second one is the only source transition that may stutter.
  lemma("cminorgen_transl_step_correct", cminorgen_diagram,
    @tactics.thenl(cminorgen_step_cases(), @list.List([
      stage("skip sequence", cminorgen_pop_step("skip_seq", false)),
      stage("skip block", cminorgen_pop_step("skip_block", false)),
      stage("implicit return", cminorgen_skip_call),
      stage("assignment", cminorgen_assignment),
      stage("store", cminorgen_store),
      stage("call", cminorgen_call),
      stage("builtin", cminorgen_external_step(true)),
      stage("sequence", cminorgen_structural_step(8)),
      stage("exposed sequence", cminorgen_should_stutter),
      stage("conditional", cminorgen_conditional),
      stage("loop", cminorgen_structural_step(10)),
      stage("block", cminorgen_structural_step(11)),
      stage("exit sequence", cminorgen_pop_step("exit_seq", true)),
      stage("exit block zero", cminorgen_pop_step("exit_block_zero", false)),
      stage("exit block successor", cminorgen_pop_step("exit_block_succ", true)),
      stage("switch", cminorgen_switch_step),
      stage("return without value", cminorgen_return(false)),
      stage("return value", cminorgen_return(true)),
      stage("label", cminorgen_structural_step(18)),
      stage("goto", cminorgen_structural_step(19)),
      stage("internal function", cminorgen_internal),
      stage("external function", cminorgen_external_step(false)),
      stage("return to caller", cminorgen_restore()),
    ])))
}
