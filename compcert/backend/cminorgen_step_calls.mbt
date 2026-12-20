// CompCert v3.18, Cminorgenproof.v, calls and returning to the
// caller. See cminorgen.mbt for the license.

///|
fn cminorgen_push_cont(body : @kernel.Thm, cont : @kernel.Thm, stack : @kernel.Thm) -> @kernel.Thm raise {
  let frame = @basics.strip_comb(@kernel.concl(stack)).1.unsafe_nth(4)
  let fr = @basics.strip_comb(@basics.strip_comb(frame).1.unsafe_nth(0)).1.to_array()
  let k = @basics.strip_comb(@kernel.concl(cont)).1.to_array()
  let args = @basics.strip_comb(@kernel.dest_eq(@kernel.concl(body)).0).1.to_array()
  let optid = @common.tm("(optid : Option[Positive])")
  let push = cminorgen_constructor("cminorgen_match_cont", 5, [])
  let inst = @bool.specl(@list.List([args[2], args[1], k[0], k[1], k[3], k[4]] + fr + [optid, k[2]]), push)
  @bool.mp(inst, @bool.conj(body, cont))
}

///|
fn cminorgen_call(g : @tactics.Goal) -> @tactics.Goalstate raise {
  let fact = (s : String) => cminorgen_fact(g, s)
  let body = fact("cminorgen_transl_funbody")
  let stack = fact("cminorgen_match_callstack")
  let lookup = fact("genv_find_funct")
  let callee = cminorgen_apply("cminorgen_functions_translated", [fact("cminorgen_match_prog"), lookup])
  let globals = cminorgen_apply("cminorgen_match_callstack_match_globalenvs", [stack])
  let cont = cminorgen_push_cont(body, fact("cminorgen_match_cont"), stack)
  let k = @basics.strip_comb(@kernel.concl(cont)).1.unsafe_nth(0)
  let is_call = @tactics.prove(@kernel.mk_comb(@common.tm("csharpminor_is_call_cont"), k), seq([
    rw([thm("csharpminor_is_call_cont")]), @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv)), rw([]),
  ]))
  cminorgen_translation(fact("cminorgen_transl_stmt"), 2, (xs, _) =>
    cminorgen_evaluate(g, xs[0], (ev, ptr) => @tactics.choose_then(gl => {
      let same = cminorgen_apply("cminorgen_val_inject_function_pointer", [lookup, gl, ptr])
      let fn_eval = @simp.rewrite_rule(@list.List([same]))(ev)
      @tactics.choose_then(found => {
        let (find, tr) = @bool.conj_pair(found)
        let sig_eq = cminorgen_apply("cminorgen_sig_preserved", [tr])
        cminorgen_evaluate(g, xs[1], args=true, (args, inj) => {
          let call = cminorgen_constructor("cminorgen_match_states", 2, [tr, fact("mem_inject"), stack, cont, is_call, inj])
          cminorgen_one_step(call, 5, [fn_eval, args, find, sig_eq])
        })
      })(callee)
    })(globals)))(g)
}

///|
fn cminorgen_set_result(dst : @kernel.Term, inj : @kernel.Thm, stack : @kernel.Thm) -> @kernel.Thm raise {
  let set = @bool.spec(dst, thm("cminorgen_match_callstack_set_optvar"))
  @drule.match_mp(@drule.match_mp(set)(inj))(stack)
}

///|
fn cminorgen_restore() -> @tactics.Tactic raise {
  seq([
    cminorgen_invert("cminorgen_match_cont", [
      @ind_types.distinctness("csharpminor_cont"), @ind_types.injectivity("csharpminor_cont"),
      @ind_types.distinctness("list"),
    ]),
    g => {
      let fact = (s : String) => cminorgen_fact(g, s)
      let cont = fact("cminorgen_match_cont")
      let (_, state) = cminorgen_target(g)
      let dst = @basics.strip_comb(state[1]).1.unsafe_nth(0)
      let stack = cminorgen_set_result(dst, fact("val_inject"), fact("cminorgen_match_callstack"))
      let matched = cminorgen_running(fact("cminorgen_transl_funbody"), cminorgen_skip(cont), fact("mem_inject"), stack, cont)
      cminorgen_one_step(matched, 22, [])(g)
    },
  ])
}

///|
fn cminorgen_external_step(builtin : Bool) -> @tactics.Tactic {
  g => {
    let fact = (s : String) => cminorgen_fact(g, s)
    let cont = fact("cminorgen_match_cont")
    fn call(inj : @kernel.Thm, evals : Array[@kernel.Thm]) -> @tactics.Tactic raise {
      let post = cminorgen_apply("cminorgen_external_call", [
        fact("cminorgen_match_prog"), fact("cminorgen_match_callstack"), fact("mem_inject"), fact("external_call"), inj,
      ])
      @tactics.choose_then(f => @tactics.choose_then(v => @tactics.choose_then(h => {
        let facts = @bool.conjuncts_rule(h).to_array()
        if builtin {
          let stack = cminorgen_set_result(@common.tm("(optid : Option[Positive])"), facts[1], facts[3])
          let matched = cminorgen_running(fact("cminorgen_transl_funbody"), cminorgen_skip(cont), facts[2], stack, cont)
          cminorgen_one_step(matched, 7, evals + [facts[0]])
        } else {
          let result = cminorgen_return_state(facts[2], facts[3], cont, facts[1])
          cminorgen_one_step(result, 21, [facts[0]])
        }
      })(v))(f))(post)
    }
    if builtin {
      cminorgen_translation(fact("cminorgen_transl_stmt"), 1, (xs, _) =>
        cminorgen_evaluate(g, xs[0], args=true, (ev, inj) => call(inj, [ev])))(g)
    } else {
      let eq = @simp.rewrite_rule(@list.List([
        thm("cminorgen_transl_fundef"), thm("transf_partial_fundef"), @ind_types.injectivity("res"),
      ]))(fact("cminorgen_transl_fundef"))
      seq([rw([@equal.sym(eq)]), call(fact("val_inject_list"), [])])(g)
    }
  }
}

///|
/// A call continuation saves the caller's environment in its frame.
/// Its current compilation environment can be replaced on entry.
fn prove_cminorgen_entry_cont() -> Unit raise {
  let rules = @bool.conjuncts_rule(thm("cminorgen_match_cont_rules")).to_array()
  lemma("cminorgen_entry_cont", (
    #|∀ k : Csharpminor_cont, ∀ tk : Cminor_cont, ∀ ce : Cminorgen_compilenv, ∀ cs : Cminorgen_callstack,
    #|cminorgen_match_cont(k, tk, ce, NIL, cs) → csharpminor_is_call_cont(k) →
    #| (∀ ce' : Cminorgen_compilenv, cminorgen_match_cont(k, tk, ce', NIL, cs))
  ), seq([
    @tactics.repeat_tac(@tactics.gen_tac), @tactics.disch_tac,
    cminorgen_invert("cminorgen_match_cont", [@ind_types.distinctness("list")]),
    rw([thm("csharpminor_is_call_cont")]), @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv)),
    rw([rules[0]]), @tactics.repeat_tac(@tactics.strip_tac), op_meson([rules[5]]),
  ]))
}

///|
fn prove_cminorgen_transl_function_inv() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ok = @ind_types.injectivity("res")
  let fields = ["stackspace", "params", "vars", "body"].map(name => thm("cminor_fn_" + name))
  lemma("cminorgen_transl_function_inv", (
    #|∀ func : Csharpminor_function, ∀ tf : Cminor_function, cminorgen_transl_function(func) == OK(tf) →
    #| (∃ ce : Cminorgen_compilenv, cminorgen_build_compilenv(func) == (ce, cminor_fn_stackspace(tf)) &&
    #|   cminor_fn_stackspace(tf) <= two_power_nat(64) - int_of_num(1) &&
    #|   cminorgen_transl_funbody(ce, cminor_fn_stackspace(tf), func) == OK(tf) &&
    #|   cminorgen_transl_stmt(ce, NIL, csharpminor_fn_body(func)) == OK(cminor_fn_body(tf)) &&
    #|   cminor_fn_params(tf) == csharpminor_fn_params(func) && cminor_fn_vars(tf) == csharpminor_fn_temps(func))
  ), seq([
    gens, rw([thm("cminorgen_transl_function")]), @class.cond_cases_tac, rw([@ind_types.distinctness("res")]),
    @tactics.disch_then(h => {
      let body = @simp.rewrite_rule(@list.List([thm("cminorgen_transl_funbody")]))(h)
      cminorgen_binds(1, body, (xs, res) => {
        let eq = @equal.sym(@simp.rewrite_rule(@list.List([ok]))(res))
        let compiled = @simp.rewrite_rule(@list.List([eq]))(h)
        seq([
          @tactics.exists_tac(@common.tm("FST(cminorgen_build_compilenv((func : Csharpminor_function)))")),
          @simp.asm_rewrite_tac(@list.List(fields + [eq, xs[0], compiled, @pair.thm("PAIR")])),
        ])
      })
    }),
  ]))
}

///|
fn cminorgen_internal(g : @tactics.Goal) -> @tactics.Goalstate raise {
  let fact = (s : String) => cminorgen_fact(g, s)
  let cont = cminorgen_apply("cminorgen_entry_cont", [fact("cminorgen_match_cont"), fact("csharpminor_is_call_cont")])
  let mem = fact("mem_inject")
  let tr = @simp.rewrite_rule(@list.List([thm("cminorgen_transl_fundef"), thm("transf_partial_fundef")]))(
    fact("cminorgen_transl_fundef"))
  let args = fact("val_inject_list")
  let typed = cminorgen_apply("has_argtype_list_inject", [fact("val_has_argtype_list"), args])
  cminorgen_binds(1, tr, (xs, res) => {
    let eq = @equal.sym(@simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))(res))
    let sig_eq = cminorgen_apply("cminorgen_sig_preserved_function", [xs[0]])
    let tf = @kernel.rand(@kernel.rand(@kernel.concl(xs[0])))
    let size = @kernel.mk_comb(@common.tm("cminor_fn_stackspace"), tf)
    let slot = @basics.list_mk_comb(@common.tm("mem_alloc"), @list.List([
      @kernel.rand(@kernel.concl(mem)), @common.tm("int_of_num(0)"), size,
    ]))
    let alloc = @equal.sym(@bool.ispec(slot, @pair.thm("PAIR")))
    @tactics.choose_then(layout => {
      let fields = @bool.conjuncts_rule(layout).to_array()
      let ce = @basics.strip_comb(@kernel.dest_eq(@kernel.concl(fields[2])).0).1.unsafe_nth(0)
      let entered = cminorgen_apply("cminorgen_match_callstack_function_entry", [
        fields[0], fields[1], cminorgen_fact(g, "list_norepet", index=1), fact("list_norepet"), fact("list_disjoint"),
        fact("csharpminor_alloc_variables"), fact("csharpminor_bind_parameters"), args, alloc,
        fact("cminorgen_match_callstack"), mem,
      ])
      @tactics.choose_then(post => {
        let (stack, inject) = @bool.conj_pair(post)
        let matched = cminorgen_running(fields[2], fields[3], inject, stack, @bool.spec(ce, cont))
        seq([
          rw([eq]), @tactics.disj1_tac, @tactics.exists_tac(@kernel.rand(@kernel.concl(matched))),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            seq([
              @tactics.match_mp_tac(thm("smallstep_plus_one")),
              @tactics.match_mp_tac(cminorgen_constructor("cminor_step", 20, [])),
              rw([fields[4], fields[5], sig_eq, typed, @pair.thm("PAIR")]),
            ]),
            @tactics.accept_tac(matched),
          ])),
        ])
      })(entered)
    })(cminorgen_apply("cminorgen_transl_function_inv", [xs[0]]))
  })(g)
}
