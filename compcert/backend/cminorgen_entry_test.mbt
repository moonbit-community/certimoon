// Instantiate the whole function-entry theorem at a closed allocation
// and use the resulting frame to translate a list of call arguments.

///|
test "Cminorgen enters a function with an argument, a temporary and a stack slot" {
  @compcert_backend.load()
  let tm = @common.tm
  let th = @compcert_backend.thm
  let spec = (rule : @kernel.Thm, args : Array[String]) => @bool.ispecl(@list.List(args.map(tm)), rule)
  let by_rewrite = (goal : String, rules : Array[@kernel.Thm]) =>
    @tactics.prove(tm(goal), @simp.rewrite_tac(@list.List(rules)))
  let prog = "(Mkprogram(NIL, NIL, XH) : Csharpminor_program)"
  let ge = "genv_globalenv(\{prog})"
  let init = by_rewrite("genv_init_mem(\{prog}) == SOME(mem_empty)",
    [th("genv_init_mem"), th("prog_defs"), th("genv_alloc_globals")])
  let hi = "mem_nextblock(mem_empty)"
  let flat = "mem_flat_inj(\{hi})"
  let globals = @drule.match_mp(th("cminorgen_match_globalenvs_init"))(init)
  let inject = @drule.match_mp(th("genv_initmem_inject"))(init)
  let stack = @tactics.prove(
    tm("cminorgen_match_callstack(\{ge}, \{flat}, mem_empty, mem_empty, NIL, \{hi}, \{hi})"),
    @tactics.every(@list.List([
      @simp.rewrite_tac(@list.List([th("cminorgen_match_callstack")])),
      @tactics.exists_tac(tm(hi)), @simp.rewrite_tac(@list.List([globals, th("Ple_refl")])),
    ])),
  )
  let id = "XI(XH)"
  let size = "int_of_num(4)"
  let z = "int_of_num(0)"
  let vars = "[(\{id}, \{size})]"
  let ce = "ptree_set(\{id}, \{z}, ptree_empty)"
  let src = "Csharpminor_Mkfunction(signature_main, [XH], \{vars}, [XO(XH)], Csharpminor_Sskip)"
  let dst = "Cminor_Mkfunction(signature_main, [XH], [XO(XH)], \{size}, Cminor_Sskip)"
  let translated = cminorgen_test_eq("cminorgen_transl_function(\{src})", "OK(\{dst})")
  let layout = cminorgen_test_eq("cminorgen_build_compilenv(\{src})", "(\{ce}, cminor_fn_stackspace(\{dst}))")
  let slot = "mem_alloc(mem_empty, \{z}, \{size})"
  let m = "FST(\{slot})"
  let b = "SND(\{slot})"
  let allocated = @equal.sym(@bool.ispec(tm(slot), @pair.thm("PAIR")))
  let e = "ptree_set(\{id}, (\{b}, \{size}), csharpminor_empty_env)"
  let (nil, cons) = @bool.conj_pair(th("csharpminor_alloc_variables_rules"))
  let step = spec(cons, ["csharpminor_empty_env", "mem_empty", id, size, "(NIL : List[(Positive, Int)])", m, b, m, e])
  let locals = @bool.mp(step, @bool.conj(allocated, spec(nil, [e, m])))
  let args = "[Vint(word(42))]"
  let le = "ptree_set(XH, Vint(word(42)), ptree_set(XO(XH), Vundef, ptree_empty))"
  let te = "cminor_set_locals([XO(XH)], cminor_set_params(\{args}, [XH]))"
  let goal = spec(th("cminorgen_match_callstack_function_entry"), [
    ge, flat, "mem_empty", "mem_empty", src, ce, dst, e, m, m, b, "(NIL : Cminorgen_callstack)", args, args, le,
  ])
  let fields = ["cminor_fn_stackspace", "csharpminor_fn_vars", "csharpminor_fn_temps", "csharpminor_fn_params"].map(th)
  let simplify = @simp.rewrite_rule(@list.List(fields))
  let distinct = @tactics.prove(tm("list_disjoint([XH], [XO(XH)])"), @tactics.every(@list.List([
    @simp.rewrite_tac(@list.List([th("list_disjoint"), @lists.thm("MEM")])),
    @meson.meson_tac(@list.List([@ind_types.distinctness("positive")])),
  ])))
  let bound = cminorgen_test_eq(
    "csharpminor_bind_parameters([XH], \{args}, csharpminor_create_undef_temps([XO(XH)]))", "SOME(\{le})")
  let facts = [simplify(layout), distinct, locals, bound, allocated, stack, inject,
    th("list_norepet_cons_iff"), th("list_norepet_nil_iff"), @lists.thm("MAP"), @lists.thm("MEM"),
    @pair.thm("FST"), th("val_inject_list_cons"), th("val_inject_list_nil"), th("val_inject_int_l")]
  let proof = @simp.rewrite_rule(@list.List(facts))(simplify(goal))
  let limit = @tactics.prove(tm("\{size} <= two_power_nat(64) - int_of_num(1)"),
    @tactics.conv_tac(cminorgen_test_eval()))
  let proof = @simp.rewrite_rule(@list.List([limit]))(proof)
  let frame = "Cminorgen_Frame(\{ce}, \{dst}, \{e}, \{le}, \{te}, \{b}, \{hi}, mem_nextblock(\{m}))"
  let expected = tm(
    (
      $|∃ g : (Positive) -> Option[(Positive, Int)],
      $|cminorgen_match_callstack(\{ge}, g, \{m}, \{m}, [\{frame}], mem_nextblock(\{m}), mem_nextblock(\{m})) &&
      $|mem_inject(g, \{m}, \{m})
    ))
  assert_true(@basics.aconv(@kernel.concl(proof), expected))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  assert_true(@kernel.hyp(translated).is_empty())

  // One argument comes from the parameter binding, the other from
  // the freshly allocated block. Both must use the same injection.
  let tp = "(Mkprogram(NIL, NIL, XH) : Cminor_program)"
  let matched = @drule.match_mp(th("cminorgen_transf_program_match"))(
    cminorgen_test_eq("cminorgen_transl_program(\{prog})", "OK(\{tp})"))
  let env = [ge, e, le, m]
  let id_expr = "Csharpminor_Evar(XH)"
  let addr = "Csharpminor_Eaddrof(\{id})"
  let values = "[Vint(word(42)), Vptr(\{b}, integers_zero)]"
  let exprs = "[\{id_expr}, \{addr}]"
  let target = "[Cminor_Evar(XH), Cminor_Econst(Cminor_Oaddrstack(integers_repr(\{z})))]"
  let expr_tr = cminorgen_test_eq("cminorgen_transl_exprlist(\{ce}, \{exprs})", "OK(\{target})")
  let evals = @bool.conjuncts_rule(th("csharpminor_eval_expr_rules")).to_array()
  let temp = @bool.mp(spec(evals[0], env + ["XH", "Vint(word(42))"]),
    by_rewrite("ptree_get(XH, \{le}) == SOME(Vint(word(42)))", [th("ptree_gss")]))
  let local_rule = @bool.conjunct1(th("csharpminor_eval_var_addr_rules"))
  let found = @bool.mp(spec(local_rule, [ge, e, id, b, size]),
    by_rewrite("ptree_get(\{id}, \{e}) == SOME((\{b}, \{size}))", [th("ptree_gss")]))
  let ptr = @bool.mp(spec(evals[1], env + [id, b]), found)
  let (empty, step) = @bool.conj_pair(th("csharpminor_eval_exprlist_rules"))
  let tail = @drule.match_mp(step)(@bool.conj(ptr, spec(empty, env)))
  let eval = @drule.match_mp(step)(@bool.conj(temp, tail))
  let preserve = @drule.match_mp(th("cminorgen_transl_exprlist_correct"))(eval)
  let res = @tactics.prove(tm((
    $|∃ g : (Positive) -> Option[(Positive, Int)], ∃ tv : List[Val],
    $|cminor_eval_exprlist(genv_globalenv(\{tp}), Vptr(\{b}, integers_zero), \{te}, \{m}, \{target}, tv) &&
    $|val_inject_list(g, \{values}, tv)
  )), @tactics.choose_then(post => {
    let (mcs, mem) = @bool.conj_pair(post)
    let g = @basics.strip_comb(@kernel.concl(mem)).1.unsafe_nth(0)
    let ctx = @drule.match_mp(@drule.match_mp(@drule.match_mp(th("cminorgen_expr_context_intro"))(matched))(mem))(mcs)
    let result = @drule.match_mp(@drule.match_mp(preserve)(ctx))(expr_tr)
    @tactics.every(@list.List([@tactics.exists_tac(g), @tactics.accept_tac(result)]))
  })(proof))
  assert_true(@kernel.hyp(res).is_empty())
  assert_true(@kernel.frees(@kernel.concl(res)).is_empty())
}
