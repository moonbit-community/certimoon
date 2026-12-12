// Instantiate the whole function-entry theorem at a closed allocation
// and check the exact existential postcondition, including both memories.

///|
test "Cminorgen enters a function with an argument, a temporary and a stack slot" {
  @compcert_backend.load()
  let tm = @common.tm
  let th = @compcert_backend.thm
  let spec = (rule : @kernel.Thm, args : Array[String]) => @bool.ispecl(@list.List(args.map(tm)), rule)
  let by_rewrite = (goal : String, rules : Array[@kernel.Thm]) =>
    @decl.prove(tm(goal), @decl.rewrite_tac(@list.List(rules)))
  let prog = "(Mkprogram(NIL, NIL, XH) : Csharpminor_program)"
  let ge = "genv_globalenv(\{prog})"
  let init = by_rewrite("genv_init_mem(\{prog}) == SOME(mem_empty)",
    [th("genv_init_mem"), th("prog_defs"), th("genv_alloc_globals")])
  let hi = "mem_nextblock(mem_empty)"
  let flat = "mem_flat_inj(\{hi})"
  let globals = @decl.match_mp(th("cminorgen_match_globalenvs_init"))(init)
  let inject = @decl.match_mp(th("genv_initmem_inject"))(init)
  let stack = @decl.prove(
    tm("cminorgen_match_callstack(\{ge}, \{flat}, mem_empty, mem_empty, NIL, \{hi}, \{hi})"),
    @tactics.every(@list.List([
      @decl.rewrite_tac(@list.List([th("cminorgen_match_callstack")])),
      @tactics.exists_tac(tm(hi)), @decl.rewrite_tac(@list.List([globals, th("Ple_refl")])),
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
  let simplify = @decl.rewrite_rule(@list.List(fields))
  let distinct = @decl.prove(tm("list_disjoint([XH], [XO(XH)])"), @tactics.every(@list.List([
    @decl.rewrite_tac(@list.List([th("list_disjoint"), @lists.thm("MEM")])),
    @decl.meson_tac(@list.List([@ind_types.distinctness("positive")])),
  ])))
  let bound = cminorgen_test_eq(
    "csharpminor_bind_parameters([XH], \{args}, csharpminor_create_undef_temps([XO(XH)]))", "SOME(\{le})")
  let facts = [simplify(layout), distinct, locals, bound, allocated, stack, inject,
    th("list_norepet_cons_iff"), th("list_norepet_nil_iff"), @lists.thm("MAP"), @lists.thm("MEM"),
    @pair.thm("FST"), th("val_inject_list_cons"), th("val_inject_list_nil"), th("val_inject_int_l")]
  let proof = @decl.rewrite_rule(@list.List(facts))(simplify(goal))
  let limit = @decl.prove(tm("\{size} <= two_power_nat(64) - int_of_num(1)"),
    @tactics.conv_tac(cminorgen_test_eval()))
  let proof = @decl.rewrite_rule(@list.List([limit]))(proof)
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
}
