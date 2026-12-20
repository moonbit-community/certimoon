// Kernel-checked run of CompCert's CminorSel small-step semantics.
// See cminorsel.mbt for the license.

///|
/// The callee stores 40, reloads it into a let binding and adds 2.
/// Main tests the result, switches through a jump table and returns 42.
test "a closed CminorSel program returns 42 after a call, stack access, let and switch" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let term = @common.tm
  // Name the witnesses locally and discharge their assumptions after
  // quantifying the initial and final state. This keeps memory abstract.
  let witnesses : Array[(@kernel.Term, @kernel.Thm)] = []
  let choose = (name : String, existence : @kernel.Thm) => {
    let (binder, body) = @basics.dest_exists(@kernel.concl(existence))
    let witness = @kernel.mk_var(name, @kernel.type_of(binder))
    witnesses.push((witness, existence))
    @kernel.assume_rule(@kernel.vsubst(@list.List([(witness, binder)]), body))
  }
  let rw = (rules : Array[@kernel.Thm]) => @simp.rewrite_tac(@list.List(rules))
  let seq = (proofs : Array[@tactics.Tactic]) => @tactics.every(@list.List(proofs))
  let prove = (goal : String, tactic : @tactics.Tactic) => {
    @tactics.tac_proof((@list.List([]), term(goal)), tactic) catch {
      e => raise Failure(goal + ": " + e.to_string())
    }
  }
  let reduce = (s : String, rules : Array[@kernel.Thm]) => {
    @simp.rewrite_conv(@list.List(rules))(term(s))
  }

  let zero = "int_of_num(0)"
  let four = "int_of_num(4)"
  let retcode = "(word(42) : Word[32])"
  let value = "Vint(\{retcode})"
  let forty = "Vint(word(40))"
  let enil = "CminorSel_Enil"
  let singleton = (a : String) => "CminorSel_Econs(\{a}, \{enil})"
  let literal = "CminorSel_Eop(Ointconst(word(40)), \{enil})"
  let addr = "Ainstack(integers_zero)"
  let local_expr = "CminorSel_Evar(XH)"
  let return_local = "CminorSel_Sreturn(SOME(\{local_expr}))"
  let index = "CminorSel_Eop(Ointconst(integers_zero), \{enil})"
  let switch_expr = "CminorSel_XEjumptable(\{index}, [0, 1])"
  let switch_stmt = "CminorSel_Sswitch(\{switch_expr})"
  let block = "CminorSel_Sblock(\{switch_stmt})"
  let condition = "CminorSel_CEcond(Ccompimm(Ceq, \{retcode}), \{singleton(local_expr)})"
  let branch = "CminorSel_Sifthenelse(\{condition}, \{block}, CminorSel_Sreturn(NONE))"
  let main_tail = "CminorSel_Sseq(\{branch}, \{return_local})"
  let symbol = "INR(XO(XH))"
  let call = "CminorSel_Scall(SOME(XH), signature_main, \{symbol}, \{enil})"
  let main_body = "CminorSel_Sseq(\{call}, \{main_tail})"
  let store = "CminorSel_Sstore(Mint32, \{addr}, \{enil}, \{literal})"
  let load = "CminorSel_Eload(Mint32, \{addr}, \{enil})"
  let letvar = "CminorSel_Eletvar(0)"
  let added = "CminorSel_Eop(Oaddimm(word(2)), \{singleton(letvar)})"
  let let_expr = "CminorSel_Elet(\{load}, \{added})"
  let assign = "CminorSel_Sassign(XH, \{let_expr})"
  let callee_tail = "CminorSel_Sseq(\{assign}, \{return_local})"
  let callee_body = "CminorSel_Sseq(\{store}, \{callee_tail})"
  let main = "CminorSel_Mkfunction(signature_main, NIL, [XH], \{zero}, \{main_body})"
  let callee = "CminorSel_Mkfunction(signature_main, NIL, [XH], \{four}, \{callee_body})"
  let program = "(Mkprogram([(XH, Gfun(Internal(\{main}))), (XO(XH), Gfun(Internal(\{callee})))], [XH], XH) : Cminorsel_program)"
  let ge = "genv_globalenv(\{program})"

  // Resolve both symbols through the project's definition-map theorem.
  let find = (id : String, f : String, name : String) => {
    let glob = "(Gfun(Internal(\{f})) : Globdef[Cminorsel_fundef, Unit])"
    let bound = prove(
      "ptree_get(\{id}, prog_defmap(\{program})) == SOME(\{glob})",
      @simp.simp_tac(@list.List([
        th("prog_defmap"), th("prog_defs"), th("ptree_of_list"), th("fold_left"),
        @pair.thm("FST"), @pair.thm("SND"), th("ptree_gss"), th("ptree_gso"),
        @ind_types.distinctness("positive"),
      ])),
    )
    let present = @kernel.eq_mp(
      @bool.ispecl(@list.List([term(program), term(id), term(glob)]), th("genv_find_def_symbol")),
      bound,
    )
    @bool.conj_pair(choose(name, present))
  }
  let (main_symbol, main_def) = find("XH", main, "main_global")
  let (callee_symbol, callee_def) = find("XO(XH)", callee, "callee_global")

  // Each allocation yields its Freeable range from mem_perm_alloc_2.
  let alloc = (memory : String, size : String, output : String, stk : String) => {
    let result = @bool.ispec(
      term("mem_alloc(\{memory}, \{zero}, \{size})"),
      @pair.thm("PAIR_SURJECTIVE"),
    )
    let allocated = choose(stk, choose(output, result))
    let ofs = term("(ofs : Int)")
    let perm = @drule.match_mp(th("mem_perm_alloc_2"))(allocated)
    let in_range = @bool.gen(ofs, @bool.specl(@list.List([ofs, term("Cur")]), perm))
    let range = prove(
      "mem_range_perm((\{output} : Mem), (\{stk} : Positive), \{zero}, \{size}, Cur, Freeable)",
      seq([rw([th("mem_range_perm")]), @tactics.accept_tac(in_range)]),
    )
    (allocated, range)
  }
  let drop_global = (memory : String, output : String) => {
    let one = "int_of_num(1)"
    let allocated_mem = output + "_allocated"
    let global_block = output + "_block"
    let (allocated, range) = alloc(memory, one, allocated_mem, global_block)
    let dropped = choose(output, @bool.spec(
      term("Nonempty"),
      @drule.match_mp(th("mem_range_perm_drop_2"))(range),
    ))
    [allocated, dropped]
  }
  let globals = drop_global("mem_empty", "first_global") +
    drop_global("(first_global : Mem)", "init_mem")
  let initialized = prove(
    "genv_init_mem(\{program}) == SOME((init_mem : Mem))",
    rw(globals + [
      th("genv_init_mem"), th("prog_defs"), th("genv_alloc_globals"),
      th("genv_alloc_global"), @pair.thm("SND"),
    ]),
  )
  let (main_alloc, _) = alloc("(init_mem : Mem)", zero, "main_mem", "main_sp")
  let (callee_alloc, callee_range) = alloc("(main_mem : Mem)", four, "callee_mem", "callee_sp")
  let mem = "(callee_mem : Mem)"
  let stk = "(callee_sp : Positive)"
  let aligned = @int.integer_rule(term("∀ n : Int, divides(n, \{zero})"))
  let writable = prove(
    "mem_valid_access(\{mem}, Mint32, \{stk}, \{zero}, Writable)",
    seq([
      @tactics.match_mp_tac(th("mem_valid_access_freeable_any")),
      rw([th("mem_valid_access"), th("size_chunk"), @int.thm("INT_ADD_LID"), callee_range, aligned]),
    ]),
  )
  let stored = choose("stored_mem", @bool.spec(
    term(forty),
    @drule.match_mp(th("mem_valid_access_store"))(writable),
  ))
  let store_access = @drule.match_mp(th("mem_store_access"))(stored)
  let after_store = "(stored_mem : Mem)"
  let range_definitions = @list.List([th("mem_range_perm"), th("mem_perm")])
  let stored_range = prove(
    "mem_range_perm(\{after_store}, \{stk}, \{zero}, \{four}, Cur, Freeable)",
    seq([
      rw([th("mem_range_perm"), th("mem_perm"), store_access]),
      @tactics.accept_tac(@simp.rewrite_rule(range_definitions)(callee_range)),
    ]),
  )
  let callee_free = choose("callee_freed", @drule.match_mp(th("mem_range_perm_free"))(stored_range))
  let empty_range = @tactics.prove(
    term("∀ m : Mem, ∀ b : Positive, mem_range_perm(m, b, \{zero}, \{zero}, Cur, Freeable)"),
    seq([rw([th("mem_range_perm")]), @int.arith_tac]),
  )
  let main_free = choose("main_freed", @drule.match_mp(th("mem_range_perm_free"))(
    @bool.specl(@list.List([term("(callee_freed : Mem)"), term("(main_sp : Positive)")]), empty_range),
  ))

  let main_mem = "(main_mem : Mem)"
  let callee_mem = "(callee_mem : Mem)"
  let callee_freed = "(callee_freed : Mem)"
  let sp_main = "Vptr((main_sp : Positive), integers_zero)"
  let sp_callee = "Vptr(\{stk}, integers_zero)"
  let env0 = "(ptree_set(XH, Vundef, ptree_empty) : Cminor_env)"
  let env42 = "ptree_set(XH, \{value}, \{env0})"
  let stop = "CminorSel_Kstop"
  let caller = "CminorSel_Kseq(\{main_tail}, \{stop})"
  let saved = "CminorSel_Kcall(SOME(XH), \{main}, \{sp_main}, \{env0}, \{caller})"
  let ret = "CminorSel_Kseq(\{return_local}, \{stop})"
  let main_state = (stmt : String, k : String, local_env : String, memory : String) => {
    "CminorSel_State(\{main}, \{stmt}, \{k}, \{sp_main}, \{local_env}, \{memory})"
  }
  let callee_state = (stmt : String, k : String, local_env : String, memory : String) => {
    "CminorSel_State(\{callee}, \{stmt}, \{k}, \{sp_callee}, \{local_env}, \{memory})"
  }
  let initial = "CminorSel_Callstate(Internal(\{main}), NIL, \{stop}, (init_mem : Mem))"
  let final_state = "CminorSel_Returnstate(\{value}, \{stop}, (main_freed : Mem))"
  let initially = prove("cminorsel_initial_state(\{program}, \{initial})", seq([
    @tactics.match_mp_tac(th("cminorsel_initial_state_rules")),
    @tactics.exists_tac(term("(main_global : Positive)")),
    rw([initialized, th("prog_main"), main_symbol, th("genv_find_funct_ptr"), main_def,
      th("cminorsel_funsig"), th("cminorsel_fn_sig")]),
  ]))

  let expression_rules = @bool.conjuncts_rule(th("cminorsel_eval_expr_rules")).to_array()
  let list_rules = @bool.conjuncts_rule(th("cminorsel_eval_exprlist_rules")).to_array()
  let evaluated_nil = list_rules[0]
  let expression = (sp : String, local_env : String, memory : String, le : String, expr : String, result : String) => {
    "cminorsel_eval_expr(\{ge}, \{sp}, \{local_env}, \{memory}, \{le}, \{expr}, \{result})"
  }
  let arguments = (sp : String, local_env : String, memory : String, le : String, args : String, vs : String) => {
    "cminorsel_eval_exprlist(\{ge}, \{sp}, \{local_env}, \{memory}, \{le}, \{args}, \{vs})"
  }
  let prove_singleton = (goal : String, evaluated : @kernel.Thm) => prove(
    goal, seq([@tactics.match_mp_tac(list_rules[1]), rw([evaluated, evaluated_nil])]),
  )
  let operations = [th("eval_operation"), th("eval_operation_with_symbols")]
  let constant = (goal : String) => prove(goal, seq([
    @tactics.match_mp_tac(expression_rules[1]), @tactics.exists_tac(term("(NIL : List[Val])")),
    rw([evaluated_nil] + operations),
  ]))
  let callee_pointer = "Vptr((callee_global : Positive), integers_zero)"
  let called = prove(
    "cminorsel_eval_expr_or_symbol(\{ge}, \{sp_main}, \{env0}, \{main_mem}, NIL, \{symbol}, \{callee_pointer})",
    seq([
      @tactics.match_mp_tac(@bool.conjunct2(th("cminorsel_eval_expr_or_symbol_rules"))),
      rw([callee_symbol]),
    ]),
  )
  let stored_value = constant(expression(sp_callee, env0, callee_mem, "NIL", literal, forty))
  let address = [th("eval_addressing"), th("eval_addressing_with_symbols"), th("val_offset_ptr"), th("integers_add_zero")]
  let fits = @kernel.eq_mp(
    @equal.sym(reduce("\{zero} + size_chunk(Mint32) <= two_power_nat(64)", [
      th("size_chunk"), th("two_power_nat"),
      @calc_num.num_reduce_conv(term("EXP(2, 64)")),
    ])),
    @int.arith_rule(term("\{zero} + \{four} <= int_of_num(18446744073709551616)")),
  )
  let memory_address = [th("integers_unsigned_zero"), fits]
  let loaded = @drule.match_mp(th("mem_load_store_same"))(stored)
  let loaded_value = prove(expression(sp_callee, env0, after_store, "NIL", load, forty), seq([
    @tactics.match_mp_tac(expression_rules[2]),
    @tactics.exists_tac(term("(NIL : List[Val])")),
    @tactics.exists_tac(term(sp_callee)),
    rw([evaluated_nil, th("mem_loadv"), loaded, th("val_load_result")] + address + memory_address),
  ]))
  let binding = "[\{forty}]"
  let bound_value = prove(expression(sp_callee, env0, after_store, binding, letvar, forty), seq([
    @tactics.match_mp_tac(expression_rules[5]), rw([th("list_nth_z")]),
  ]))
  let add_args = prove_singleton(
    arguments(sp_callee, env0, after_store, binding, singleton(letvar), binding), bound_value,
  )
  let sum = prove(expression(sp_callee, env0, after_store, binding, added, value), seq([
    @tactics.match_mp_tac(expression_rules[1]), @tactics.exists_tac(term(binding)),
    rw([add_args, th("val_add"), th("integers_add_word")] + operations),
    @tactics.conv_tac(@words.word_reduce_conv),
  ]))
  let let_value = prove(expression(sp_callee, env0, after_store, "NIL", let_expr, value), seq([
    @tactics.match_mp_tac(expression_rules[4]), @tactics.exists_tac(term(forty)),
    rw([loaded_value, sum]),
  ]))
  let local_value = (sp : String, memory : String) => prove(
    expression(sp, env42, memory, "NIL", local_expr, value),
    seq([@tactics.match_mp_tac(expression_rules[0]), rw([th("ptree_gss")])]),
  )
  let main_value = local_value(sp_main, callee_freed)
  let condition_args = prove_singleton(
    arguments(sp_main, env42, callee_freed, "NIL", singleton(local_expr), "[\{value}]"), main_value,
  )
  let condition_true = prove(
    "cminorsel_eval_condexpr(\{ge}, \{sp_main}, \{env42}, \{callee_freed}, NIL, \{condition}, true)",
    seq([
      @tactics.match_mp_tac(@bool.conjunct1(th("cminorsel_eval_condexpr_rules"))),
      @tactics.exists_tac(term("[\{value}]")),
      rw([condition_args, th("eval_condition"), th("val_cmp_bool"), th("integers_cmp"), th("integers_eq")]),
    ]),
  )
  let jump_index = constant(expression(sp_main, env42, callee_freed, "NIL", index, "Vint(integers_zero)"))
  let exit_zero = prove(
    "cminorsel_eval_exitexpr(\{ge}, \{sp_main}, \{env42}, \{callee_freed}, NIL, \{switch_expr}, 0)",
    seq([
      @tactics.match_mp_tac(@bool.conjuncts_rule(th("cminorsel_eval_exitexpr_rules")).to_array()[1]),
      @tactics.exists_tac(term("(integers_zero : Word[32])")),
      rw([jump_index, th("integers_unsigned_zero"), th("list_nth_z")]),
    ]),
  )
  let enter = [
    th("cminorsel_fn_sig"), th("signature_main"), th("sig_args"),
    th("val_has_argtype_list"), th("list_forall2_nil_l"), th("cminorsel_fn_stackspace"),
    th("cminorsel_fn_vars"), th("cminorsel_fn_params"), th("cminor_set_locals"), th("cminor_set_params"),
  ]
  let rules = @bool.conjuncts_rule(th("cminorsel_step_rules")).to_array()
  let skip = "CminorSel_Sskip"
  let path = [
    // Enter main and call the callee.
    (20, main_state(main_body, stop, env0, main_mem), [], [main_alloc] + enter),
    (8, main_state(call, caller, env0, main_mem), [], []),
    (5, "CminorSel_Callstate(Internal(\{callee}), NIL, \{saved}, \{main_mem})", [callee_pointer],
      [called, evaluated_nil, th("genv_find_funct"), th("genv_find_funct_ptr"), callee_def,
       th("cminorsel_funsig"), th("cminorsel_fn_sig")]),
    // Allocate the callee frame, store 40 and assign the result of the let.
    (20, callee_state(callee_body, saved, env0, callee_mem), [], [callee_alloc] + enter),
    (8, callee_state(store, "CminorSel_Kseq(\{callee_tail}, \{saved})", env0, callee_mem), [], []),
    (4, callee_state(skip, "CminorSel_Kseq(\{callee_tail}, \{saved})", env0, after_store),
      ["(NIL : List[Val])", forty, sp_callee],
      [evaluated_nil, stored_value, th("mem_storev"), stored] + address + memory_address),
    (0, callee_state(callee_tail, saved, env0, after_store), [], []),
    (8, callee_state(assign, "CminorSel_Kseq(\{return_local}, \{saved})", env0, after_store), [], []),
    (3, callee_state(skip, "CminorSel_Kseq(\{return_local}, \{saved})", env42, after_store), [], [let_value]),
    (0, callee_state(return_local, saved, env42, after_store), [], []),
    (17, "CminorSel_Returnstate(\{value}, \{saved}, \{callee_freed})", [],
      [local_value(sp_callee, after_store), th("cminorsel_fn_stackspace"), callee_free]),
    (22, main_state(skip, caller, env42, callee_freed), [], []),
    (0, main_state(main_tail, stop, env42, callee_freed), [], []),
    (8, main_state(branch, ret, env42, callee_freed), [], []),
    (9, main_state(block, ret, env42, callee_freed), [], [condition_true]),
    // Index zero selects exit zero and completes the block.
    (11, main_state(switch_stmt, "CminorSel_Kblock(\{ret})", env42, callee_freed), [], []),
    (15, main_state("CminorSel_Sexit(0)", "CminorSel_Kblock(\{ret})", env42, callee_freed), [], [exit_zero]),
    (13, main_state(skip, ret, env42, callee_freed), [], []),
    (0, main_state(return_local, stop, env42, callee_freed), [], []),
    (17, final_state, [], [main_value, th("cminorsel_fn_stackspace"), main_free]),
  ]
  let empty = term("(NIL : List[Event])")
  let concat = prove(
    "(NIL : List[Event]) == eapp(NIL, NIL)",
    rw([th("eapp"), @lists.thm("APPEND")]),
  )
  let relation = term("cminorsel_step")
  let env = term(ge)
  let finish = term(final_state)
  let mut run = @simp.rewrite_rule(@list.List([th("e0")]))(
    @bool.ispecl(@list.List([relation, env, finish]), th("smallstep_star_refl")),
  )
  for i = path.length() - 1; i >= 0; i = i - 1 {
    let (rule, target, witnesses, premises) = path[i]
    let source = if i == 0 { initial } else { path[i - 1].1 }
    // Match the rule's unreduced output, then evaluate its projections.
    let output = match rule {
      20 if i == 0 => main_state("cminorsel_fn_body(\{main})", stop, env0, main_mem)
      20 => callee_state("cminorsel_fn_body(\{callee})", saved, env0, callee_mem)
      22 => main_state(skip, caller, "cminor_set_optvar(SOME(XH), \{value}, \{env0})", callee_freed)
      17 if i == path.length() - 1 =>
        "CminorSel_Returnstate(\{value}, cminorsel_call_cont(\{stop}), (main_freed : Mem))"
      17 => "CminorSel_Returnstate(\{value}, cminorsel_call_cont(\{saved}), \{callee_freed})"
      9 => main_state("(if true { \{block} } else { CminorSel_Sreturn(NONE) })", ret, env42, callee_freed)
      _ => target
    }
    let rule_thm = rules[rule]
    let apply_rule = if premises.is_empty() {
      @tactics.match_accept_tac(rule_thm)
    } else {
      seq([@tactics.match_mp_tac(rule_thm)] +
        witnesses.map(w => @tactics.exists_tac(term(w))) + [rw(premises)])
    }
    let selected = prove("cminorsel_step(\{ge}, \{source}, NIL, \{output})", apply_rule)
    let step = @simp.rewrite_rule(@list.List([
      th("cminorsel_fn_body"), th("cminorsel_call_cont"), th("cminor_set_optvar"),
    ]))(selected)
    let prepend = @bool.ispecl(
      @list.List([relation, env, term(source), empty, term(target), empty, finish, empty]),
      th("smallstep_star_left"),
    )
    run = @bool.mp(@bool.mp(@bool.mp(prepend, step), run), concat)
  }
  let finished = @bool.ispecl(
    @list.List([term(retcode), term("(main_freed : Mem)")]), th("cminorsel_final_state_rules"),
  )
  let result = term(
    "∃ start : Cminorsel_state, ∃ finish : Cminorsel_state, cminorsel_initial_state(\{program}, start) && smallstep_star(cminorsel_step, \{ge}, start, NIL, finish) && cminorsel_final_state(finish, \{retcode})",
  )
  let (start, tail) = @basics.dest_exists(result)
  let call = term(initial)
  let mut proof = @bool.exists_rule(result, call, @bool.exists_rule(
    @kernel.vsubst(@list.List([(call, start)]), tail),
    finish,
    @bool.conj(initially, @bool.conj(run, finished)),
  ))
  for i = witnesses.length() - 1; i >= 0; i = i - 1 {
    let (witness, exists) = witnesses[i]
    proof = @bool.choose_rule(witness, exists, proof)
  }
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}

///|
// The second argument reads the old index 1 under a new binding. Its
// nested let uses index 0 locally, so lifting must leave that index alone.
test "CminorSel binding avoids capture and preserves operand order for 40 minus 2" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let seq = (steps : Array[@tactics.Tactic]) => @tactics.every(@list.List(steps))
  let rw = (facts : Array[@kernel.Thm]) => @simp.rewrite_tac(@list.List(facts))
  let pair = (a : String, b : String) => "CminorSel_Econs(\{a}, CminorSel_Econs(\{b}, CminorSel_Enil))"
  let x = "CminorSel_Eletvar(0)"
  let y = "CminorSel_Eletvar(SUC(0))"
  let shifted = "CminorSel_Eletvar(SUC(SUC(0)))"
  let al = pair(x, "CminorSel_Elet(\{y}, \{x})")
  let build = "(args : Cminorsel_exprlist) => CminorSel_Eop(Osub, args)"
  let bound = "cminorsel_bind_exprs(\{al}, \{build})"
  let body = "CminorSel_Eop(Osub, \{pair(y, x)})"
  let expected = "CminorSel_Elet(\{x}, CminorSel_Elet(CminorSel_Elet(\{shifted}, \{x}), \{body}))"
  let shape = @tactics.prove(tm("\{bound} == \{expected}"), rw([
    th("cminorsel_bind_exprs"), th("cminorsel_bind_exprs_rec_equation"), th("cminorsel_app_exprlist"),
    th("cminorsel_lift_list"), th("cminorsel_lift_exprlist"), th("cminorsel_lift_expr"),
    @arith.thm("LE_0"), @int.arith_rule(tm("∀ p : Num, !(SUC(p) <= 0)")),
  ]))
  assert_true(@kernel.hyp(shape).is_empty())
  let values = "[Vint(word(40)), Vint(word(2))]"
  let result = "Vint(word(38))"
  let ev = @bool.conjuncts_rule(th("cminorsel_eval_expr_rules")).to_array()
  let args = @bool.conjuncts_rule(th("cminorsel_eval_exprlist_rules")).to_array()
  let recipe = @bool.specl(@list.List([
    tm("(ge : Cminorsel_genv)"), tm("(sp : Val)"), tm("(e : Cminor_env)"), tm("(m : Mem)"),
    tm(values), tm(al), tm(values), tm(build), tm(result),
  ]), th("cminorsel_eval_bind_exprs"))
  let lookup = seq([
    @tactics.match_mp_tac(ev[5]), rw([th("list_nth_z"), @int.thm("INT_OF_NUM_EQ"), @nums.thm("NOT_SUC")]),
    rw([@equal.gsym(@int.thm("INT_OF_NUM_SUC")), @int.arith_rule(tm("∀ x : Int, ∀ y : Int, x + y - y == x"))]),
  ])
  let inputs = seq([
    @tactics.match_mp_tac(args[1]), @tactics.thenl(@tactics.conj_tac, @list.List([
      lookup,
      seq([@tactics.match_mp_tac(args[1]), rw([args[0]]), @tactics.match_mp_tac(ev[4]),
        @tactics.exists_tac(tm("Vint(word(2))")), @tactics.conj_tac, lookup]),
    ])),
  ])
  let operation = seq([
    @tactics.gen_tac, @tactics.disch_tac, @tactics.match_mp_tac(ev[1]),
    @tactics.exists_tac(tm(values)),
    @simp.asm_rewrite_tac(@list.List([
      th("eval_operation"), th("eval_operation_with_symbols"), th("val_sub"), th("integers_sub_word"),
    ])),
    @tactics.conv_tac(@words.word_reduce_conv),
  ])
  let proof = @tactics.prove(
    tm("∀ ge : Cminorsel_genv, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, " +
      "cminorsel_eval_expr(ge, sp, e, m, \{values}, \{bound}, \{result})"),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.match_mp_tac(@simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))(recipe)),
      @tactics.thenl(@tactics.conj_tac, @list.List([inputs, operation])),
    ]),
  )
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  @testkit.check_axioms()
}
