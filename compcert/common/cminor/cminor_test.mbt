///|
/// Main calls the callee, switches on the returned local, and returns it.
/// The callee stores 42, reloads it into a local, and returns that local.
test "a closed Cminor program returns 42 after a call, memory access and switch" {
  @cminor.load()
  let th = @cminor.thm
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
  let key = "int_of_num(42)"
  let retcode = "(word(42) : Word[32])"
  let value = "Vint(\{retcode})"
  let literal = "Cminor_Econst(Cminor_Ointconst(\{retcode}))"
  let addr = "Cminor_Econst(Cminor_Oaddrstack(integers_zero))"
  let callee_symbol_expr = "Cminor_Econst(Cminor_Oaddrsymbol(XO(XH), integers_zero))"
  let local_expr = "Cminor_Evar(XH)"
  let return_local = "Cminor_Sreturn(SOME(\{local_expr}))"
  let table = "[(int_of_num(5), 1), (\{key}, 0)]"
  let switch_stmt = "Cminor_Sswitch(false, \{local_expr}, \{table}, 1)"
  let block = "Cminor_Sblock(\{switch_stmt})"
  let main_tail = "Cminor_Sseq(\{block}, \{return_local})"
  let call = "Cminor_Scall(SOME(XH), signature_main, \{callee_symbol_expr}, NIL)"
  let main_body = "Cminor_Sseq(\{call}, \{main_tail})"
  let store = "Cminor_Sstore(Mint32, \{addr}, \{literal})"
  let load = "Cminor_Eload(Mint32, \{addr})"
  let assign = "Cminor_Sassign(XH, \{load})"
  let callee_tail = "Cminor_Sseq(\{assign}, \{return_local})"
  let callee_body = "Cminor_Sseq(\{store}, \{callee_tail})"
  let main = "Cminor_Mkfunction(signature_main, NIL, [XH], \{zero}, \{main_body})"
  let callee = "Cminor_Mkfunction(signature_main, NIL, [XH], \{four}, \{callee_body})"
  let program = "(Mkprogram([(XH, Gfun(Internal(\{main}))), (XO(XH), Gfun(Internal(\{callee})))], [XH], XH) : Cminor_program)"
  let ge = "genv_globalenv(\{program})"

  // Resolve both symbols through the project's definition-map theorem.
  let find = (id : String, f : String, name : String) => {
    let glob = "(Gfun(Internal(\{f})) : Globdef[Cminor_fundef, Unit])"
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
    term(value),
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
  let stop = "Cminor_Kstop"
  let caller = "Cminor_Kseq(\{main_tail}, \{stop})"
  let saved = "Cminor_Kcall(SOME(XH), \{main}, \{sp_main}, \{env0}, \{caller})"
  let ret = "Cminor_Kseq(\{return_local}, \{stop})"
  let main_state = (stmt : String, k : String, local_env : String, memory : String) => {
    "Cminor_State(\{main}, \{stmt}, \{k}, \{sp_main}, \{local_env}, \{memory})"
  }
  let callee_state = (stmt : String, k : String, local_env : String, memory : String) => {
    "Cminor_State(\{callee}, \{stmt}, \{k}, \{sp_callee}, \{local_env}, \{memory})"
  }
  let initial = "Cminor_Callstate(Internal(\{main}), NIL, \{stop}, (init_mem : Mem))"
  let final_state = "Cminor_Returnstate(\{value}, \{stop}, (main_freed : Mem))"
  let initially = prove("cminor_initial_state(\{program}, \{initial})", seq([
    @tactics.match_mp_tac(th("cminor_initial_state_rules")),
    @tactics.exists_tac(term("(main_global : Positive)")),
    rw([initialized, th("prog_main"), main_symbol, th("genv_find_funct_ptr"), main_def,
      th("cminor_funsig"), th("cminor_fn_sig")]),
  ]))

  let expression_rules = @bool.conjuncts_rule(th("cminor_eval_expr_rules")).to_array()
  let expression = (sp : String, local_env : String, memory : String, expr : String, result : String) => {
    "cminor_eval_expr(\{ge}, \{sp}, \{local_env}, \{memory}, \{expr}, \{result})"
  }
  let constant = (goal : String, equations : Array[@kernel.Thm]) => prove(
    goal, seq([@tactics.match_mp_tac(expression_rules[1]), rw([th("cminor_eval_constant")] + equations)]),
  )
  let callee_pointer = "Vptr((callee_global : Positive), integers_zero)"
  let called = constant(expression(sp_main, env0, main_mem, callee_symbol_expr, callee_pointer),
    [th("genv_symbol_address"), callee_symbol])
  let stored_value = constant(expression(sp_callee, env0, callee_mem, literal, value), [])
  let pointer = [th("val_offset_ptr"), th("integers_add_zero")]
  let store_address = constant(expression(sp_callee, env0, callee_mem, addr, sp_callee), pointer)
  let load_address = constant(expression(sp_callee, env0, after_store, addr, sp_callee), pointer)
  let fits = @kernel.eq_mp(
    @equal.sym(reduce("\{zero} + size_chunk(Mint32) <= two_power_nat(64)", [
      th("size_chunk"), th("two_power_nat"),
      @calc_num.num_reduce_conv(term("EXP(2, 64)")),
    ])),
    @int.arith_rule(term("\{zero} + \{four} <= int_of_num(18446744073709551616)")),
  )
  let memory_address = [th("integers_unsigned_zero"), fits]
  let loaded = @drule.match_mp(th("mem_load_store_same"))(stored)
  let loaded_value = prove(expression(sp_callee, env0, after_store, load, value), seq([
    @tactics.match_mp_tac(expression_rules[4]), @tactics.exists_tac(term(sp_callee)),
    rw([load_address, th("mem_loadv"), loaded, th("val_load_result")] + memory_address),
  ]))
  let local_value = (sp : String, memory : String) => prove(
    expression(sp, env42, memory, local_expr, value),
    seq([@tactics.match_mp_tac(expression_rules[0]), rw([th("ptree_gss")])]),
  )
  let key_value = prove("integers_unsigned(\{retcode}) == \{key}", seq([
    rw([th("integers_unsigned")]), @tactics.conv_tac(@words.word_reduce_conv),
  ]))
  let is_key = @simp.rewrite_rule(@list.List([key_value]))(
    @bool.spec(term(retcode), @bool.conjunct1(th("switch_argument_rules"))),
  )
  let unequal = @int.arith_rule(term("!(\{key} == int_of_num(5))"))
  let select_target = [
    th("switch_target"), @pair.thm("FST"), @pair.thm("SND"), unequal,
  ]
  let enter = [
    th("cminor_fn_sig"), th("signature_main"), th("sig_args"),
    th("val_has_argtype_list"), th("list_forall2_nil_l"), th("cminor_fn_stackspace"),
    th("cminor_fn_vars"), th("cminor_fn_params"), th("cminor_set_locals"), th("cminor_set_params"),
  ]
  let evaluated_nil = @bool.conjunct1(th("cminor_eval_exprlist_rules"))
  let rules = @bool.conjuncts_rule(th("cminor_step_rules")).to_array()
  let skip = "Cminor_Sskip"
  let path = [
    // Enter main and call the callee.
    (20, main_state(main_body, stop, env0, main_mem), [], [main_alloc] + enter),
    (8, main_state(call, caller, env0, main_mem), [], []),
    (5, "Cminor_Callstate(Internal(\{callee}), NIL, \{saved}, \{main_mem})", [callee_pointer],
      [called, evaluated_nil, th("genv_find_funct"), th("genv_find_funct_ptr"), callee_def,
       th("cminor_funsig"), th("cminor_fn_sig")]),
    // Allocate the callee frame, store 42, and load it into a local.
    (20, callee_state(callee_body, saved, env0, callee_mem), [], [callee_alloc] + enter),
    (8, callee_state(store, "Cminor_Kseq(\{callee_tail}, \{saved})", env0, callee_mem), [], []),
    (4, callee_state(skip, "Cminor_Kseq(\{callee_tail}, \{saved})", env0, after_store),
      [sp_callee, value], [store_address, stored_value, th("mem_storev"), stored] + memory_address),
    (0, callee_state(callee_tail, saved, env0, after_store), [], []),
    (8, callee_state(assign, "Cminor_Kseq(\{return_local}, \{saved})", env0, after_store), [], []),
    (3, callee_state(skip, "Cminor_Kseq(\{return_local}, \{saved})", env42, after_store), [], [loaded_value]),
    (0, callee_state(return_local, saved, env42, after_store), [], []),
    (17, "Cminor_Returnstate(\{value}, \{saved}, \{callee_freed})", [],
      [local_value(sp_callee, after_store), th("cminor_fn_stackspace"), callee_free]),
    (22, main_state(skip, caller, env42, callee_freed), [], []),
    (0, main_state(main_tail, stop, env42, callee_freed), [], []),
    (8, main_state(block, ret, env42, callee_freed), [], []),
    // Match the second switch key. Its exit completes the block.
    (11, main_state(switch_stmt, "Cminor_Kblock(\{ret})", env42, callee_freed), [], []),
    (15, main_state("Cminor_Sexit(0)", "Cminor_Kblock(\{ret})", env42, callee_freed), [value],
      [local_value(sp_main, callee_freed), is_key]),
    (13, main_state(skip, ret, env42, callee_freed), [], []),
    (0, main_state(return_local, stop, env42, callee_freed), [], []),
    (17, final_state, [], [local_value(sp_main, callee_freed), th("cminor_fn_stackspace"), main_free]),
  ]
  let empty = term("(NIL : List[Event])")
  let concat = prove(
    "(NIL : List[Event]) == eapp(NIL, NIL)",
    rw([th("eapp"), @lists.thm("APPEND")]),
  )
  let relation = term("cminor_step")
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
      20 if i == 0 => main_state("cminor_fn_body(\{main})", stop, env0, main_mem)
      20 => callee_state("cminor_fn_body(\{callee})", saved, env0, callee_mem)
      22 => main_state(skip, caller, "cminor_set_optvar(SOME(XH), \{value}, \{env0})", callee_freed)
      17 if i == path.length() - 1 =>
        "Cminor_Returnstate(\{value}, cminor_call_cont(\{stop}), (main_freed : Mem))"
      17 => "Cminor_Returnstate(\{value}, cminor_call_cont(\{saved}), \{callee_freed})"
      15 => main_state(
        "Cminor_Sexit(switch_target(\{key}, 1, \{table}))",
        "Cminor_Kblock(\{ret})", env42, callee_freed,
      )
      _ => target
    }
    let rule_thm = rules[rule]
    let apply_rule = if premises.is_empty() {
      @tactics.match_accept_tac(rule_thm)
    } else {
      seq([@tactics.match_mp_tac(rule_thm)] +
        witnesses.map(w => @tactics.exists_tac(term(w))) + [rw(premises)])
    }
    let selected = prove("cminor_step(\{ge}, \{source}, NIL, \{output})", apply_rule)
    let step = @simp.rewrite_rule(@list.List([
      th("cminor_fn_body"), th("cminor_call_cont"), th("cminor_set_optvar"),
    ] + select_target))(selected)
    let prepend = @bool.ispecl(
      @list.List([relation, env, term(source), empty, term(target), empty, finish, empty]),
      th("smallstep_star_left"),
    )
    run = @bool.mp(@bool.mp(@bool.mp(prepend, step), run), concat)
  }
  let finished = @bool.ispecl(
    @list.List([term(retcode), term("(main_freed : Mem)")]), th("cminor_final_state_rules"),
  )
  let result = term(
    "∃ start : Cminor_state, ∃ finish : Cminor_state, cminor_initial_state(\{program}, start) && smallstep_star(cminor_step, \{ge}, start, NIL, finish) && cminor_final_state(finish, \{retcode})",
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
