// Kernel-checked run of CompCert's Csharpminor small-step semantics.
// See csharpminor.mbt for the license.

///|
/// The callee stores its parameter in a local block and reloads it into a
/// temporary. Main returns the result through the matching switch case.
test "a closed Csharpminor program returns 42 after a call, local memory access and switch" {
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
  let key = "int_of_num(42)"
  let retcode = "(word(42) : Word[32])"
  let value = "Vint(\{retcode})"
  let temp = "XO(XH)"
  let param = "XI(XH)"
  let literal = "Csharpminor_Econst(Csharpminor_Ointconst(\{retcode}))"
  let addr = "Csharpminor_Eaddrof(XH)"
  let callee_symbol_expr = "Csharpminor_Eaddrof(XO(XH))"
  let temp_expr = "Csharpminor_Evar(\{temp})"
  let param_expr = "Csharpminor_Evar(\{param})"
  let return_temp = "Csharpminor_Sreturn(SOME(\{temp_expr}))"
  let skip = "Csharpminor_Sskip"
  let wrong_case = "Csharpminor_Sreturn(SOME(Csharpminor_Econst(Csharpminor_Ointconst(word(5)))))"
  let cases = "Csharpminor_LScons(SOME(int_of_num(5)), \{wrong_case}, Csharpminor_LScons(NONE, Csharpminor_Sreturn(NONE), Csharpminor_LScons(SOME(\{key}), \{return_temp}, Csharpminor_LSnil)))"
  let switch_stmt = "Csharpminor_Sswitch(false, \{temp_expr}, \{cases})"
  let callee_sig = "Mksignature([Xint], Xint, cc_default)"
  let call = "Csharpminor_Scall(SOME(\{temp}), \{callee_sig}, \{callee_symbol_expr}, [\{literal}])"
  let main_body = "Csharpminor_Sseq(\{call}, \{switch_stmt})"
  let store = "Csharpminor_Sstore(Mint32, \{addr}, \{param_expr})"
  let load = "Csharpminor_Eload(Mint32, \{addr})"
  let set = "Csharpminor_Sset(\{temp}, \{load})"
  let callee_tail = "Csharpminor_Sseq(\{set}, \{return_temp})"
  let callee_body = "Csharpminor_Sseq(\{store}, \{callee_tail})"
  let main = "Csharpminor_Mkfunction(signature_main, NIL, NIL, [\{temp}], \{main_body})"
  let callee = "Csharpminor_Mkfunction(\{callee_sig}, [\{param}], [(XH, \{four})], [\{temp}], \{callee_body})"
  let program = "(Mkprogram([(XH, Gfun(Internal(\{main}))), (XO(XH), Gfun(Internal(\{callee})))], [XH], XH) : Csharpminor_program)"
  let ge = "genv_globalenv(\{program})"

  // Resolve both symbols through the project's definition-map theorem.
  let find = (id : String, f : String, name : String) => {
    let glob = "(Gfun(Internal(\{f})) : Globdef[Csharpminor_fundef, Unit])"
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
  let init_mem = "(init_mem : Mem)"
  let (callee_alloc, callee_range) = alloc(init_mem, four, "callee_mem", "local_block")
  let mem = "(callee_mem : Mem)"
  let block = "(local_block : Positive)"
  let aligned = @int.integer_rule(term("∀ n : Int, divides(n, \{zero})"))
  let writable = prove(
    "mem_valid_access(\{mem}, Mint32, \{block}, \{zero}, Writable)",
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
    "mem_range_perm(\{after_store}, \{block}, \{zero}, \{four}, Cur, Freeable)",
    seq([
      rw([th("mem_range_perm"), th("mem_perm"), store_access]),
      @tactics.accept_tac(@simp.rewrite_rule(range_definitions)(callee_range)),
    ]),
  )
  let callee_free = choose("callee_freed", @drule.match_mp(th("mem_range_perm_free"))(stored_range))
  let callee_freed = "(callee_freed : Mem)"
  let local_pointer = "Vptr(\{block}, integers_zero)"
  let empty_env = "csharpminor_empty_env"
  let local_env = "ptree_set(XH, (\{block}, \{four}), \{empty_env})"
  let temp_undef = "(ptree_set(\{temp}, Vundef, ptree_empty) : Csharpminor_temp_env)"
  let temp_bound = "ptree_set(\{param}, \{value}, \{temp_undef})"
  let main_temp = "ptree_set(\{temp}, \{value}, \{temp_undef})"
  let callee_temp = "ptree_set(\{temp}, \{value}, \{temp_bound})"
  let stop = "Csharpminor_Kstop"
  let caller = "Csharpminor_Kseq(\{switch_stmt}, \{stop})"
  let saved = "Csharpminor_Kcall(SOME(\{temp}), \{main}, \{empty_env}, \{temp_undef}, \{caller})"
  let main_state = (stmt : String, k : String, temps : String, memory : String) => {
    "Csharpminor_State(\{main}, \{stmt}, \{k}, \{empty_env}, \{temps}, \{memory})"
  }
  let callee_state = (stmt : String, k : String, temps : String, memory : String) => {
    "Csharpminor_State(\{callee}, \{stmt}, \{k}, \{local_env}, \{temps}, \{memory})"
  }
  let initial = "Csharpminor_Callstate(Internal(\{main}), NIL, \{stop}, \{init_mem})"
  let final_state = "Csharpminor_Returnstate(\{value}, \{stop}, \{callee_freed})"
  let initially = prove("csharpminor_initial_state(\{program}, \{initial})", seq([
    @tactics.match_mp_tac(th("csharpminor_initial_state_rules")),
    @tactics.exists_tac(term("(main_global : Positive)")),
    rw([initialized, th("prog_main"), main_symbol, th("genv_find_funct_ptr"), main_def,
      th("csharpminor_funsig"), th("csharpminor_fn_sig")]),
  ]))

  let allocation = @bool.conjuncts_rule(th("csharpminor_alloc_variables_rules")).to_array()
  let allocated_locals = prove(
    "csharpminor_alloc_variables(\{empty_env}, \{init_mem}, [(XH, \{four})], \{local_env}, \{mem})",
    seq([
      @tactics.match_mp_tac(allocation[1]),
      @tactics.exists_tac(term(mem)),
      @tactics.exists_tac(term(block)),
      rw([callee_alloc, allocation[0]]),
    ]),
  )
  let free_list = [
    th("csharpminor_blocks_of_env"), th("csharpminor_empty_env"),
    th("ptree_empty"), th("ptree_elements"), @lists.thm("MAP"),
    th("mem_free_list"),
  ]
  let free_local = prove(
    "mem_free_list(\{after_store}, csharpminor_blocks_of_env(\{local_env})) == SOME(\{callee_freed})",
    rw(free_list + [
      th("ptree_set"), th("ptree_set0"), th("ptree_xelements'"), th("prev"), th("prev_append"),
      th("csharpminor_block_of_binding"), callee_free,
    ]),
  )

  let expression_rules = @bool.conjuncts_rule(th("csharpminor_eval_expr_rules")).to_array()
  let addr_rules = @bool.conjuncts_rule(th("csharpminor_eval_var_addr_rules")).to_array()
  let list_rules = @bool.conjuncts_rule(th("csharpminor_eval_exprlist_rules")).to_array()
  let expression = (e : String, temps : String, memory : String, expr : String, result : String) => {
    "csharpminor_eval_expr(\{ge}, \{e}, \{temps}, \{memory}, \{expr}, \{result})"
  }
  let callee_pointer = "Vptr((callee_global : Positive), integers_zero)"
  let called = prove(
    expression(empty_env, temp_undef, init_mem, callee_symbol_expr, callee_pointer),
    seq([
      @tactics.match_mp_tac(expression_rules[1]),
      @tactics.match_mp_tac(addr_rules[1]),
      rw([th("csharpminor_empty_env"), th("ptree_gempty"), callee_symbol]),
    ]),
  )
  let argument = prove(expression(empty_env, temp_undef, init_mem, literal, value), seq([
    @tactics.match_mp_tac(expression_rules[2]), rw([th("csharpminor_eval_constant")]),
  ]))
  let arguments = prove(
    "csharpminor_eval_exprlist(\{ge}, \{empty_env}, \{temp_undef}, \{init_mem}, [\{literal}], [\{value}])",
    seq([@tactics.match_mp_tac(list_rules[1]), rw([argument, list_rules[0]])]),
  )
  let stored_value = prove(expression(local_env, temp_bound, mem, param_expr, value), seq([
    @tactics.match_mp_tac(expression_rules[0]), rw([th("ptree_gss")]),
  ]))
  let eval_local_address = (memory : String) => prove(
    expression(local_env, temp_bound, memory, addr, local_pointer),
    seq([
      @tactics.match_mp_tac(expression_rules[1]),
      @tactics.match_mp_tac(addr_rules[0]),
      @tactics.exists_tac(term(four)),
      rw([th("ptree_gss")]),
    ]),
  )
  let store_address = eval_local_address(mem)
  let load_address = eval_local_address(after_store)
  let fits = @kernel.eq_mp(
    @equal.sym(reduce("\{zero} + size_chunk(Mint32) <= two_power_nat(64)", [
      th("size_chunk"), th("two_power_nat"),
      @calc_num.num_reduce_conv(term("EXP(2, 64)")),
    ])),
    @int.arith_rule(term("\{zero} + \{four} <= int_of_num(18446744073709551616)")),
  )
  let memory_address = [th("integers_unsigned_zero"), fits]
  let loaded = @drule.match_mp(th("mem_load_store_same"))(stored)
  let loaded_value = prove(expression(local_env, temp_bound, after_store, load, value), seq([
    @tactics.match_mp_tac(expression_rules[5]), @tactics.exists_tac(term(local_pointer)),
    rw([load_address, th("mem_loadv"), loaded, th("val_load_result")] + memory_address),
  ]))
  let temp_value = (e : String, temps : String, memory : String) => prove(
    expression(e, temps, memory, temp_expr, value),
    seq([@tactics.match_mp_tac(expression_rules[0]), rw([th("ptree_gss")])]),
  )
  let main_value = temp_value(empty_env, main_temp, callee_freed)
  let callee_value = temp_value(local_env, callee_temp, after_store)
  let key_value = prove("integers_unsigned(\{retcode}) == \{key}", seq([
    rw([th("integers_unsigned")]), @tactics.conv_tac(@words.word_reduce_conv),
  ]))
  let is_key = @simp.rewrite_rule(@list.List([key_value]))(
    @bool.spec(term(retcode), @bool.conjunct1(th("switch_argument_rules"))),
  )
  let select_case = [
    th("csharpminor_select_switch"), th("csharpminor_select_switch_case"),
    th("csharpminor_seq_of_lbl_stmt"), @int.arith_rule(term("!(int_of_num(5) == \{key})")),
  ]
  let typed_arguments = prove("val_has_argtype_list([\{value}], [Xint])", seq([
    rw([th("val_has_argtype_list")]),
    @tactics.match_mp_tac(@bool.conjunct2(th("list_forall2_rules"))),
    rw([th("val_has_argtype"), th("list_forall2_nil_l")]),
  ]))
  let disjoint = prove("list_disjoint([\{param}], [\{temp}])", seq([
    rw([th("list_disjoint"), @lists.thm("MEM")]),
    @meson.meson_tac(@list.List([@ind_types.distinctness("positive")])),
  ]))
  let enter = [
    th("csharpminor_fn_sig"), th("signature_main"), th("sig_args"),
    th("csharpminor_fn_params"), th("csharpminor_fn_vars"), th("csharpminor_fn_temps"),
    th("list_norepet_nil_iff"), th("list_norepet_cons_iff"), @lists.thm("MAP"),
    @pair.thm("FST"), @lists.thm("MEM"), disjoint,
    th("csharpminor_create_undef_temps"), th("csharpminor_bind_parameters"),
  ]
  let empty_disjoint = prove("list_disjoint(NIL, [\{temp}])", rw([th("list_disjoint"), @lists.thm("MEM")]))
  let rules = @bool.conjuncts_rule(th("csharpminor_step_rules")).to_array()
  let store_cont = "Csharpminor_Kseq(\{callee_tail}, \{saved})"
  let set_cont = "Csharpminor_Kseq(\{return_temp}, \{saved})"
  let switch_body = "Csharpminor_Sseq(\{return_temp}, \{skip})"
  let path = [
    // Enter main and pass 42 to the callee.
    (19, main_state(main_body, stop, temp_undef, init_mem), [],
      [allocation[0], empty_disjoint, th("val_has_argtype_list"), th("list_forall2_nil_l")] + enter),
    (7, main_state(call, caller, temp_undef, init_mem), [], []),
    (5, "Csharpminor_Callstate(Internal(\{callee}), [\{value}], \{saved}, \{init_mem})", [callee_pointer],
      [called, arguments, th("genv_find_funct"), th("genv_find_funct_ptr"), callee_def,
       th("csharpminor_funsig"), th("csharpminor_fn_sig")]),
    // Allocate the local block, bind the parameter, and store and reload it.
    (19, callee_state(callee_body, saved, temp_bound, mem), [], [allocated_locals, typed_arguments] + enter),
    (7, callee_state(store, store_cont, temp_bound, mem), [], []),
    (4, callee_state(skip, store_cont, temp_bound, after_store),
      [local_pointer, value], [store_address, stored_value, th("mem_storev"), stored] + memory_address),
    (0, callee_state(callee_tail, saved, temp_bound, after_store), [], []),
    (7, callee_state(set, set_cont, temp_bound, after_store), [], []),
    (3, callee_state(skip, set_cont, callee_temp, after_store), [], [loaded_value]),
    (0, callee_state(return_temp, saved, callee_temp, after_store), [], []),
    (16, "Csharpminor_Returnstate(\{value}, \{saved}, \{callee_freed})", [], [callee_value, free_local]),
    (21, main_state(skip, caller, main_temp, callee_freed), [], []),
    (0, main_state(switch_stmt, stop, main_temp, callee_freed), [], []),
    // Skip the first case and default, then return from the matching case.
    (14, main_state(switch_body, stop, main_temp, callee_freed), [value], [main_value, is_key]),
    (7, main_state(return_temp, "Csharpminor_Kseq(\{skip}, \{stop})", main_temp, callee_freed), [], []),
    (16, final_state, [], [main_value] + free_list),
  ]
  let empty = term("(NIL : List[Event])")
  let concat = prove(
    "(NIL : List[Event]) == eapp(NIL, NIL)",
    rw([th("eapp"), @lists.thm("APPEND")]),
  )
  let relation = term("csharpminor_step")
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
      19 if i == 0 => main_state("csharpminor_fn_body(\{main})", stop, temp_undef, init_mem)
      19 => callee_state("csharpminor_fn_body(\{callee})", saved, temp_bound, mem)
      21 => main_state(skip, caller, "cminor_set_optvar(SOME(\{temp}), \{value}, \{temp_undef})", callee_freed)
      16 if i == path.length() - 1 =>
        "Csharpminor_Returnstate(\{value}, csharpminor_call_cont(Csharpminor_Kseq(\{skip}, \{stop})), \{callee_freed})"
      16 => "Csharpminor_Returnstate(\{value}, csharpminor_call_cont(\{saved}), \{callee_freed})"
      14 => main_state("csharpminor_seq_of_lbl_stmt(csharpminor_select_switch(\{key}, \{cases}))", stop, main_temp, callee_freed)
      _ => target
    }
    let rule_thm = rules[rule]
    let apply_rule = if premises.is_empty() {
      @tactics.match_accept_tac(rule_thm)
    } else {
      seq([@tactics.match_mp_tac(rule_thm)] +
        witnesses.map(w => @tactics.exists_tac(term(w))) + [rw(premises)])
    }
    let selected = prove("csharpminor_step(\{ge}, \{source}, NIL, \{output})", apply_rule)
    let step = @simp.rewrite_rule(@list.List([
      th("csharpminor_fn_body"), th("csharpminor_call_cont"), th("cminor_set_optvar"),
    ] + select_case))(selected)
    let prepend = @bool.ispecl(
      @list.List([relation, env, term(source), empty, term(target), empty, finish, empty]),
      th("smallstep_star_left"),
    )
    run = @bool.mp(@bool.mp(@bool.mp(prepend, step), run), concat)
  }
  let finished = @bool.ispecl(
    @list.List([term(retcode), term("(callee_freed : Mem)")]), th("csharpminor_final_state_rules"),
  )
  let result = term(
    "∃ start : Csharpminor_state, ∃ finish : Csharpminor_state, csharpminor_initial_state(\{program}, start) && smallstep_star(csharpminor_step, \{ge}, start, NIL, finish) && csharpminor_final_state(finish, \{retcode})",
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
