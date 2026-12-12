///|
/// Main passes 42 through a local slot and R10. The callee copies it
/// through its allocated stack memory and returns it in R10.
test "a closed LTL program returns 42 after a call and stack accesses" {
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
  let retcode = "integers_repr(int_of_num(42))"
  let value = "Vint(\{retcode})"
  let addr = "Ainstack(integers_zero)"
  let main_code = [
    "Lop(Ointconst(\{retcode}), NIL, R5)",
    "Lsetstack(R5, Local, \{zero}, Tint)",
    "Lgetstack(Local, \{zero}, Tint, R6)",
    "Lop(Omove, [R6], R10)",
    "Lcall(signature_main, INR(XO(XH)))",
    "Lreturn",
  ]
  let callee_code = [
    "Lstore(Mint32, \{addr}, NIL, R10)",
    "Lload(Mint32, \{addr}, NIL, R10)",
    "Lreturn",
  ]
  let block = (code : Array[String], pc : Int) => {
    "[" + code[pc:].to_owned().join(", ") + "]"
  }
  let func = (code : Array[String], size : String) => {
    "Ltl_Mkfunction(signature_main, \{size}, Nodes(Node010(\{block(code, 0)})), XH)"
  }
  let main = func(main_code, zero)
  let callee = func(callee_code, four)
  let program = "(Mkprogram([(XH, Gfun(Internal(\{main}))), (XO(XH), Gfun(Internal(\{callee})))], [XH], XH) : Ltl_program)"
  let ge = "genv_globalenv(\{program})"

  // Resolve both symbols through the project's definition-map theorem.
  let find = (id : String, f : String, name : String) => {
    let glob = "(Gfun(Internal(\{f})) : Globdef[Ltl_fundef, Unit])"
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

  let slot = "S(Local, \{zero}, Tint)"
  let init_regs = "locmap_init(Vundef)"
  let entry_regs = rs => "ltl_undef_regs(destroyed_at_function_entry, ltl_call_regs(\{rs}))"
  let r0 = entry_regs(init_regs)
  let r1 = "locmap_set(R(R5), \{value}, \{r0})"
  let r2 = "locmap_set(\{slot}, \{value}, \{r1})"
  let r3 = "locmap_set(R(R6), \{value}, \{r2})"
  let r4 = "locmap_set(R(R10), \{value}, \{r3})"
  let sp_main = "Vptr((main_sp : Positive), integers_zero)"
  let sp_callee = "Vptr(\{stk}, integers_zero)"
  let root = "(NIL : List[Ltl_stackframe])"
  let stack = "[Ltl_Stackframe(\{main}, \{sp_main}, \{r4}, [Lreturn])]"
  let callee_start_regs = entry_regs(r4)
  let callee_end_regs = "locmap_set(R(R10), \{value}, \{callee_start_regs})"
  let returned_regs = "ltl_return_regs(ltl_parent_locset(\{stack}), \{callee_end_regs})"
  let final_regs = "ltl_return_regs(ltl_parent_locset(\{root}), \{returned_regs})"
  let initial = "Ltl_Callstate(\{root}, Internal(\{main}), \{init_regs}, (init_mem : Mem))"
  let final_state = "Ltl_Returnstate(\{root}, \{final_regs}, (main_freed : Mem))"
  let initially = prove("ltl_initial_state(\{program}, \{initial})", seq([
    @tactics.match_mp_tac(th("ltl_initial_state_rules")),
    @tactics.exists_tac(term("(main_global : Positive)")),
    rw([initialized, th("prog_main"), main_symbol, th("genv_find_funct_ptr"), main_def,
      th("ltl_funsig"), th("ltl_fn_sig")]),
  ]))

  let clobbers = [th("ltl_undef_regs"), th("destroyed_by_op"), th("locmap_gss_reg")]
  let op = clobbers + [th("eval_operation"), th("eval_operation_with_symbols"),
    th("ltl_reglist"), @lists.thm("MAP")]
  let enter = [th("ltl_fn_entrypoint"), th("ltl_fn_code"), th("ptree_get"), th("ptree_get'")]
  let pointer = [th("eval_addressing_Ainstack"), th("ltl_reglist"), @lists.thm("MAP"),
    th("val_offset_ptr"), th("integers_add_zero")]
  let fits = @kernel.eq_mp(
    @equal.sym(reduce("\{zero} + size_chunk(Mint32) <= two_power_nat(64)", [
      th("size_chunk"), th("two_power_nat"),
      @calc_num.num_reduce_conv(term("EXP(2, 64)")),
    ])),
    @int.arith_rule(term("\{zero} + \{four} <= int_of_num(18446744073709551616)")),
  )
  let memory_address = [th("integers_unsigned_zero"), fits]
  let loaded = @drule.match_mp(th("mem_load_store_same"))(stored)
  let entry_value = prove("(\{callee_start_regs})(R(R10)) == \{value}", rw([
    th("destroyed_at_function_entry"), th("ltl_undef_regs"), th("locmap_set"),
    th("loc_diff"), @ind_types.injectivity("loc"), @ind_types.distinctness("loc"),
    @ind_types.distinctness("mreg"),
    th("ltl_call_regs"),
  ]))
  let main_state = "Ltl_State(\{root}, \{main}, \{sp_main}, ltl_fn_entrypoint(\{main}), \{r0}, (main_mem : Mem))"
  let main_block = (pc : Int, regs : String) => {
    "Ltl_Block(\{root}, \{main}, \{sp_main}, \{block(main_code, pc)}, \{regs}, (main_mem : Mem))"
  }
  let callee_block = (pc : Int, regs : String, memory : String) => {
    "Ltl_Block(\{stack}, \{callee}, \{sp_callee}, \{block(callee_code, pc)}, \{regs}, \{memory})"
  }
  let rules = @bool.conjuncts_rule(th("ltl_step_rules")).to_array()
  let path = [
    // Enter main and round-trip through the local stack slot.
    (13, main_state, [], [main_alloc, th("ltl_fn_stacksize")]),
    (0, main_block(0, r0), [], enter),
    (1, main_block(1, r1), [value], op),
    (4, main_block(2, r2), [], [th("ltl_undef_regs"), th("destroyed_by_setstack"), th("locmap_gss_reg")]),
    (3, main_block(3, r3), [], [th("ltl_undef_regs"), th("ltl_destroyed_by_getstack"),
      th("locmap_gss"), th("chunk_of_type"), th("val_load_result")]),
    (1, main_block(4, r4), [value], op),
    // Resolve the call and enter the callee's block.
    (6, "Ltl_Callstate(\{stack}, Internal(\{callee}), \{r4}, (main_mem : Mem))", [],
      [th("ltl_find_function"), callee_symbol, th("genv_find_funct_ptr"),
        callee_def, th("ltl_funsig"), th("ltl_fn_sig")]),
    (13, "Ltl_State(\{stack}, \{callee}, \{sp_callee}, ltl_fn_entrypoint(\{callee}), \{callee_start_regs}, \{mem})", [],
      [callee_alloc, th("ltl_fn_stacksize")]),
    (0, callee_block(0, callee_start_regs, mem), [], enter),
    // Use the callee's allocated memory, then return through both frames.
    (5, callee_block(1, callee_start_regs, after_store), [sp_callee],
      pointer + memory_address + [th("mem_storev"), stored, entry_value,
        th("destroyed_by_store"), th("ltl_undef_regs")]),
    (2, callee_block(2, callee_end_regs, after_store), [sp_callee, value],
      pointer + memory_address + [th("mem_loadv"), loaded, th("val_load_result"),
        th("destroyed_by_load"), th("ltl_undef_regs")]),
    (12, "Ltl_Returnstate(\{stack}, \{returned_regs}, (callee_freed : Mem))", [],
      [th("ltl_fn_stacksize"), callee_free]),
    (15, "Ltl_Block(\{root}, \{main}, \{sp_main}, [Lreturn], \{returned_regs}, (callee_freed : Mem))", [], []),
    (12, final_state, [], [th("ltl_fn_stacksize"), main_free]),
  ]
  let empty = term("(NIL : List[Event])")
  let concat = prove(
    "(NIL : List[Event]) == eapp(NIL, NIL)",
    rw([th("eapp"), @lists.thm("APPEND")]),
  )
  let relation = term("ltl_step")
  let env = term(ge)
  let finish = term(final_state)
  let mut run = @simp.rewrite_rule(@list.List([th("e0")]))(
    @bool.ispecl(@list.List([relation, env, finish]), th("smallstep_star_refl")),
  )
  for i = path.length() - 1; i >= 0; i = i - 1 {
    let (rule, target, witnesses, premises) = path[i]
    let source = if i == 0 { initial } else { path[i - 1].1 }
    let apply_rule = if rule == 15 {
      @tactics.match_accept_tac(rules[rule])
    } else {
      seq([@tactics.match_mp_tac(rules[rule])] +
        witnesses.map(w => @tactics.exists_tac(term(w))) + [rw(premises)])
    }
    let step = prove(
      "ltl_step(\{ge}, \{source}, NIL, \{target})",
      apply_rule,
    )
    let prepend = @bool.ispecl(
      @list.List([relation, env, term(source), empty, term(target), empty, finish, empty]),
      th("smallstep_star_left"),
    )
    run = @bool.mp(@bool.mp(@bool.mp(prepend, step), run), concat)
  }
  let finished = prove("ltl_final_state(\{final_state}, \{retcode})", seq([
    @tactics.match_mp_tac(th("ltl_final_state_rules")),
    rw([th("signature_main"), th("loc_result"), th("proj_sig_res"), th("sig_res"),
      th("proj_xtype"), th("map_rpair"), th("locmap_getpair"), th("ltl_return_regs"),
      th("is_callee_save"), th("locmap_gss_reg")]),
  ]))
  let result = term(
    "∃ start : Ltl_state, ∃ finish : Ltl_state, ltl_initial_state(\{program}, start) && smallstep_star(ltl_step, \{ge}, start, NIL, finish) && ltl_final_state(finish, \{retcode})",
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
