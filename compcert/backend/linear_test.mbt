///|
/// Main jumps over an early return, passes 42 through a local slot,
/// and branches to the call only if R10 holds 42. The callee copies
/// the value through its allocated stack memory and returns it in R10.
test "Linear and its Stacking translation return 42 after branches, a call and stack accesses" {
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
  let body_label = "XO(XH)"
  let call_label = "XI(XH)"
  let condition = "Ccompimm(Ceq, \{retcode})"
  let main_code = [
    "Linear_Llabel(XH)",
    "Linear_Lgoto(\{body_label})",
    "Linear_Lreturn",
    "Linear_Llabel(\{body_label})",
    "Linear_Lop(Ointconst(\{retcode}), NIL, R5)",
    "Linear_Lsetstack(R5, Local, \{zero}, Tint)",
    "Linear_Lgetstack(Local, \{zero}, Tint, R6)",
    "Linear_Lop(Omove, [R6], R10)",
    "Linear_Lcond(\{condition}, [R10], \{call_label})",
    "Linear_Lreturn",
    "Linear_Llabel(\{call_label})",
    "Linear_Lcall(signature_main, INR(XO(XH)))",
    "Linear_Lreturn",
  ]
  let callee_code = [
    "Linear_Lstore(Mint32, \{addr}, NIL, R10)",
    "Linear_Lload(Mint32, \{addr}, NIL, R10)",
    "Linear_Lreturn",
  ]
  let suffix = (code : Array[String], pc : Int) => {
    "[" + code[pc:].to_owned().join(", ") + "]"
  }
  let func = (code : Array[String], size : String) => {
    "Linear_Mkfunction(signature_main, \{size}, \{suffix(code, 0)})"
  }
  let main = func(main_code, zero)
  let callee = func(callee_code, four)
  let program = "(Mkprogram([(XH, Gfun(Internal(\{main}))), (XO(XH), Gfun(Internal(\{callee})))], [XH], XH) : Linear_program)"
  let ge = "genv_globalenv(\{program})"

  // Resolve both symbols through the project's definition-map theorem.
  let find = (id : String, f : String, name : String) => {
    let glob = "(Gfun(Internal(\{f})) : Globdef[Linear_fundef, Unit])"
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
  let root = "(NIL : List[Linear_stackframe])"
  let stack = "[Linear_Stackframe(\{main}, \{sp_main}, \{r4}, [Linear_Lreturn])]"
  let callee_start_regs = entry_regs(r4)
  let callee_end_regs = "locmap_set(R(R10), \{value}, \{callee_start_regs})"
  let returned_regs = "ltl_return_regs(linear_parent_locset(\{stack}), \{callee_end_regs})"
  let final_regs = "ltl_return_regs(linear_parent_locset(\{root}), \{returned_regs})"
  let initial = "Linear_Callstate(\{root}, Internal(\{main}), \{init_regs}, (init_mem : Mem))"
  let final_state = "Linear_Returnstate(\{root}, \{final_regs}, (main_freed : Mem))"
  let initially = prove("linear_initial_state(\{program}, \{initial})", seq([
    @tactics.match_mp_tac(th("linear_initial_state_rules")),
    @tactics.exists_tac(term("(main_global : Positive)")),
    rw([initialized, th("prog_main"), main_symbol, th("genv_find_funct_ptr"), main_def,
      th("linear_funsig"), th("linear_fn_sig")]),
  ]))

  let clobbers = [th("ltl_undef_regs"), th("destroyed_by_op"), th("locmap_gss_reg")]
  let op = clobbers + [th("eval_operation"), th("eval_operation_with_symbols"),
    th("ltl_reglist"), @lists.thm("MAP")]
  let labels = [th("linear_fn_code"), th("linear_find_label"), th("linear_is_label"),
    @ind_types.distinctness("positive")]
  let branch = [th("eval_condition"), th("ltl_reglist"), @lists.thm("MAP"),
    th("locmap_gss_reg"), th("val_cmp_bool"), th("integers_cmp"), th("integers_eq"),
    th("destroyed_by_cond"), th("ltl_undef_regs")]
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
  let main_state = (pc : Int, regs : String) => {
    "Linear_State(\{root}, \{main}, \{sp_main}, \{suffix(main_code, pc)}, \{regs}, (main_mem : Mem))"
  }
  let callee_state = (pc : Int, regs : String, memory : String) => {
    "Linear_State(\{stack}, \{callee}, \{sp_callee}, \{suffix(callee_code, pc)}, \{regs}, \{memory})"
  }
  let rules = @bool.conjuncts_rule(th("linear_step_rules")).to_array()
  // Specialize the entry rule so its fn_code projection reduces to a
  // concrete suffix before matching the destination state.
  let enter = (frames : String, f : String) => {
    @simp.rewrite_rule(@list.List([th("linear_fn_code")]))(
      @bool.specl(@list.List([term(ge), term(frames), term(f)]), rules[14]),
    )
  }
  let path = [
    // Enter main, step over the entry label and jump to the body.
    (enter(root, main), main_state(0, r0), [], [main_alloc, th("linear_fn_stacksize")]),
    (rules[8], main_state(1, r0), [], []),
    (rules[9], main_state(4, r0), [], labels),
    // Round-trip through the local stack slot, then take the true branch.
    (rules[2], main_state(5, r1), [value], op),
    (rules[1], main_state(6, r2), [], [th("ltl_undef_regs"), th("destroyed_by_setstack"), th("locmap_gss_reg")]),
    (rules[0], main_state(7, r3), [], [th("ltl_undef_regs"), th("ltl_destroyed_by_getstack"),
      th("locmap_gss"), th("chunk_of_type"), th("val_load_result")]),
    (rules[2], main_state(8, r4), [value], op),
    (rules[10], main_state(11, r4), [], branch + labels),
    // Resolve the call and enter the callee.
    (rules[5], "Linear_Callstate(\{stack}, Internal(\{callee}), \{r4}, (main_mem : Mem))", [],
      [th("linear_find_function"), callee_symbol, th("genv_find_funct_ptr"),
        callee_def, th("linear_funsig"), th("linear_fn_sig")]),
    (enter(stack, callee), callee_state(0, callee_start_regs, mem), [],
      [callee_alloc, th("linear_fn_stacksize")]),
    // Use the callee's allocated memory, then return through both frames.
    (rules[4], callee_state(1, callee_start_regs, after_store), [sp_callee],
      pointer + memory_address + [th("mem_storev"), stored, entry_value,
        th("destroyed_by_store"), th("ltl_undef_regs")]),
    (rules[3], callee_state(2, callee_end_regs, after_store), [sp_callee, value],
      pointer + memory_address + [th("mem_loadv"), loaded, th("val_load_result"),
        th("destroyed_by_load"), th("ltl_undef_regs")]),
    (rules[13], "Linear_Returnstate(\{stack}, \{returned_regs}, (callee_freed : Mem))", [],
      [th("linear_fn_stacksize"), callee_free]),
    (rules[16], "Linear_State(\{root}, \{main}, \{sp_main}, [Linear_Lreturn], \{returned_regs}, (callee_freed : Mem))", [], []),
    (rules[13], final_state, [], [th("linear_fn_stacksize"), main_free]),
  ]
  let empty = term("(NIL : List[Event])")
  let concat = prove(
    "(NIL : List[Event]) == eapp(NIL, NIL)",
    rw([th("eapp"), @lists.thm("APPEND")]),
  )
  let relation = term("linear_step")
  let env = term(ge)
  let finish = term(final_state)
  let mut run = @simp.rewrite_rule(@list.List([th("e0")]))(
    @bool.ispecl(@list.List([relation, env, finish]), th("smallstep_star_refl")),
  )
  for i = path.length() - 1; i >= 0; i = i - 1 {
    let (rule, target, witnesses, premises) = path[i]
    let source = if i == 0 { initial } else { path[i - 1].1 }
    let apply_rule = if premises.is_empty() {
      @tactics.match_accept_tac(rule)
    } else {
      seq([@tactics.match_mp_tac(rule)] +
        witnesses.map(w => @tactics.exists_tac(term(w))) + [rw(premises)])
    }
    let step = prove(
      "linear_step(\{ge}, \{source}, NIL, \{target})",
      apply_rule,
    )
    let prepend = @bool.ispecl(
      @list.List([relation, env, term(source), empty, term(target), empty, finish, empty]),
      th("smallstep_star_left"),
    )
    run = @bool.mp(@bool.mp(@bool.mp(prepend, step), run), concat)
  }
  let finished = prove("linear_final_state(\{final_state}, \{retcode})", seq([
    @tactics.match_mp_tac(th("linear_final_state_rules")),
    rw([th("signature_main"), th("loc_result"), th("proj_sig_res"), th("sig_res"),
      th("proj_xtype"), th("map_rpair"), th("locmap_getpair"), th("ltl_return_regs"),
      th("is_callee_save"), th("locmap_gss_reg")]),
  ]))
  // Type-check both bodies and specialize preservation to the actual
  // execution. The final judgment also records the outgoing-slot invariant.
  let check = lineartyping_eval(lineartyping_function_rules())
  let bodies = [main, callee].map(f =>
    prove("lineartyping_wt_function(\{f})", @tactics.conv_tac(check)))
  let typed = prove("lineartyping_wt_program(\{program})", seq([
    rw([th("lineartyping_wt_program"), th("prog_defs"), @lists.thm("MEM"), @pair.thm("PAIR_EQ"),
      @ind_types.injectivity("globdef")]),
    @tactics.repeat_tac(@tactics.strip_tac),
    @simp.asm_rewrite_tac(@list.List([th("lineartyping_wt_fundef")] + bodies)),
  ]))
  let initial_wt = @drule.match_mp(@drule.match_mp(th("lineartyping_wt_initial_state"))(typed))(initially)
  let preserves = @drule.match_mp(th("lineartyping_star_type_preservation"))(typed)
  let final_wt = @bool.mp(@drule.match_mp(preserves)(run), initial_wt)
  let result = term(
    "∃ start : Linear_state, ∃ finish : Linear_state, linear_initial_state(\{program}, start) && smallstep_star(linear_step, \{ge}, start, NIL, finish) && linear_final_state(finish, \{retcode}) && lineartyping_wt_state(finish)",
  )
  let (start, tail) = @basics.dest_exists(result)
  let call = term(initial)
  let mut proof = @bool.exists_rule(result, call, @bool.exists_rule(
    @kernel.vsubst(@list.List([(call, start)]), tail),
    finish,
    @bool.conj(initially, @bool.conj(run, @bool.conj(finished, final_wt))),
  ))
  for i = witnesses.length() - 1; i >= 0; i = i - 1 {
    let (witness, exists) = witnesses[i]
    proof = @bool.choose_rule(witness, exists, proof)
  }
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  stacking_check_run(program, main, callee, retcode, proof)
}
