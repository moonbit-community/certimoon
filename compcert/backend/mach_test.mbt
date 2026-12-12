///|
/// Main stores 42 in its frame and reads it back to select the call branch.
/// The callee follows its frame link, loads 42 from main's frame into R10,
/// and returns. The return-address relation is always true. The call saves
/// offset 8 in the caller's function block as its return address.
test "a closed Mach program returns 42 through linked stack frames" {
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
  let zero = "int_of_num(0)"
  let eight = "int_of_num(8)"
  let sixteen = "int_of_num(16)"
  let main_size = "int_of_num(24)"
  let callee_size = sixteen
  let word_offset = ofs => "(integers_repr(\{ofs}) : Word[64])"
  let link_ofs = "(integers_zero : Word[64])"
  let ra_ofs = word_offset(eight)
  let data_ofs = word_offset(sixteen)
  let rao = "((f : Mach_function) => (c : Mach_code) => (ofs : Word[64]) => T)"
  let retcode = "(integers_repr(int_of_num(42)) : Word[32])"
  let value = "Vint(\{retcode})"
  let body_label = "XO(XH)"
  let call_label = "XI(XH)"
  let condition = "Ccompimm(Ceq, \{retcode})"
  let main_code = [
    "Mach_Mlabel(XH)",
    "Mach_Mgoto(\{body_label})",
    "Mach_Mreturn",
    "Mach_Mlabel(\{body_label})",
    "Mach_Mop(Ointconst(\{retcode}), NIL, R5)",
    "Mach_Msetstack(R5, \{data_ofs}, Tint)",
    "Mach_Mgetstack(\{data_ofs}, Tint, R6)",
    "Mach_Mcond(\{condition}, [R6], \{call_label})",
    "Mach_Mreturn",
    "Mach_Mlabel(\{call_label})",
    "Mach_Mcall(signature_main, INR(XO(XH)))",
    "Mach_Mreturn",
  ]
  let callee_code = [
    "Mach_Mgetparam(\{data_ofs}, Tint, R10)",
    "Mach_Mreturn",
  ]
  let suffix = (code : Array[String], pc : Int) => {
    "[" + code[pc:].to_owned().join(", ") + "]"
  }
  let func = (code : Array[String], size : String) => {
    "Mach_Mkfunction(signature_main, \{suffix(code, 0)}, \{size}, \{link_ofs}, \{ra_ofs})"
  }
  let main = func(main_code, main_size)
  let callee = func(callee_code, callee_size)
  let program = "(Mkprogram([(XH, Gfun(Internal(\{main}))), (XO(XH), Gfun(Internal(\{callee})))], [XH], XH) : Mach_program)"
  let ge = "genv_globalenv(\{program})"
  let main_block = "(main_global : Positive)"
  let callee_block = "(callee_global : Positive)"

  // Resolve both symbols through the project's definition-map theorem.
  let find = (id : String, f : String, name : String) => {
    let glob = "(Gfun(Internal(\{f})) : Globdef[Mach_fundef, Unit])"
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
  let main_stk = "(main_stk : Positive)"
  let callee_stk = "(callee_stk : Positive)"
  let sp_main = "Vptr(\{main_stk}, \{link_ofs})"
  let sp_callee = "Vptr(\{callee_stk}, \{link_ofs})"
  let ra = "Vptr(\{main_block}, \{ra_ofs})"
  let return_code = "[Mach_Mreturn]"
  let root = "(NIL : List[Mach_stackframe])"
  let stack = "[Mach_Stackframe(\{main_block}, \{sp_main}, \{ra}, \{return_code})]"

  let int_reduce = @tactics.conv_tac(@int.int_reduce_conv)
  let specialize = (rule : @kernel.Thm, args : Array[String]) => {
    @bool.specl(@list.List(args.map(term)), rule) catch {
      e => raise Failure("specializing " + @common.show(@kernel.concl(rule)) +
        " with " + args.join(", ") + ": " + e.to_string())
    }
  }
  let mp = (name : String, premise : @kernel.Thm) => @drule.match_mp(th(name))(premise)
  let range_def = th("mem_range_perm")
  let range = (memory : String, stk : String, size : String) => {
    "mem_range_perm(\{memory}, \{stk}, \{zero}, \{size}, Cur, Freeable)"
  }
  let range_at = (freeable : @kernel.Thm, ofs : String) => {
    specialize(@simp.rewrite_rule(@list.List([range_def]))(freeable), [ofs])
  }

  // Store into a subrange of an allocated frame and carry its permissions
  // forward. Memory stays abstract throughout the run.
  let store = (memory : String, stk : String, size : String, freeable : @kernel.Thm,
               chunk : String, ofs : String, v : String, output : String) => {
    let writable = prove(
      "mem_valid_access(\{memory}, \{chunk}, \{stk}, \{ofs}, Writable)",
      seq([
        @tactics.match_mp_tac(th("mem_valid_access_freeable_any")),
        rw([th("mem_valid_access"), range_def, th("size_chunk"), th("align_chunk"),
          th("archi_align_int64")]),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([
            @tactics.x_gen_tac(term("(byte_ofs : Int)")), @tactics.disch_tac,
            @tactics.match_mp_tac(range_at(freeable, "(byte_ofs : Int)")),
            @int.asm_arith_tac,
          ]),
          seq([
            rw([@int.thm("int_divides")]),
            @tactics.exists_tac(term("div(\{ofs}, align_chunk(\{chunk}))")),
            rw([th("align_chunk"), th("archi_align_int64")]),
            int_reduce,
          ]),
        ])),
      ]),
    )
    let stored = choose(output, specialize(mp("mem_valid_access_store", writable), [v]))
    let mem = "(\{output} : Mem)"
    let perm_defs = @list.List([range_def, th("mem_perm")])
    let stored_range = prove(range(mem, stk, size), seq([
      rw([range_def, th("mem_perm"), mp("mem_store_access", stored)]),
      @tactics.accept_tac(@simp.rewrite_rule(perm_defs)(freeable)),
    ]))
    (stored, stored_range, mem)
  }
  let load_same = (stored : @kernel.Thm, ty : String, v : String) => {
    let typed = prove("val_has_type(\{v}, \{ty})", rw([
      th("Vptr_has_type"), th("Vnullptr_has_type"), th("val_has_type"),
    ]))
    let result = mp("load_result_same", typed)
    let load_result = @simp.rewrite_rule(@list.List([
      th("tptr"), th("archi_ptr64"), th("chunk_of_type"),
    ]))(result)
    @simp.rewrite_rule(@list.List([load_result]))(mp("mem_load_store_same", stored))
  }
  let load_past_store = (stored : @kernel.Thm, chunk : String, stk : String, ofs : String) => {
    let preservation = specialize(mp("mem_load_store_other", stored), [chunk, stk, ofs])
    let disjoint = @tactics.tac_proof(
      (@list.List([]), @basics.dest_imp(@kernel.concl(preservation)).0),
      seq([rw([th("size_chunk")]), @int.arith_tac]),
    )
    @bool.mp(preservation, disjoint)
  }

  let (main_alloc, main_range) = alloc("(init_mem : Mem)", main_size, "main_allocated", "main_stk")
  let (main_link, main_range, mem) = store(
    "(main_allocated : Mem)", main_stk, main_size, main_range, "Mint64", zero, "vnullptr", "main_linked",
  )
  let (main_ra, main_range, main_entry_mem) = store(
    mem, main_stk, main_size, main_range, "Mint64", eight, "vnullptr", "main_entered",
  )
  let (main_data, main_range, main_body_mem) = store(
    main_entry_mem, main_stk, main_size, main_range, "Mint32", sixteen, value, "main_stored",
  )
  let (callee_alloc, callee_range) = alloc(main_body_mem, callee_size, "callee_allocated", "callee_stk")
  let (callee_link, callee_range, mem) = store(
    "(callee_allocated : Mem)", callee_stk, callee_size, callee_range, "Mint64", zero, sp_main, "callee_linked",
  )
  let (callee_ra, callee_range, callee_mem) = store(
    mem, callee_stk, callee_size, callee_range, "Mint64", eight, ra, "callee_entered",
  )
  let callee_freed = "(callee_freed : Mem)"
  let callee_free = choose("callee_freed", mp("mem_range_perm_free", callee_range))

  // The callee's new block is distinct from the caller's still-live block.
  let main_valid = mp("mem_valid_new_block", main_alloc)
  let main_valid = @bool.mp(specialize(mp("mem_store_valid_block_1", main_link), [main_stk]), main_valid)
  let main_valid = @bool.mp(specialize(mp("mem_store_valid_block_1", main_ra), [main_stk]), main_valid)
  let main_valid = @bool.mp(specialize(mp("mem_store_valid_block_1", main_data), [main_stk]), main_valid)
  let distinct = prove("!(\{callee_stk} == \{main_stk})", seq([
    @tactics.disch_then(eq => @tactics.mp_tac(
      @simp.rewrite_rule(@list.List([eq]))(mp("mem_fresh_block_alloc", callee_alloc)),
    )),
    rw([main_valid]),
  ]))
  let preserve = "((b : Positive) => (ofs : Int) => b == \{main_stk})"
  let effects = [
    ("mem_store_unchanged_on", callee_link),
    ("mem_store_unchanged_on", callee_ra),
    ("mem_free_unchanged_on", callee_free),
  ]
  let mut preserved = @drule.match_mp(specialize(th("mem_alloc_unchanged_on"), [preserve]))(callee_alloc)
  let mut before_free = preserved
  for (lemma, effect) in effects {
    let untouched = @drule.match_mp(specialize(th(lemma), [preserve]))(effect)
    let disjoint = @tactics.tac_proof((@list.List([]), @basics.dest_imp(@kernel.concl(untouched)).0),
      rw([distinct]))
    before_free = preserved
    preserved = @drule.match_mp(mp("mem_unchanged_on_trans", preserved))(@bool.mp(untouched, disjoint))
  }
  let byte_ofs = "(byte_ofs : Int)"
  let main_perm = specialize(mp("mem_perm_unchanged_on", preserved), [main_stk, byte_ofs, "Cur", "Freeable"])
  let main_perm = @bool.mp(main_perm, prove("\{preserve}(\{main_stk}, \{byte_ofs})", rw([])))
  let main_free = choose("main_freed", mp("mem_range_perm_free", prove(
    range(callee_freed, main_stk, main_size), seq([
      rw([range_def]), @tactics.x_gen_tac(term(byte_ofs)),
      @tactics.disch_then(bounds => @tactics.accept_tac(
        @bool.mp(main_perm, @bool.mp(range_at(main_range, byte_ofs), bounds)),
      )),
    ]),
  )))
  let preserved_load = (preservation : @kernel.Thm, memory : String, chunk : String, ofs : String, v : String,
                        previous : Array[@kernel.Thm]) => {
    let transport = specialize(mp("mem_load_unchanged_on", preservation), [chunk, main_stk, ofs, v])
    let unchanged = @tactics.tac_proof(
      (@list.List([]), @basics.dest_imp(@kernel.concl(transport)).0), rw([]),
    )
    prove("mem_load(\{chunk}, \{memory}, \{main_stk}, \{ofs}) == SOME(\{v})", seq([
      @tactics.match_mp_tac(@bool.mp(transport, unchanged)),
      rw(previous),
    ]))
  }
  let data_read = load_same(main_data, "Tint", value)
  let callee_param = preserved_load(before_free, callee_mem, "Mint32", sixteen, value, [data_read])
  let main_link_read = preserved_load(preserved, callee_freed, "Mint64", zero, "vnullptr", [
    load_past_store(main_data, "Mint64", main_stk, zero),
    load_past_store(main_ra, "Mint64", main_stk, zero),
    load_same(main_link, "tptr", "vnullptr"),
  ])
  let main_ra_read = preserved_load(preserved, callee_freed, "Mint64", eight, "vnullptr", [
    load_past_store(main_data, "Mint64", main_stk, eight),
    load_same(main_ra, "tptr", "vnullptr"),
  ])
  let callee_link_read = [
    load_past_store(callee_ra, "Mint64", callee_stk, zero),
    load_same(callee_link, "tptr", sp_main),
  ]
  let callee_ra_read = load_same(callee_ra, "tptr", ra)

  let init_regs = "(emap_init(Vundef) : Mach_regset)"
  let entry_regs = rs => "mach_undef_regs(destroyed_at_function_entry, \{rs})"
  let r0 = entry_regs(init_regs)
  let r1 = "emap_set(R5, \{value}, \{r0})"
  let r2 = "emap_set(R6, \{value}, \{r1})"
  let callee_start_regs = entry_regs(r2)
  let callee_end_regs = "emap_set(R10, \{value}, emap_set(temp_for_parent_frame, Vundef, \{callee_start_regs}))"
  let initial = "Mach_Callstate(\{root}, \{main_block}, \{init_regs}, (init_mem : Mem))"
  let final_state = "Mach_Returnstate(\{root}, \{callee_end_regs}, (main_freed : Mem))"
  let initially = prove("mach_initial_state(\{program}, \{initial})", seq([
    @tactics.match_mp_tac(th("mach_initial_state_rules")),
    rw([initialized, th("prog_main"), main_symbol]),
  ]))

  let power = @calc_num.num_reduce_conv(term("EXP(2, 64)"))
  let bounds = [th("two_power_nat"), @words.thm("DIMINDEX_64"), power]
  let offsets = [eight, sixteen].map(ofs => {
    prove("integers_unsigned(\{word_offset(ofs)}) == \{ofs}", seq([
      @tactics.match_mp_tac(th("integers_unsigned_repr")), rw(bounds), @int.arith_tac,
    ]))
  })
  let fits = [("Mint64", zero), ("Mint64", eight), ("Mint32", sixteen)].map(entry => {
    let (chunk, ofs) = entry
    prove("\{ofs} + size_chunk(\{chunk}) <= two_power_nat(64)",
      seq([rw([th("size_chunk")] + bounds), @int.arith_tac]))
  })
  let stack_access = [
    th("mach_load_stack"), th("mach_store_stack"), th("mem_loadv"), th("mem_storev"),
    th("val_offset_ptr"), th("integers_add_zero_l"), th("integers_unsigned_zero"),
    th("chunk_of_type"), th("tptr"), th("archi_ptr64"), th("mach_fn_link_ofs"), th("mach_fn_retaddr_ofs"),
  ] + offsets + fits
  let saved_parent = [th("mach_parent_sp"), th("mach_parent_ra")]
  let main_lookup = [th("genv_find_funct_ptr"), main_def]
  let callee_lookup = [th("genv_find_funct_ptr"), callee_def]
  let labels = [th("mach_fn_code"), th("mach_find_label"), th("mach_is_label"),
    @ind_types.distinctness("positive")]
  let main_state = (pc : Int, regs : String, memory : String) => {
    "Mach_State(\{root}, \{main_block}, \{sp_main}, \{suffix(main_code, pc)}, \{regs}, \{memory})"
  }
  let callee_state = (pc : Int, regs : String) => {
    "Mach_State(\{stack}, \{callee_block}, \{sp_callee}, \{suffix(callee_code, pc)}, \{regs}, \{callee_mem})"
  }
  let rules = @bool.conjuncts_rule(th("mach_step_rules")).to_array()
  // Unfold the entry rule's code projection before matching its conclusion.
  let enter = (frames : String, block : String, regs : String, memory : String, f : String) => {
    @simp.rewrite_rule(@list.List([th("mach_fn_code")]))(
      specialize(rules[15], [rao, ge, frames, block, regs, memory, f]),
    )
  }
  let path = [
    (enter(root, main_block, init_regs, "(init_mem : Mem)", main), main_state(0, r0, main_entry_mem),
      ["(main_allocated : Mem)", "(main_linked : Mem)"],
      main_lookup + stack_access + saved_parent + [main_alloc, main_link, main_ra, th("mach_fn_stacksize")]),
    (rules[0], main_state(1, r0, main_entry_mem), [], []),
    (rules[10], main_state(4, r0, main_entry_mem), [main], main_lookup + labels),
    (rules[4], main_state(5, r1, main_entry_mem), [value],
      [th("eval_operation"), th("eval_operation_with_symbols"), @lists.thm("MAP"),
        th("destroyed_by_op"), th("mach_undef_regs")]),
    (rules[2], main_state(6, r1, main_body_mem), [],
      stack_access + [main_data, th("emap_gss"), th("destroyed_by_setstack"), th("mach_undef_regs")]),
    (rules[1], main_state(7, r2, main_body_mem), [], stack_access + [data_read]),
    (rules[11], main_state(10, r2, main_body_mem), [main],
      main_lookup + labels + [th("eval_condition"), @lists.thm("MAP"), th("emap_gss"),
        th("val_cmp_bool"), th("integers_cmp"), th("integers_eq"), th("destroyed_by_cond"), th("mach_undef_regs")]),
    (rules[7], "Mach_Callstate(\{stack}, \{callee_block}, \{r2}, \{main_body_mem})", [main],
      main_lookup + [th("mach_find_function_ptr"), callee_symbol]),
    (enter(stack, callee_block, r2, main_body_mem, callee), callee_state(0, callee_start_regs),
      ["(callee_allocated : Mem)", "(callee_linked : Mem)"],
      callee_lookup + stack_access + saved_parent + [callee_alloc, callee_link, callee_ra, th("mach_fn_stacksize")]),
    (rules[3], callee_state(1, callee_end_regs), [callee, value],
      callee_lookup + stack_access + saved_parent + callee_link_read + [callee_param]),
    (rules[14], "Mach_Returnstate(\{stack}, \{callee_end_regs}, \{callee_freed})", [callee],
      callee_lookup + stack_access + saved_parent + callee_link_read + [callee_ra_read, callee_free, th("mach_fn_stacksize")]),
    (rules[17], main_state(11, callee_end_regs, callee_freed), [], []),
    (rules[14], final_state, [main],
      main_lookup + stack_access + saved_parent + [main_link_read, main_ra_read, main_free, th("mach_fn_stacksize")]),
  ]
  let empty = term("(NIL : List[Event])")
  let concat = prove(
    "(NIL : List[Event]) == eapp(NIL, NIL)",
    rw([th("eapp"), @lists.thm("APPEND")]),
  )
  let relation = term("mach_step(\{rao})")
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
      "mach_step(\{rao}, \{ge}, \{source}, NIL, \{target})",
      apply_rule,
    )
    let prepend = @bool.ispecl(
      @list.List([relation, env, term(source), empty, term(target), empty, finish, empty]),
      th("smallstep_star_left"),
    )
    run = @bool.mp(@bool.mp(@bool.mp(prepend, step), run), concat)
  }
  let finished = prove("mach_final_state(\{final_state}, \{retcode})", seq([
    @tactics.match_mp_tac(th("mach_final_state_rules")),
    @tactics.exists_tac(term("R10")),
    rw([th("signature_main"), th("loc_result"), th("proj_sig_res"), th("sig_res"),
      th("proj_xtype"), th("emap_gss")]),
  ]))
  let result = term(
    "∃ start : Mach_state, ∃ finish : Mach_state, mach_initial_state(\{program}, start) && smallstep_star(mach_step(\{rao}), \{ge}, start, NIL, finish) && mach_final_state(finish, \{retcode})",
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
