///|
/// Main saves its incoming RA in an allocated frame and calls the callee.
/// The callee computes 42, jumps over an unreachable instruction, and
/// returns through RA. Main restores its incoming RA, frees the frame,
/// and returns to the null PC.
test "a closed RISC-V Asm program returns 42 through RA" {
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
  let size = "int_of_num(16)"
  let word = (n : Int) => "(integers_repr(int_of_num(\{n})) : Word[64])"
  let z = "(integers_zero : Word[64])"
  let retcode = "(integers_repr(int_of_num(42)) : Word[32])"
  let ra = "Asm_IR(Asm_X1)"
  let sp = "Asm_IR(Asm_X2)"
  let a0 = "Asm_IR(Asm_X10)"
  let ret = "Asm_Pj_r(Asm_X1, signature_main)"
  let main_code = [
    "Asm_Pallocframe(\{size}, \{z})",
    "Asm_Psd(Asm_X1, Asm_X2, Asm_Ofsimm(\{word(8)}))",
    "Asm_Pjal_s(XO(XH), signature_main)",
    "Asm_Pld(Asm_X1, Asm_X2, Asm_Ofsimm(\{word(8)}))",
    "Asm_Pfreeframe(\{size}, \{z})",
    ret,
  ]
  let callee_code = [
    "Asm_Paddiw(Asm_X10, Asm_X0, \{retcode})",
    "Asm_Pj_l(XH)",
    "Asm_Pnop",
    "Asm_Plabel(XH)",
    ret,
  ]
  let func = (code : Array[String]) =>
    "Asm_Mkfunction(signature_main, [" + code.join(", ") + "])"
  let main = func(main_code)
  let callee = func(callee_code)
  let program = "(Mkprogram([(XH, Gfun(Internal(\{main}))), (XO(XH), Gfun(Internal(\{callee})))], [XH], XH) : Asm_program)"
  let ge = "genv_globalenv(\{program})"
  let main_block = "(main_global : Positive)"
  let callee_block = "(callee_global : Positive)"

  // Resolve both symbols through the project's definition-map theorem.
  let find = (id : String, f : String, name : String) => {
    let glob = "(Gfun(Internal(\{f})) : Globdef[Asm_fundef, Unit])"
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
  // The saved stack pointer and saved RA occupy separate eight-byte slots.
  let stk = "(frame : Positive)"
  let frame_base = "Vptr(\{stk}, \{z})"
  let (allocated, freeable) = alloc("(init_mem : Mem)", size, "allocated", "frame")
  let specialize = (rule : @kernel.Thm, args : Array[String]) =>
    @bool.specl(@list.List(args.map(term)), rule)
  let mp = (name : String, premise : @kernel.Thm) => @drule.match_mp(th(name))(premise)
  let range = th("mem_range_perm")
  let perm = th("mem_perm")
  let store = (memory : String, ofs : String, freeable : @kernel.Thm, output : String) => {
    let bytes = @simp.rewrite_rule(@list.List([range]))(freeable)
    let writable = prove(
      "mem_valid_access(\{memory}, Mint64, \{stk}, \{ofs}, Writable)",
      seq([
        @tactics.match_mp_tac(th("mem_valid_access_freeable_any")),
        rw([th("mem_valid_access"), range, th("size_chunk"), th("align_chunk"), th("archi_align_int64")]),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([
            @tactics.x_gen_tac(term("(byte : Int)")), @tactics.disch_tac,
            @tactics.match_mp_tac(specialize(bytes, ["(byte : Int)"])),
            @int.asm_arith_tac,
          ]),
          seq([
            rw([@int.thm("int_divides")]),
            @tactics.exists_tac(term("div(\{ofs}, int_of_num(8))")),
            @tactics.conv_tac(@int.int_reduce_conv),
          ]),
        ])),
      ]),
    )
    let stored = choose(output, specialize(mp("mem_valid_access_store", writable), ["vnullptr"]))
    let mem = "(\{output} : Mem)"
    let still_freeable = prove(
      "mem_range_perm(\{mem}, \{stk}, \{zero}, \{size}, Cur, Freeable)",
      seq([
        rw([range, perm, mp("mem_store_access", stored)]),
        @tactics.accept_tac(@simp.rewrite_rule(@list.List([range, perm]))(freeable)),
      ]),
    )
    (stored, still_freeable, mem)
  }
  let (saved_sp, freeable, linked) = store("(allocated : Mem)", zero, freeable, "linked")
  let (saved_ra, freeable, saved) = store(linked, eight, freeable, "saved")
  let freed = choose("freed", mp("mem_range_perm_free", freeable))
  let preserved_sp = specialize(mp("mem_load_store_other", saved_ra), ["Mint64", stk, zero])
  let disjoint = @tactics.tac_proof(
    (@list.List([]), @basics.dest_imp(@kernel.concl(preserved_sp)).0),
    seq([rw([th("size_chunk")]), @int.arith_tac]),
  )
  let null_load = prove(
    "val_load_result(Mint64, vnullptr) == vnullptr",
    rw([th("vnullptr"), th("archi_ptr64"), th("val_load_result")]),
  )
  let load_same = stored => @simp.rewrite_rule(@list.List([null_load]))(
    mp("mem_load_store_same", stored),
  )
  let load_sp = @bool.mp(preserved_sp, disjoint)
  let load_ra = load_same(saved_ra)

  let set = (r : String, v : String, rs : String) => "emap_set(\{r}, \{v}, \{rs})"
  let pc = (block : String, ofs : String) => "Vptr(\{block}, \{ofs})"
  let at = (block : String, pos : Int, regs : String) => set(
    "Asm_PC", pc(block, if pos == 0 { z } else { word(pos) }), regs,
  )
  let r0 = set(ra, "vnullptr", set(sp, "vnullptr", at(main_block, 0, "(emap_init(Vundef) : Asm_regset)")))
  let r1 = at(main_block, 1, set("Asm_IR(Asm_X31)", "Vundef",
    set(sp, frame_base, set("Asm_IR(Asm_X30)", "vnullptr", r0))))
  let r2 = at(main_block, 2, r1)
  let r3 = set(ra, pc(main_block, word(3)), at(callee_block, 0, r2))
  let r4 = at(callee_block, 1, set(a0, "Vint(\{retcode})", r3))
  let r5 = at(callee_block, 4, r4)
  let r6 = at(main_block, 3, r5)
  let r7 = at(main_block, 4, set(ra, "vnullptr", r6))
  let r8 = at(main_block, 5, set("Asm_IR(Asm_X31)", "Vundef", set(sp, "vnullptr", r7)))
  let r9 = set("Asm_PC", "vnullptr", r8)
  let state = (regs : String, memory : String) => "Asm_State(\{regs}, \{memory})"
  let initial = state(r0, "(init_mem : Mem)")
  let final_state = state(r9, "(freed : Mem)")
  let symbol = [th("prog_main"), th("genv_symbol_address"), main_symbol, callee_symbol]
  let init_rule = specialize(th("asm_initial_state_rules"), [program, "(init_mem : Mem)"])
  let initially = prove("asm_initial_state(\{program}, \{initial})", seq([
    @tactics.match_mp_tac(@simp.rewrite_rule(@list.List(symbol))(init_rule)),
    rw([initialized]),
  ]))

  let bounds = [
    th("two_power_nat"), @words.thm("DIMINDEX_64"), @calc_num.num_reduce_conv(term("EXP(2, 64)")),
  ]
  let offsets = [1, 2, 3, 4, 5, 8].map(n => prove(
    "integers_unsigned(\{word(n)}) == int_of_num(\{n})",
    seq([@tactics.match_mp_tac(th("integers_unsigned_repr")), rw(bounds), @int.arith_tac]),
  ))
  let next_pc = [0, 1, 2, 3, 4].map(n => prove(
    "integers_add(\{if n == 0 { z } else { word(n) }}, integers_one) == \{word(n + 1)}",
    seq([
      rw([th("integers_add"), th("integers_unsigned_zero"), th("integers_unsigned_one")] + offsets),
      @tactics.conv_tac(@int.int_reduce_conv),
    ]),
  ))
  let fits = [zero, eight].map(ofs => prove(
    "\{ofs} + size_chunk(Mint64) <= two_power_nat(64)",
    seq([rw([th("size_chunk")] + bounds), @int.arith_tac]),
  ))
  let stack_access = [
    th("mptr"), th("archi_ptr64"), th("mem_loadv"), th("mem_storev"),
    th("asm_eval_offset"), th("val_offset_ptr"), th("integers_add_zero"),
    th("integers_add_zero_l"), th("integers_unsigned_zero"),
  ] + offsets + fits
  let lookup = [
    th("genv_find_funct_ptr"), main_def, callee_def, th("asm_fn_code"), th("asm_find_instr"), th("list_nth_z"),
  ]
  let registers = [
    th("emap_gss"), th("emap_gso"), @ind_types.distinctness("asm_preg"),
    @ind_types.injectivity("asm_preg"), @ind_types.distinctness("asm_ireg"),
  ]
  let path = [
    (main, main_block, 0, main_code[0], r1, linked, stack_access + [allocated, saved_sp, @pair.thm("FST"), @pair.thm("SND")]),
    (main, main_block, 1, main_code[1], r2, saved, stack_access + [th("asm_exec_store"), saved_ra]),
    (main, main_block, 2, main_code[2], r3, saved, symbol),
    (callee, callee_block, 0, callee_code[0], r4, saved, [th("asm_get0w"), th("val_add"), th("integers_add_zero_l")]),
    (callee, callee_block, 1, callee_code[1], r5, saved, [th("asm_goto_label"), th("asm_label_pos"), th("asm_is_label"), th("asm_fn_code")]),
    (callee, callee_block, 4, callee_code[4], r6, saved, []),
    (main, main_block, 3, main_code[3], r7, saved, stack_access + [th("asm_exec_load"), load_ra]),
    (main, main_block, 4, main_code[4], r8, "(freed : Mem)", stack_access + [load_sp, load_same(saved_sp), freed]),
    (main, main_block, 5, main_code[5], r9, "(freed : Mem)", []),
  ]
  let empty = term("(NIL : List[Event])")
  let concat = prove("(NIL : List[Event]) == eapp(NIL, NIL)", rw([th("eapp"), @lists.thm("APPEND")]))
  let step = @bool.conjunct1(th("asm_step_rules"))
  let rel = term("asm_step")
  let env = term(ge)
  let finish = term(final_state)
  let mut run = @simp.rewrite_rule(@list.List([th("e0")]))(
    @bool.ispecl(@list.List([rel, env, finish]), th("smallstep_star_refl")),
  )
  for i = path.length() - 1; i >= 0; i = i - 1 {
    let (f, block, pos, instr, dst_regs, dst_mem, facts) = path[i]
    let (src_regs, src_mem) = if i == 0 { (r0, "(init_mem : Mem)") } else { (path[i - 1].4, path[i - 1].5) }
    let source = state(src_regs, src_mem)
    let target = state(dst_regs, dst_mem)
    let ofs = if pos == 0 { z } else { word(pos) }
    let rule = specialize(step, [ge, block, ofs, f, instr, src_regs, src_mem, dst_regs, dst_mem])
    let reductions = lookup + registers + offsets + next_pc + facts +
      [
        th("integers_unsigned_zero"), th("asm_exec_instr"), th("asm_nextinstr"), th("val_offset_ptr"),
        th("asm_exec_word"), th("asm_exec_long"), th("asm_exec_jump"), th("asm_exec_memory"),
        th("asm_exec_single"), th("asm_exec_double"), th("asm_exec_pseudo"),
      ]
    let transition = prove(
      "asm_step(\{ge}, \{source}, NIL, \{target})",
      seq([
        @tactics.match_mp_tac(rule),
        @tactics.repeat_tac(@tactics.changed_tac(seq([
          @simp.simp_tac(@list.List(reductions)), @tactics.conv_tac(@int.int_reduce_conv),
        ]))),
      ]),
    )
    let prepend = @bool.ispecl(
      @list.List([rel, env, term(source), empty, term(target), empty, finish, empty]),
      th("smallstep_star_left"),
    )
    run = @bool.mp(@bool.mp(@bool.mp(prepend, transition), run), concat)
  }
  let finished = prove("asm_final_state(\{final_state}, \{retcode})", seq([
    @tactics.match_mp_tac(th("asm_final_state_rules")),
    @simp.simp_tac(@list.List(registers)),
  ]))
  let result = term(
    "∃ start : Asm_state, ∃ finish : Asm_state, asm_initial_state(\{program}, start) && smallstep_star(asm_step, \{ge}, start, NIL, finish) && asm_final_state(finish, \{retcode})",
  )
  let (start, tail) = @basics.dest_exists(result)
  let first = term(initial)
  let mut proof = @bool.exists_rule(result, first, @bool.exists_rule(
    @kernel.vsubst(@list.List([(first, start)]), tail),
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
