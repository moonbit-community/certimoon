///|
/// Allocate one aligned slot at offset 2^32. The store must materialize
/// the offset in X31. The load addresses the same slot directly through
/// X12, which the store sequence must preserve.
test "Asmgen stores through a large offset and reloads 42 through a preserved base" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let seq = (steps : Array[@tactics.Tactic]) => @tactics.every(@list.List(steps))
  let rw = (rules : Array[@kernel.Thm]) => @simp.rewrite_tac(@list.List(rules))
  let spec = (name : String, args : Array[String]) => @bool.ispecl(@list.List(args.map(tm)), th(name))
  let apply = (name : String, fact : @kernel.Thm) => @drule.match_mp(th(name))(fact)
  let prove = (goal : String, tac : @tactics.Tactic) =>
    @tactics.tac_proof((@list.List([]), tm(goal)), tac) catch { e => raise Failure(goal + " " + e.to_string()) }
  let lo = "int_of_num(4294967296)"
  let alloc = "mem_alloc(mem_empty, \{lo}, int_of_num(4294967304))"
  let m = "FST(\{alloc})"
  let b = "SND(\{alloc})"
  let delta = "word(4294967296)"
  let slot = "Vptr(\{b}, \{delta})"
  let value = "Vlong(word(42))"
  let allocated = @equal.sym(@bool.ispec(tm(alloc), @pair.thm("PAIR")))
  let perm = apply("mem_perm_alloc_2", allocated)
  let writable = prove("mem_valid_access(\{m}, Mint64, \{b}, \{lo}, Writable)", seq([
    @tactics.match_mp_tac(th("mem_valid_access_freeable_any")),
    rw([th("mem_valid_access"), th("mem_range_perm"), th("size_chunk"), th("align_chunk"), th("archi_align_int64")]),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([@tactics.gen_tac, @tactics.disch_tac, @tactics.match_mp_tac(perm), @int.asm_int_arith_tac]),
      seq([rw([@int.thm("int_divides")]), @tactics.exists_tac(tm("int_of_num(536870912)")),
        @tactics.conv_tac(@int.int_reduce_conv)]),
    ])),
  ]))
  let stored = @bool.spec(tm(value), apply("mem_valid_access_store", writable))
  let bounds = [th("two_power_nat"), @words.thm("DIMINDEX_64"), @calc_num.num_reduce_conv(tm("EXP(2, 64)"))]
  let fits = prove("\{lo} + size_chunk(Mint64) <= two_power_nat(64)", seq([
    rw([th("size_chunk")] + bounds), @int.arith_tac,
  ]))
  let offset = prove("integers_unsigned((\{delta} : Word[64])) == \{lo}", seq([
    rw([th("integers_unsigned"), @words.thm("VAL_WORD")] + bounds), @tactics.conv_tac(@calc_num.num_reduce_conv),
  ]))
  let initial = (
    $|emap_set(Asm_IR(Asm_X10), Vptr(\{b}, integers_zero),
    $|  emap_set(Asm_IR(Asm_X11), \{value}, emap_set(Asm_IR(Asm_X12), \{slot}, (emap_init(Vundef) : Asm_regset))))
  )
  let k = "[Asm_Plabel(XH)]"
  let read = "CONS(Asm_Pld(Asm_X13, Asm_X12, Asm_Ofsimm(word(0))), \{k})"
  let code = (
    $|CONS(Asm_Ploadli(Asm_X31, \{delta}), CONS(Asm_Paddl(Asm_X31, Asm_X(Asm_X10), Asm_X(Asm_X31)),
    $|  CONS(Asm_Psd(Asm_X11, Asm_X31, Asm_Ofsimm(word(0))), \{read})))
  )
  let reduce = @tactics.conv_tac(asmgen_eval(asmgen_op_rules()))
  let store_code = prove("asmgen_transl_store(Mint64, Aindexed(\{delta}), [R10], R11, \{read}) == OK(\{code})", reduce)
  let load_code = prove("asmgen_transl_load(Mint64, Aindexed(integers_zero), [R12], R13, \{k}) == OK(\{read})", reduce)
  let distinct = @ind_types.distinctness
  let regs = [
    th("asm_preg_of"), th("emap_set"), @ind_types.injectivity("asm_preg"),
    distinct("asm_preg"), @equal.gsym(distinct("asm_preg")), distinct("asm_ireg"), @equal.gsym(distinct("asm_ireg")),
  ]
  let address = [th("eval_addressing"), th("eval_addressing_with_symbols"), @lists.thm("MAP"),
    th("val_offset_ptr"), th("integers_add_zero_l"), th("integers_add_zero")] + regs
  let env = ["(ge : Asm_genv)", "(tf : Asm_function)", "Mint64"]
  let after = "(after : Mem)"
  let mid = "(mid : Asm_regset)"
  let final_regs = "(last : Asm_regset)"
  let write = spec("asmgen_transl_store_correct", env + [
    "Aindexed((\{delta} : Word[64]))", "[R10]", "R11", read, code, initial, m, slot, after,
  ])
  let store_addr = @tactics.tac_proof((@list.List([]), @basics.dest_imp(@kernel.concl(@bool.mp(write, store_code))).0), rw(address))
  let load = spec("asmgen_transl_load_correct", env + [
    "Aindexed(integers_zero)", "[R12]", "R13", k, read, mid, after, slot, value,
  ])
  let proof = prove((
    #|∀ ge : Asm_genv, ∀ tf : Asm_function, ∃ after : Mem, ∃ last : Asm_regset,
    $|  mem_storev(Mint64, \{m}, \{slot}, \{value}) == SOME(after) &&
    $|  asmgen_exec_straight(ge, tf, \{code}, \{initial}, \{m}, \{k}, last, after) &&
    $|  last(Asm_IR(Asm_X13)) == \{value}
  ), seq([
    @tactics.gen_tac, @tactics.gen_tac, @tactics.x_choose_then(tm(after))(store => {
      let storev = prove("mem_storev(Mint64, \{m}, \{slot}, \{value}) == SOME(\{after})",
        rw([th("mem_storev"), offset, fits, store]))
      let loadv = prove("mem_loadv(Mint64, \{after}, \{slot}) == SOME(\{value})",
        rw([th("mem_loadv"), offset, fits, apply("mem_load_store_same", store), th("val_load_result")]))
      let saved = @bool.mp(@bool.mp(write, store_code), store_addr)
      let source = @tactics.tac_proof((@list.List([]), @basics.dest_imp(@kernel.concl(saved)).0), rw(regs + [storev]))
      let write_ok = @bool.mp(saved, source)
      @tactics.x_choose_then(tm(mid))(step => {
        let (first, same) = @bool.conj_pair(step)
        let base = @simp.rewrite_rule(@list.List(regs))(@bool.spec(tm("Asm_IR(Asm_X12)"), same))
        let run = @bool.mp(load, load_code)
        let located = @tactics.tac_proof((@list.List([]), @basics.dest_imp(@kernel.concl(run)).0), rw([base] + address))
        @tactics.x_choose_then(tm(final_regs))(result => {
          let (second, fields) = @bool.conj_pair(result)
          let steps = @drule.match_mp(apply("asmgen_exec_straight_trans", first))(second)
          let got = @simp.rewrite_rule(@list.List([th("asm_preg_of")]))(@bool.conjunct1(fields))
          seq([
            @tactics.exists_tac(tm(after)), @tactics.exists_tac(tm(final_regs)),
            @tactics.accept_tac(@bool.conj(storev, @bool.conj(steps, got))),
          ])
        })(@bool.mp(@bool.mp(run, located), loadv))
      })(write_ok)
    })(stored),
  ]))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}

///|
/// The callee's link and return address occupy different slots. Check
/// the generated loads against a frame holding two distinct pointers.
test "Asmgen restores X1 and X2, frees the frame and clears X31 before returning" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let f = stacking_mach_function("[Mach_Mreturn]", "int_of_num(16)")
  let ret = "[Asm_Pj_r(Asm_X1, signature_main)]"
  let load = "Asm_Pld(Asm_X1, Asm_X2, Asm_Ofsimm(word(8)))"
  let pop = "Asm_Pfreeframe(int_of_num(16), word(0))"
  let code = "CONS(\{load}, CONS(\{pop}, \{ret}))"
  let reduce = @tactics.conv_tac(asmgen_eval(asmgen_op_rules() + [
    "asmgen_make_epilogue", "mach_fn_stacksize", "mach_fn_link_ofs", "mach_fn_retaddr_ofs",
  ].map(th)))
  asmgen_immediate_check(reduce, "asmgen_make_epilogue(\{f}, \{ret}) == \{code}")
  let preg = @ind_types.distinctness("asm_preg")
  let ir = @ind_types.distinctness("asm_ireg")
  let execute = [
    "asm_exec_instr", "asm_exec_word", "asm_exec_long", "asm_exec_jump", "asm_exec_memory",
    "asm_exec_single", "asm_exec_double", "asm_exec_pseudo", "asm_exec_load", "asm_eval_offset",
    "mptr", "archi_ptr64", "val_offset_ptr", "asm_nextinstr", "emap_set",
  ].map(th) + [preg, @equal.gsym(preg), ir, @equal.gsym(ir), @ind_types.injectivity("asm_preg")]
  let sp = "Vptr(XO(XH), word(0))"
  let ra = "Vptr(XH, word(9))"
  let tf = "Asm_Mkfunction(signature_main, \{code})"
  let start = "emap_set(Asm_IR(Asm_X2), Vptr(XI(XH), word(0)), rs)"
  let mid = "asm_nextinstr(emap_set(Asm_IR(Asm_X1), \{ra}, \{start}))"
  let out = "asm_nextinstr(emap_set(Asm_IR(Asm_X31), Vundef, emap_set(Asm_IR(Asm_X2), \{sp}, \{mid})))"
  let goal = (
    #|∀ ge : Asm_genv, ∀ rs : Asm_regset, ∀ m : Mem, ∀ m' : Mem,
    $|mem_loadv(Mint64, m, Vptr(XI(XH), word(0))) == SOME(\{sp}) →
    $|mem_loadv(Mint64, m, Vptr(XI(XH), word(8))) == SOME(\{ra}) →
    #|mem_free(m, XI(XH), int_of_num(0), int_of_num(16)) == SOME(m') →
    $|asm_exec_instr(ge, \{tf}, \{load}, \{start}, m) == Asm_Next(\{mid}, m) &&
    $|asm_exec_instr(ge, \{tf}, \{pop}, \{mid}, m) == Asm_Next(\{out}, m') &&
    $|\{out}(Asm_IR(Asm_X1)) == \{ra} && \{out}(Asm_IR(Asm_X2)) == \{sp} &&
    $|\{out}(Asm_IR(Asm_X31)) == Vundef && \{out}(Asm_IR(Asm_X10)) == rs(Asm_IR(Asm_X10))
  )
  let check = @tactics.every(@list.List([
    @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.disch_then(link => @tactics.disch_then(saved => @tactics.disch_then(freed =>
      @tactics.conv_tac(asmgen_eval(execute + [link, saved, freed]))))),
  ]))
  asmgen_immediate_check(check, goal)
}
