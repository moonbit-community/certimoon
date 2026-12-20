///|
/// The helper has already returned to main. Its result is in X10 and
/// the Asm PC points at the instruction after the call. Only Mach
/// needs a transition to remove the saved frame.
test "Asmgen resumes main at PC 9 without a second target step" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let rw = (rules : Array[@kernel.Thm]) => @simp.rewrite_tac(@list.List(rules))
  let seq = (steps : Array[@tactics.Tactic]) => @tactics.every(@list.List(steps))
  let prove = (goal : String, tac : @tactics.Tactic) =>
    @tactics.tac_proof((@list.List([]), tm(goal)), tac) catch {
      e => raise Failure(goal + " " + e.to_string())
    }
  let spec = (rule : @kernel.Thm, args : Array[String]) => @bool.ispecl(@list.List(args.map(tm)), rule)
  let src = compiler_mach_functions()
  let (dst, suffix) = compiler_asm_functions()
  let f = src[0]
  let tf = dst[0]
  let reloc = "((id : Positive) => F)"
  let p = compiler_rtl_program([], src, "Mach_function")
  let tp = compiler_rtl_program([], dst, "Asm_function")
  let ge = "genv_globalenv(\{p})"
  let tge = "genv_globalenv(\{tp})"
  let rest = (
    $|[Mach_Mgoto(XH), Mach_Mlabel(\{compiler_rtl_id(4)}),
    #| Mach_Mop(Ointconst(word(1)), NIL, R10), Mach_Mlabel(XH), Mach_Mreturn]
  )
  let (function, continuation) = @bool.conj_pair(prove((
    $|asmgen_transf_function(\{reloc}, \{f}) == OK(\{tf}) &&
    $|asmgen_transl_code(\{reloc}, \{f}, \{rest}, F) == OK(\{suffix})
  ), @tactics.conv_tac(asmgen_program_eval(f))))
  // Count eight translated instructions, then advance past the call.
  let (start, next) = @bool.conj_pair(th("asmgen_code_tail_rules"))
  let mut pos = "int_of_num(0)"
  for _ in 0..<8 { pos = pos + " + int_of_num(1)" }
  let call = "Asm_Pjal_s(XO(XH), signature_main)"
  let tail = prove("asmgen_code_tail(\{pos}, asm_fn_code(\{tf}), CONS(\{call}, \{suffix}))", seq([
    rw([th("asm_fn_code")]), seq(Array::make(8, @tactics.match_mp_tac(next))),
    @tactics.match_accept_tac(start),
  ]))
  let eight = @equal.conv_rule(@equal.depth_conv(@int.int_red_conv), tail)
  let lookup = @drule.match_mp(th("asmgen_find_instr_tail"))(eight)
  assert_true(@basics.aconv(@kernel.concl(lookup),
    tm("asm_find_instr(int_of_num(8), asm_fn_code(\{tf})) == SOME(\{call})")))
  let nine = @equal.conv_rule(@equal.depth_conv(@int.int_red_conv),
    @drule.match_mp(th("asmgen_code_tail_next"))(eight))
  let offset = prove("asmgen_code_tail(integers_unsigned((word(9) : Word[64])), asm_fn_code(\{tf}), \{suffix})",
    seq([rw([th("integers_unsigned"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_64")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv), @tactics.accept_tac(nine)]))
  let mapping = prove("ptree_get(XH, prog_defmap(\{p})) == SOME(Gfun(Internal(\{f})))",
    @simp.simp_tac(@list.List([
      th("prog_defmap"), th("prog_defs"), th("ptree_of_list"), th("fold_left"),
      @pair.thm("FST"), @pair.thm("SND"), th("ptree_gss"), th("ptree_gso"), @ind_types.distinctness("positive"),
    ])))
  let glob = "(Gfun(Internal(\{f})) : Globdef[Mach_fundef, Unit])"
  let symbol = @kernel.eq_mp(spec(th("genv_find_def_symbol"), [p, "XH", glob]), mapping)
  let fb = "(fb : Positive)"
  let ra = "Vptr(\{fb}, word(9))"
  // Reserve the two function blocks before allocating the caller's frame.
  let reserve = (m : String) => "FST(mem_alloc(\{m}, int_of_num(0), int_of_num(1)))"
  let frame = "mem_alloc(\{reserve(reserve("mem_empty"))}, int_of_num(0), int_of_num(32))"
  let sp = "Vptr(SND(\{frame}), integers_zero)"
  let m = "FST(\{frame})"
  let stack = "[Mach_Stackframe(\{fb}, \{sp}, \{ra}, \{rest})]"
  let result = "Vint(word(0))"
  let empty = "((r : Mreg) => Vundef)"
  let regs = "emap_set(Asm_PC, \{ra}, emap_set(Asm_IR(Asm_X2), \{sp}, (r : Asm_preg) => Vundef))"
  let ms = "emap_set(R10, \{result}, \{empty})"
  let rs = "emap_set(asm_preg_of(R10), \{result}, \{regs})"
  let returning = "Mach_Returnstate(\{stack}, \{ms}, \{m})"
  let running = "Mach_State(NIL, \{fb}, \{sp}, \{rest}, \{ms}, \{m})"
  let st = "Asm_State(\{rs}, \{m})"
  let distinct = @ind_types.distinctness
  let updates = [th("emap_set"), distinct("asm_preg"), @equal.gsym(distinct("asm_preg")), th("asm_preg_of")]
  let valid = prove("!(\{sp} == Vundef)", rw([@equal.gsym(distinct("val"))]))
  let initial = prove("asmgen_agree(\{empty}, \{sp}, \{regs})",
    rw([th("asmgen_agree"), valid, th("val_lessdef_iff")] + updates))
  let update = spec(th("asmgen_agree_set_mreg_parallel"), [empty, sp, regs, "R10", result, result])
  let agree = @bool.mp(@bool.mp(update, initial), @bool.spec(tm(result), @bool.conjunct1(th("val_lessdef_rules"))))
  let resume_rule = @bool.conjuncts_rule(th("mach_step_rules")).unsafe_nth(17)
  let zero_steps = spec(th("smallstep_star_refl"), ["asm_step", tge, st])
  let proof = prove((
    #|∃ fb : Positive,
    $|genv_find_symbol(\{ge}, XH) == SOME(fb) &&
    $|asmgen_match_stack(\{reloc}, \{ge}, \{stack}) &&
    $|asmgen_match_states(\{reloc}, \{ge}, \{returning}, \{st}) &&
    $|mach_step(asmgen_return_address_offset(\{reloc}), \{ge}, \{returning}, NIL, \{running}) &&
    $|smallstep_star(asm_step, \{tge}, \{st}, e0, \{st}) &&
    $|asmgen_match_states(\{reloc}, \{ge}, \{running}, \{st})
  ), @tactics.x_choose_then(tm(fb))(facts => {
    let (main, defn) = @bool.conj_pair(facts)
    let found = prove("genv_find_funct_ptr(\{ge}, \{fb}) == SOME(Internal(\{f}))",
      rw([th("genv_find_funct_ptr"), defn]))
    let loc = @drule.match_mp(th("asmgen_transl_code_at_pc_rules"))(
      @bool.conj(found, @bool.conj(function, @bool.conj(continuation, offset))))
    let (nil, cons) = @bool.conj_pair(th("asmgen_match_stack_rules"))
    let saved = @drule.match_mp(cons)(@bool.conj(found,
      @bool.conj(loc, @bool.conj(valid, spec(nil, [reloc, ge])))))
    let matched = prove("asmgen_match_states(\{reloc}, \{ge}, \{returning}, \{st})", seq([
      @tactics.match_mp_tac(@bool.conjuncts_rule(th("asmgen_match_states_rules")).unsafe_nth(2)),
      rw([saved, th("mem_extends_refl"), th("mach_parent_sp"), th("mach_parent_ra")]),
      rw([agree]), rw(updates),
    ]))
    let step = spec(resume_rule, ["asmgen_return_address_offset(\{reloc})", ge, "(NIL : List[Mach_stackframe])",
      fb, sp, ra, rest, ms, m])
    let resumed = @drule.match_mp(th("asmgen_match_resume"))(matched)
    let evidence = @bool.conj(main, @bool.conj(saved,
      @bool.conj(matched, @bool.conj(step, @bool.conj(zero_steps, resumed)))))
    seq([@tactics.exists_tac(tm(fb)), @tactics.accept_tac(evidence)])
  })(symbol))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}
