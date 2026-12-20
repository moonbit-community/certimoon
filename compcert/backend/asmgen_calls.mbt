// CompCert v3.18, riscV/Asmgenproof.v, calls and returns.
// See asmgen.mbt for the license.

///|
fn prove_asmgen_call_targets() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let option = @ind_types.distinctness("option")
  let some = @ind_types.injectivity("option")
  let find = thm("mach_find_function_ptr")
  let ptr = "Vptr(b, integers_zero)"
  let source = @tactics.prove(@common.tm((
    #|∀ ge : Mach_genv, ∀ rf : Mreg, ∀ ms : Mach_regset, ∀ b : Positive,
    $|mach_find_function_ptr(ge, INL(rf), ms) == SOME(b) → ms(rf) == \{ptr}
  )), seq([
    gens, rw([find]), cases_on("(ms : Mach_regset)((rf : Mreg))", "Val", "val"),
    rw([option, @equal.gsym(option)]), @tactics.try_tac(@class.cond_cases_tac),
    kildall_asm_rw([option, @equal.gsym(option), some]), op_meson([]),
  ]))
  // The epilogue restores agreement, so this also proves that an
  // indirect tail call reads the original Mach register.
  lemma("asmgen_indirect_call_target", "∀ ge : Mach_genv, " + asmgen_reg_args + (
    #|∀ rf : Mreg, ∀ r : Asm_ireg, ∀ b : Positive,
    #|mach_find_function_ptr(ge, INL(rf), ms) == SOME(b) →
    $|asmgen_agree(ms, sp, rs) → asmgen_ireg_of(rf) == OK(r) → rs(Asm_IR(r)) == \{ptr}
  ), seq([
    gens, cminorgen_intros(3, h => {
      let value = cminorgen_apply("asmgen_ireg_val", [h[1], h[2]])
      let defined = @simp.rewrite_rule(@list.List([@drule.match_mp(source)(h[0]), thm("val_lessdef_iff"),
        @equal.gsym(@ind_types.distinctness("val"))]))(value)
      @tactics.accept_tac(@equal.sym(defined))
    }),
  ]))
  lemma("asmgen_direct_call_target", asmgen_context + (
    #|(∀ ms : Mach_regset, ∀ id : Positive, ∀ b : Positive,
    #|mach_find_function_ptr(genv_globalenv(p), INR(id), ms) == SOME(b) →
    $|genv_symbol_address(genv_globalenv(tp), id, integers_zero) == \{ptr})
  ), seq([
    gens, @tactics.disch_then(prog => seq([
      gens, rw([find, thm("genv_symbol_address"), cminorgen_apply("asmgen_symbols_preserved", [prog])]),
      @tactics.disch_then(h => rw([h])),
    ])),
  ]))
}

///|
/// Jumps change only the PC and (depending on the encoding) X1 or X31.
fn asmgen_call_agree(agree : @kernel.Thm, regs : @kernel.Term) -> @kernel.Thm raise {
  if !tailcall_head("emap_set", regs) {
    return agree
  }
  let args = @basics.strip_comb(regs).1.to_array()
  let prev = asmgen_call_agree(agree, args[2])
  let assign = @bool.specl(@list.List([args[0], args[1]]),
    cminorgen_apply("asmgen_agree_set_other", [prev]))
  let diff = @ind_types.distinctness("asm_ireg")
  @bool.mp(assign, @tactics.prove(@basics.dest_imp(@kernel.concl(assign)).0,
    rw([thm("asm_data_preg"), diff, @equal.gsym(diff)])))
}

///|
fn asmgen_call_finish(
  step : @kernel.Thm,
  run : @tactics.Tactic,
  stack : @kernel.Thm,
  ext : @kernel.Thm,
  agree : @kernel.Thm,
  resolve : Array[@kernel.Thm],
  ret : Bool,
  address? : Array[@kernel.Thm] = [],
) -> @tactics.Tactic raise {
  let state = @kernel.rand(@kernel.concl(step))
  let regs = @kernel.rand(@kernel.rator(state))
  let next = asmgen_call_agree(agree, regs)
  let rules = @bool.conjuncts_rule(thm("asmgen_match_states_rules"))
  let diff = @ind_types.distinctness("asm_preg")
  let int_diff = @ind_types.distinctness("asm_ireg")
  seq([
    @tactics.exists_tac(state),
    @tactics.thenl(@tactics.conj_tac, @list.List([run, seq([
      @tactics.match_mp_tac(rules.unsafe_nth(if ret { 2 } else { 1 })),
      rw([stack, ext, next] + address),
      rw([thm("emap_set"), thm("val_offset_ptr"), diff, @equal.gsym(diff),
        @ind_types.injectivity("asm_preg"), int_diff, @equal.gsym(int_diff)] + resolve),
    ])])),
  ])
}

///|
/// The return address names the suffix after the single jal instruction.
fn asmgen_call_push(
  h : Array[@kernel.Thm],
  fs : Array[@kernel.Thm],
  size : @kernel.Thm,
  lookup : @kernel.Thm,
  resolve : Array[@kernel.Thm],
) -> @tactics.Tactic raise {
  let advanced = cminorgen_apply("asmgen_code_tail_next_int", [size, fs[4]])
  let rest = @simp.rewrite_rule(@list.List([thm("asmgen_it1_is_parent")]))(h[9])
  let location = cminorgen_apply("asmgen_transl_code_at_pc_rules", [
    unusedglob_conjoin([fs[1], fs[2], rest, advanced]),
  ])
  let ra = cminorgen_apply("asmgen_return_address_offset_correct", [location, h[7]])
  let stack = @drule.match_mp(@bool.conjunct2(thm("asmgen_match_stack_rules")))(
    unusedglob_conjoin([fs[1], location, cminorgen_apply("asmgen_agree_sp_def", [h[2]]), h[1]]))
  let step = asmgen_internal_step(fs[0], lookup, fs[4], @common.tm("(t0 : Mem)"))
  asmgen_call_finish(step, @tactics.accept_tac(cminorgen_apply("smallstep_plus_one", [step])),
    stack, h[3], h[2], [fs[0]] + resolve, false,
    address=[ra, thm("mach_parent_sp"), thm("mach_parent_ra")])
}

///|
/// Both tail calls and returns execute the epilogue, then jump using
/// the restored register set and the memory with the current frame freed.
fn asmgen_call_pop(
  h : Array[@kernel.Thm],
  fs : Array[@kernel.Thm],
  size : @kernel.Thm,
  lookup : @kernel.Thm,
  suffix : @kernel.Term,
  target : (@kernel.Thm) -> Array[@kernel.Thm] raise,
  ret : Bool,
) -> @tactics.Tactic raise {
  let start = h.length() - 6
  let rule = kildall_spec_at(thm("asmgen_make_epilogue_correct"),
    ["genv_globalenv((tp : Asm_program))", "(tf : Asm_function)"])
  let epilogue = @bool.spec(suffix, rtlgen_apply(rule,
    [h[start], h[start + 1], h[start + 2], h[2], h[3], h[1]]))
  @tactics.choose_then(@tactics.choose_then(body => {
    let a = @bool.conjuncts_rule(body).to_array()
    let ready = [a[0], size, fs[0], lookup, fs[4]]
    let first = cminorgen_apply("asmgen_exec_straight_steps_1", ready)
    let next = cminorgen_apply("asmgen_exec_straight_steps_2", ready)
    @tactics.choose_then(pos => {
      let memory = @kernel.rand(@kernel.concl(a[0]))
      let step = asmgen_internal_step(@bool.conjunct1(pos), lookup, @bool.conjunct2(pos), memory)
      let plus = cminorgen_apply("smallstep_plus_trans",
        [first, cminorgen_apply("smallstep_plus_one", [step])])
      let run = seq([@tactics.match_mp_tac(plus), rw([thm("eapp"), @lists.thm("APPEND")])])
      asmgen_call_finish(step, run, h[1], a[2], a[1], [a[3]] + target(a[1]), ret)
    })(next)
  }))(epilogue)
}

///|
fn asmgen_call_case(
  i : Int,
  h : Array[@kernel.Thm],
) -> @tactics.Tactic raise {
  let instr = h[h.length() - 1]
  let tm = @common.tm
  let finish = (result : @kernel.Thm, target : (@kernel.Thm) -> Array[@kernel.Thm] raise) => {
    let eq = @equal.sym(@simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))(result))
    let translated = @simp.rewrite_rule(@list.List([eq]))(h[h.length() - 3])
    let pos = @simp.once_rewrite_rule(@list.List([thm("asmgen_transl_code_at_pc_cases")]))(translated)
    @tactics.choose_then(fields => {
      let fs = @bool.conjuncts_rule(fields).to_array()
      let size = cminorgen_apply("asmgen_transf_function_no_overflow", [fs[2]])
      let lookup = cminorgen_apply("asmgen_functions_transl", [h[0], fs[1], fs[2]])
      if i == 7 {
        asmgen_call_push(h, fs, size, lookup, target(h[2]))
      } else {
        asmgen_call_pop(h, fs, size, lookup, @kernel.rand(@equal.rhs(@kernel.concl(eq))), target, i == 14)
      }
    })(pos)
  }
  let tr = thm("asmgen_transl_instr")
  if i == 14 {
    return finish(@simp.rewrite_rule(@list.List([tr]))(instr), _ => [])
  }
  @tactics.struct_cases_then(choice => {
    let find = @simp.rewrite_rule(@list.List([choice]))(h[5])
    let result = @simp.rewrite_rule(@list.List([choice, tr]))(instr)
    if tailcall_head("INL", @equal.rhs(@kernel.concl(choice))) {
      cminorgen_binds(1, result, (facts, ok) => finish(ok, agree =>
        [cminorgen_apply("asmgen_indirect_call_target", [find, agree, facts[0]])]))
    } else {
      finish(result, _ => [cminorgen_apply("asmgen_direct_call_target", [h[0], find])])
    }
  })(@bool.ispec(tm("(ros : Sum[Mreg, Positive])"), @ind_types.cases("sum")))
}

///|
fn prove_asmgen_calls() -> Unit raise {
  prove_asmgen_call_targets()
  for (i, count) in [(7, 11), (8, 13), (14, 12)] {
    prove_asmgen_case(i, seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      cminorgen_intros(count, h => asmgen_call_case(i, h)),
    ]))
  }
}
