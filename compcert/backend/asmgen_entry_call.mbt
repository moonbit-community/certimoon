// CompCert v3.18, riscV/Asmgenproof.v. See asmgen.mbt for the license.
// Builtins and external functions have the same observable trace. They
// differ in the argument registers and the PC chosen after the call.

///|
fn asmgen_entry_finish(step : @kernel.Thm, matched : @kernel.Thm) -> @tactics.Tactic raise {
  seq([
    @tactics.exists_tac(@kernel.rand(@kernel.concl(matched))),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([@tactics.match_mp_tac(thm("smallstep_plus_one")), @tactics.accept_tac(step)]),
      @tactics.accept_tac(matched),
    ])),
  ])
}

///|
fn asmgen_entry_call(
  builtin : Bool,
  h : Array[@kernel.Thm],
  finish : (@kernel.Thm, @kernel.Thm, @kernel.Thm, @kernel.Thm, @kernel.Thm) -> @tactics.Tactic raise,
) -> @tactics.Tactic raise {
  let apply = cminorgen_apply
  let n = if builtin { 5 } else { 7 }
  let matching = if builtin { "asmgen_builtin_args_match" } else { "asmgen_extcall_arguments_match" }
  let args = apply(matching, [h[2], h[3], h[n]])
  @tactics.choose_then(arg => {
    let (eval, values) = @bool.conj_pair(arg)
    let ext = apply("external_call_mem_extends", [h[n + 1], h[3], values])
    @tactics.choose_then(@tactics.choose_then(out => {
      let post = @bool.conjuncts_rule(out).to_array()
      let preserved = apply("asmgen_senv_preserved", [h[0]])
      let call = apply("external_call_symbols_preserved", [preserved, post[0]])
      let (target, name, params) = if builtin {
        let symbols = apply("asmgen_symbols_preserved", [h[0]])
        let sp = apply("asmgen_sp_val", [h[2]])
        let e = apply("eval_builtin_args_preserved", [symbols, eval])
        (@simp.rewrite_rule(@list.List([sp]))(e), "asmgen_builtin_regs",
          ["(ef : External_function)", "(res : Builtin_res[Mreg])"])
      } else {
        (eval, "asmgen_external_regs", ["ef_sig((ef : External_function))"])
      }
      let regs = kildall_spec_at(apply(name, [h[2], post[1]]), params)
      let (ag, pc) = @bool.conj_pair(regs)
      let final_regs = @simp.rewrite_rule(@list.List([@equal.sym(h[n + 2])]))(ag)
      finish(target, call, post[2], final_regs, pc)
    }))(ext)
  })(args)
}

///|
fn asmgen_entry_external() -> @tactics.Tactic {
  seq([
    @tactics.repeat_tac(@tactics.gen_tac), cminorgen_intros(10, h => {
      let translated = cminorgen_apply("asmgen_functions_translated", [h[0], h[6]])
      @tactics.choose_then(found => {
        let (lookup, tf) = @bool.conj_pair(found)
        let same = @simp.rewrite_rule(@list.List([
          thm("asmgen_transf_fundef"), thm("transf_partial_fundef"), @ind_types.injectivity("res"),
        ]))(tf)
        let target = @simp.rewrite_rule(@list.List([@equal.sym(same)]))(lookup)
        asmgen_entry_call(false, h, (args, call, mem, regs, pc) => {
          let step = cminorgen_constructor("asm_step", 2, [h[4], target, call, args,
            @kernel.refl(@kernel.rand(@kernel.concl(regs)))])
          let related = cminorgen_constructor("asmgen_match_states", 2, [
            h[1], mem, regs, @kernel.trans(pc, h[5]),
          ])
          asmgen_entry_finish(step, related)
        })
      })(translated)
    }),
  ])
}

///|
fn asmgen_entry_builtin() -> @tactics.Tactic raise {
  let apply = cminorgen_apply
  let at = @simp.once_rewrite_rule(@list.List([thm("asmgen_transl_code_at_pc_cases")]))
  seq([
    @tactics.repeat_tac(@tactics.gen_tac), cminorgen_intros(12, h => @tactics.choose_then(position => {
      let parts = @bool.conjuncts_rule(position).to_array()
      let lookup = apply("asmgen_functions_transl", [h[0], h[8], parts[2]])
      let bound = apply("asmgen_transf_function_no_overflow", [parts[2]])
      let code = @simp.rewrite_rule(@list.List([
        thm("asmgen_transl_instr"), @ind_types.injectivity("res"),
      ]))(h[11])
      let tail = @simp.rewrite_rule(@list.List([@equal.sym(code)]))(parts[4])
      let instruction = apply("asmgen_find_instr_tail", [tail])
      let next = apply("asmgen_code_tail_next_int", [bound, tail])
      let rest = @simp.rewrite_rule(@list.List([thm("asmgen_it1_is_parent")]))(h[10])
      asmgen_entry_call(true, h, (args, call, mem, regs, pc) => {
        let step = cminorgen_constructor("asm_step", 1, [
          parts[0], lookup, instruction, args, call, @kernel.refl(@kernel.rand(@kernel.concl(regs))),
        ])
        let offset = @simp.rewrite_rule(@list.List([parts[0], thm("val_offset_ptr")]))(pc)
        let tr = apply("asmgen_transl_code_at_pc_rules", [cminorgen_join([h[8], parts[2], rest, next])])
        let advanced = @simp.rewrite_rule(@list.List([@equal.sym(offset)]))(tr)
        let running = @simp.rewrite_rule(@list.List([@class.thm("ETA_AX")]))(
          apply("asmgen_match_running", [h[1], h[8], mem, advanced]))
        let related = @drule.match_mp(running)(regs)
        asmgen_entry_finish(step, related)
      })
    })(at(h[9]))),
  ])
}
