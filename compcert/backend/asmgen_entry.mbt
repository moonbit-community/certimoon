// CompCert v3.18, riscV/Asmgenproof.v, simulation of function entry.
// See asmgen.mbt for the license.

///|
// Lift the Mach allocation and both stores to the extending Asm memory.
// Both executions allocate the same block and use identical offsets.
fn asmgen_entry_memory(
  h : Array[@kernel.Thm],
  finish : (@kernel.Thm, @kernel.Thm, @kernel.Thm, @kernel.Thm) -> @tactics.Tactic raise,
) -> @tactics.Tactic raise {
  let apply = cminorgen_apply
  let reflexive = @int.thm("INT_LE_REFL")
  let range = @basics.strip_comb(@equal.lhand(@kernel.concl(h[7]))).1
  let alloc = apply("mem_alloc_extends", [h[3], h[7], @bool.spec(range.unsafe_nth(1), reflexive),
    @bool.spec(range.unsafe_nth(2), reflexive)])
  let store = (ext : @kernel.Thm, mach : @kernel.Thm) => {
    let eq = @simp.rewrite_rule(@list.List([thm("mach_store_stack"), thm("chunk_of_Tptr")]))(mach)
    let operands = @basics.strip_comb(@equal.lhand(@kernel.concl(eq))).1
    let less = @bool.conjunct1(thm("val_lessdef_rules"))
    apply("mem_storev_extends", [ext, eq, @bool.spec(operands.unsafe_nth(2), less),
      @bool.spec(operands.unsafe_nth(3), less)])
  }
  @tactics.choose_then(a => {
    let (initial, m1) = @bool.conj_pair(a)
    @tactics.choose_then(b => {
      let (link, m2) = @bool.conj_pair(b)
      @tactics.choose_then(c => {
        let (ra, m3) = @bool.conj_pair(c)
        finish(initial, link, ra, m3)
      })(store(m2, h[9]))
    })(store(m1, h[8]))
  })(alloc)
}

///|
fn asmgen_entry_internal() -> @tactics.Tactic raise {
  let tm = @common.tm
  let apply = cminorgen_apply
  let target = tm("genv_globalenv((tp : Asm_program))")
  let prologue = @bool.spec(target, thm("asmgen_exec_prologue"))
  let zero = @simp.rewrite_rule(@list.List([
    thm("integers_unsigned_zero"), @bool.conjunct1(thm("asmgen_code_tail_rules")),
  ]))
  seq([
    @tactics.repeat_tac(@tactics.gen_tac), cminorgen_intros(11, h => {
      let available = apply("asmgen_functions_translated", [h[0], h[6]])
      @tactics.choose_then(found => {
        let translated = @simp.rewrite_rule(@list.List([
          thm("asmgen_transf_fundef"), thm("transf_partial_fundef"),
        ]))(@bool.conjunct2(found))
        cminorgen_binds(1, translated, (facts, _) => {
          let tr = facts[0]
          let lookup = apply("asmgen_functions_transl", [h[0], h[6], tr])
          let fits = apply("asmgen_transf_function_no_overflow", [tr])
          let inv = apply("asmgen_transf_function_inv", [tr])
          @tactics.choose_then(frame => {
            let (code, fn_eq) = @bool.conj_pair(frame)
            let body = @simp.rewrite_rule(@list.List([thm("asm_fn_code")]))(
              @equal.ap_term(tm("asm_fn_code"), fn_eq))
            asmgen_entry_memory(h, (alloc, link, ra, mem) => {
              let run = rtlgen_apply(prologue, [body, h[2], h[5], alloc, link, ra])
              @tactics.choose_then(out => {
                let (exec, regs) = @bool.conj_pair(out)
                let (agree, parent) = @bool.conj_pair(regs)
                let start = [exec, fits, h[4], lookup]
                let steps = zero(apply("asmgen_exec_straight_steps_1", start))
                let offset = zero(apply("asmgen_exec_straight_steps_2", start))
                @tactics.choose_then(endpos => {
                  let (pc, tail) = @bool.conj_pair(endpos)
                  let at = apply("asmgen_transl_code_at_pc_rules", [cminorgen_join([h[6], tr, code, tail])])
                  let current = @simp.rewrite_rule(@list.List([@equal.sym(pc)]))(at)
                  let ag = @simp.rewrite_rule(@list.List([@equal.sym(h[10])]))(agree)
                  let running = @simp.rewrite_rule(@list.List([@class.thm("ETA_AX")]))(
                    apply("asmgen_match_running", [h[1], h[6], mem, current]))
                  let related = rtlgen_apply(running, [ag, parent])
                  seq([
                    @tactics.exists_tac(@kernel.rand(@kernel.concl(related))),
                    @tactics.accept_tac(@bool.conj(steps, related)),
                  ])
                })(offset)
              })(run)
            })
          })(inv)
        })
      })(available)
    }),
  ])
}

///|
fn prove_asmgen_entry() -> Unit raise {
  prove_asmgen_entry_regs()
  prove_asmgen_entry_prologue()
  prove_asmgen_case(16, asmgen_entry_external())
  prove_asmgen_case(9, asmgen_entry_builtin())
  prove_asmgen_case(15, asmgen_entry_internal())
}
