// CompCert v3.18, riscV/Asmgenproof.v, exec_straight_opt_steps_goto.
// See asmgen.mbt for the license. The registers passed to goto_label
// need only agree on the PC with the branch input. This also covers a
// jump table, which clobbers X6 and X31 before jumping.

///|
fn prove_asmgen_goto() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let apply = cminorgen_apply
  let nil = tm("(NIL : List[Event])")
  let empty = @tactics.prove(tm("(NIL : List[Event]) == eapp(NIL, NIL)"),
    rw([thm("eapp"), @lists.thm("APPEND")]))
  let notpc = @tactics.prove(tm("!asm_data_preg(Asm_PC)"), rw([thm("asm_data_preg")]))
  let keep = @tactics.prove(tm((
    #|∀ ms : Mach_regset, ∀ sp : Val, ∀ regs : Asm_regset, ∀ out : Asm_regset,
    #|asmgen_agree(ms, sp, regs) → (∀ r : Asm_preg, !(r == Asm_PC) → out(r) == regs(r)) →
    #|asmgen_agree(ms, sp, out)
  )), seq([
    gens, cminorgen_intros(2, h => seq([
      @tactics.match_mp_tac(apply("asmgen_agree_exten", [h[0]])), gens,
      @tactics.disch_then(data => @tactics.accept_tac(@drule.match_mp(h[1])(
        apply("asmgen_data_diff", [data, notpc])))),
    ])),
  ]))
  let head = asmgen_context + "(" + asmgen_at_args + asmgen_at_end + (
    #|∀ lbl : Positive, ∀ j : Asm_instruction, ∀ k : Asm_code, ∀ regs : Asm_regset,
    #|asmgen_match_stack(reloc, genv_globalenv(p), s) → mem_extends(m, t1) →
    #|genv_find_funct_ptr(genv_globalenv(p), fb) == SOME(Internal(f)) →
    #|mach_find_label(lbl, mach_fn_code(f)) == SOME(c') →
  ) + asmgen_at_start
  let finish = (
    #|(genv_globalenv(tp), tf, tc, rs, t0, CONS(j, k), rs', t1) →
    #|asmgen_agree(ms, sp, regs) → regs(Asm_PC) == rs'(Asm_PC) →
    #|asm_exec_instr(genv_globalenv(tp), tf, j, rs', t1) == asm_goto_label(tf, lbl, regs, t1) →
  ) + asmgen_running_post + ")"
  let name = "asmgen_exec_straight_opt_steps_goto"
  lemma(name, head + "asmgen_exec_straight_opt" + finish, seq([
    gens, @tactics.disch_then(prog => seq([
      gens, cminorgen_intros(9, h => {
        let at = @simp.once_rewrite_rule(@list.List([thm("asmgen_transl_code_at_pc_cases")]))(h[4])
        let fetched = apply("asmgen_exec_straight_opt_fetch", [prog, h[4], h[5]])
        @tactics.x_choose_then(tm("(pos : Word[64])"))(info => {
          let translated = @bool.conjuncts_rule(info).unsafe_nth(2)
          let lookup = apply("asmgen_functions_transl", [prog, h[2], translated])
          @tactics.x_choose_then(tm("(ofs : Word[64])"))(body => {
            let a = @bool.conjuncts_rule(body).to_array()
            let pc = @kernel.trans(h[7], a[0])
            let jump = @bool.spec(tm("(t1 : Mem)"),
              apply("asmgen_find_label_goto_label", [h[2], translated, pc, h[3]]))
            stacking_choose(["(tc' : Asm_code)", "(out : Asm_regset)"], jump, result => {
              let b = @bool.conjuncts_rule(result).to_array()
              let instr = apply("asmgen_find_instr_tail", [a[1]])
              let exec = @kernel.trans(h[8], b[0])
              let step = @drule.match_mp(@bool.conjunct1(thm("asm_step_rules")))(
                unusedglob_conjoin([a[0], lookup, instr, exec]))
              let dest = @kernel.rand(@kernel.concl(step))
              let right = @bool.specl(@list.List([nil, dest, nil]), apply("smallstep_plus_right", [a[2]]))
              let run = @bool.mp(@bool.mp(right, step), empty)
              let agree = rtlgen_apply(keep, [h[6], b[2]])
              let states = @simp.rewrite_rule(@list.List([]))(
                apply("asmgen_match_running", [h[0], h[2], h[1], b[1], agree]))
              seq([@tactics.exists_tac(dest), @tactics.accept_tac(@bool.conj(run, states))])
            })
          })(fetched)
        })(at)
      }),
    ])),
  ]))
  lemma("asmgen_exec_straight_steps_goto", head + "asmgen_exec_straight" + finish, seq([
    gens, @tactics.disch_then(prog => seq([
      gens, cminorgen_intros(9, h => {
        let opt = apply("asmgen_exec_straight_opt_intro", [h[5]])
        @tactics.accept_tac(apply(name, [prog, h[0], h[1], h[2], h[3], h[4], opt, h[6], h[7], h[8]]))
      }),
    ])),
  ]))
}
