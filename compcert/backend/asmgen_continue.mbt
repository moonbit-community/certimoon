// CompCert v3.18, riscV/Asmgenproof.v, exec_straight_steps and branches.
// See asmgen.mbt for the license. Split translation of the continuation
// once when inverting a running state. The local simulation lemmas then
// accept that translation and the actual execution of the prefix.

///|
let asmgen_at_args : String = (
  #|∀ fb : Positive, ∀ f : Mach_function, ∀ c : Mach_code, ∀ ep : Bool,
  #|∀ tf : Asm_function, ∀ tc : Asm_code, ∀ rs : Asm_regset, ∀ t0 : Mem,
)

///|
let asmgen_at_start : String =
  "asmgen_transl_code_at_pc(reloc, genv_globalenv(p), rs(Asm_PC), fb, f, c, ep, tf, tc) → "

///|
let asmgen_at_end : String = (
  #|∀ s : List[Mach_stackframe], ∀ ms : Mach_regset, ∀ sp : Val, ∀ m : Mem,
  #|∀ c' : Mach_code, ∀ rs' : Asm_regset, ∀ t1 : Mem,
)

///|
let asmgen_running_post : String =
  (
    #|(∃ st' : Asm_state,
    #| smallstep_plus(asm_step, genv_globalenv(tp), Asm_State(rs, t0), NIL, st') &&
    #| asmgen_match_states(reloc, genv_globalenv(p), Mach_State(s, fb, sp, c', ms, m), st'))
  )

///|
fn prove_asmgen_continue() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let env = asmgen_context + "(" + asmgen_at_args + asmgen_at_end
  lemma("asmgen_exec_straight_steps", env + "∀ ep' : Bool, ∀ k : Asm_code, " + asmgen_at_start + (
    #|asmgen_transl_code(reloc, f, c', ep') == OK(k) →
    #|asmgen_match_stack(reloc, genv_globalenv(p), s) →
    #|asmgen_exec_straight(genv_globalenv(tp), tf, tc, rs, t0, k, rs', t1) →
    #|asmgen_agree(ms, sp, rs') → mem_extends(m, t1) →
    #|(ep' → rs'(Asm_IR(Asm_X30)) == mach_parent_sp(s)) →
  ) + asmgen_running_post + ")", seq([
    gens, @tactics.disch_then(prog => seq([
      gens, cminorgen_intros(7, h => {
        let run = cminorgen_apply("asmgen_exec_straight_exec", [prog, h[0], h[3]])
        let next = cminorgen_apply("asmgen_exec_straight_at", [prog, h[0], h[1], h[3]])
        let lookup = @simp.rewrite_rule(@list.List([thm("asmgen_transl_code_at_pc_cases")]))(h[0])
        @tactics.choose_then(info => {
          let find = @bool.conjuncts_rule(info).unsafe_nth(1)
          let states = cminorgen_apply("asmgen_match_running", [h[2], find, h[5], next, h[4], h[6]])
          seq([@tactics.exists_tac(@kernel.rand(@kernel.concl(states))), @tactics.accept_tac(@bool.conj(run, states))])
        })(lookup)
      }),
    ])),
  ]))
  // A condition can translate either to the branch alone or to setup
  // instructions followed by the branch. Both paths expose the same
  // fetched instruction, with a possibly empty silent execution.
  lemma("asmgen_exec_straight_opt_fetch", asmgen_context + "(" + asmgen_at_args + (
    #|∀ j : Asm_instruction, ∀ k : Asm_code, ∀ rs' : Asm_regset, ∀ t1 : Mem,
  ) + asmgen_at_start + (
    #|asmgen_exec_straight_opt(genv_globalenv(tp), tf, tc, rs, t0, CONS(j, k), rs', t1) →
    #| (∃ ofs : Word[64], rs'(Asm_PC) == Vptr(fb, ofs) &&
    #|   asmgen_code_tail(integers_unsigned(ofs), asm_fn_code(tf), CONS(j, k)) &&
    #|   smallstep_star(asm_step, genv_globalenv(tp), Asm_State(rs, t0), NIL, Asm_State(rs', t1))))
  ), seq([
    gens, @tactics.disch_then(prog => seq([
      gens, cminorgen_intros(2, h => {
        let at = @simp.rewrite_rule(@list.List([thm("asmgen_transl_code_at_pc_cases")]))(h[0])
        let opt = @simp.rewrite_rule(@list.List([thm("asmgen_exec_straight_opt_cases")]))(h[1])
        @tactics.choose_then(info => {
          let a = @bool.conjuncts_rule(info).to_array()
          let size = cminorgen_apply("asmgen_transf_function_no_overflow", [a[2]])
          let lookup = cminorgen_apply("asmgen_functions_transl", [prog, a[1], a[2]])
          @tactics.disj_cases_then2(same => {
            let ofs = @kernel.rand(@equal.rhs(@kernel.concl(a[0])))
            let refl = @simp.rewrite_rule(@list.List([thm("e0")]))(thm("smallstep_star_refl"))
            seq([@tactics.exists_tac(ofs), rw([same, a[0], a[4], refl])])
          }, run => {
            let next = cminorgen_apply("asmgen_exec_straight_steps_2", [run, size, a[0], lookup, a[4]])
            let plus = cminorgen_apply("asmgen_exec_straight_exec", [prog, h[0], run])
            let star = @drule.match_mp(thm("smallstep_plus_star"))(plus)
            seq([rw([star]), @tactics.accept_tac(next)])
          })(opt)
        })(at)
      }),
    ])),
  ]))
}
