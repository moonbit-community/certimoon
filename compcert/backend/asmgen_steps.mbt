// CompCert v3.18, backend/Asmgenproof0.v and riscV/Asmgenproof.v.
// See asmgen.mbt for the license. A single induction gives both the
// nonempty silent execution and the position of its remaining code.

///|
fn prove_asmgen_steps() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let head = asmgen_exec_args + (
    #|∀ c : Asm_code, ∀ rs : Asm_regset, ∀ m : Mem, ∀ c' : Asm_code, ∀ rs' : Asm_regset, ∀ m' : Mem,
    #|asmgen_exec_straight(ge, tf, c, rs, m, c', rs', m') →
    $|list_length_z(asm_fn_code(tf)) <= \{asmgen_max_offset} →
    #|(∀ b : Positive, ∀ ofs : Word[64], rs(Asm_PC) == Vptr(b, ofs) →
    #|  genv_find_funct_ptr(ge, b) == SOME(Internal(tf)) →
    #|  asmgen_code_tail(integers_unsigned(ofs), asm_fn_code(tf), c) →
  )
  let run = "smallstep_plus(asm_step, ge, Asm_State(rs, m), NIL, Asm_State(rs', m'))"
  let tail = (
    #|(∃ ofs' : Word[64], rs'(Asm_PC) == Vptr(b, ofs') &&
    #|   asmgen_code_tail(integers_unsigned(ofs'), asm_fn_code(tf), c'))
  )
  let internal = @bool.conjunct1(thm("asm_step_rules"))
  let execution = @tactics.prove(@common.tm(head + run + " && " + tail + ")"), seq([
    @tactics.match_mp_tac(thm("asmgen_exec_straight_induct")), @tactics.conj_tac, gens,
    cminorgen_intros(2, hs => seq([
      gens, cminorgen_intros(3, facts => {
        let parts = @bool.conjuncts_rule(hs[0]).to_array()
        let label = cminorgen_apply("asmgen_find_instr_tail", [facts[2]])
        let step = @drule.match_mp(internal)(@bool.conj(facts[0],
          @bool.conj(facts[1], @bool.conj(label, parts[0]))))
        let first = cminorgen_apply("smallstep_plus_one", [step])
        let next = @simp.rewrite_rule(@list.List([facts[0], thm("val_offset_ptr")]))(parts[1])
        let suffix = cminorgen_apply("asmgen_code_tail_next_int", [hs[1], facts[2]])
        if parts.length() == 2 {
          let ofs = @kernel.rand(@equal.rhs(@kernel.concl(next)))
          seq([rw([first]), @tactics.exists_tac(ofs), rw([next, suffix])])
        } else {
          let rest = rtlgen_apply(parts[2], [hs[1], next, facts[1], suffix])
          let full = cminorgen_apply("smallstep_plus_trans", [first, @bool.conjunct1(rest)])
          seq([
            @tactics.thenl(@tactics.conj_tac, @list.List([
              seq([@tactics.match_mp_tac(full), rw([thm("eapp"), @lists.thm("APPEND")])]),
              @tactics.accept_tac(@bool.conjunct2(rest)),
            ])),
          ])
        }
      }),
    ])),
  ]))
  for i, conclusion in [run, tail] {
    lemma("asmgen_exec_straight_steps_\{i + 1}", head + conclusion + ")", seq([
      gens, cminorgen_intros(2, hs => seq([
        gens, cminorgen_intros(3, facts => {
          let both = rtlgen_apply(execution, hs + facts)
          @tactics.accept_tac(if i == 0 { @bool.conjunct1(both) } else { @bool.conjunct2(both) })
        }),
      ])),
    ]))
  }
}

///|
fn prove_asmgen_straight_at() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let args = asmgen_context + (
    #|(∀ fb : Positive, ∀ f : Mach_function, ∀ c : Mach_code, ∀ ep : Bool,
    #| ∀ tf : Asm_function, ∀ tc : Asm_code,
  )
  let regs = "∀ rs : Asm_regset, ∀ m : Mem, ∀ rs' : Asm_regset, ∀ m' : Mem, "
  let start = "asmgen_transl_code_at_pc(reloc, genv_globalenv(p), rs(Asm_PC), fb, f, c, ep, tf, tc) → "
  let prefix = "asmgen_exec_straight(genv_globalenv(tp), tf, tc, rs, m, "
  let proof = (jump : Bool) => seq([
    gens, @tactics.disch_then(h => seq([
      gens, cminorgen_intros(if jump { 3 } else { 2 }, facts => {
        let at = @simp.once_rewrite_rule(@list.List([thm("asmgen_transl_code_at_pc_cases")]))(facts[0])
        @tactics.choose_then(fields => {
          let fs = @bool.conjuncts_rule(fields).to_array()
          let size = cminorgen_apply("asmgen_transf_function_no_overflow", [fs[2]])
          let lookup = cminorgen_apply("asmgen_functions_transl", [h, fs[1], fs[2]])
          let rule = if jump { "asmgen_exec_straight_steps_2" } else { "asmgen_exec_straight_steps_1" }
          let result = cminorgen_apply(rule, [facts[facts.length() - 1], size, fs[0], lookup, fs[4]])
          if jump {
            @tactics.choose_then(rest => seq([
              rw([@bool.conjunct1(rest)]), @tactics.match_mp_tac(thm("asmgen_transl_code_at_pc_rules")),
              rw([fs[1], fs[2], facts[1], @bool.conjunct2(rest)]),
            ]))(result)
          } else {
            @tactics.accept_tac(result)
          }
        })(at)
      }),
    ])),
  ])
  lemma("asmgen_exec_straight_exec", args + "∀ c' : Asm_code, " + regs + start + prefix + (
    #|c', rs', m') →
    #|smallstep_plus(asm_step, genv_globalenv(tp), Asm_State(rs, m), NIL, Asm_State(rs', m')))
  ), proof(false))
  let next = "∀ c' : Mach_code, ∀ ep' : Bool, ∀ tc' : Asm_code, "
  lemma("asmgen_exec_straight_at", args + next + regs + start + (
    #|asmgen_transl_code(reloc, f, c', ep') == OK(tc') →
    $|\{prefix}tc', rs', m') →
    #|asmgen_transl_code_at_pc(reloc, genv_globalenv(p), rs'(Asm_PC), fb, f, c', ep', tf, tc'))
  ), proof(true))
}
