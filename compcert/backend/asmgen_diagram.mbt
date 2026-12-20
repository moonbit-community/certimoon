// CompCert v3.18, riscV/Asmgenproof.v, step_simulation.
// See asmgen.mbt for the license. The diagram reuses the binders of each
// Mach step rule, so the proof of each instruction can be checked alone.

///|
fn asmgen_use_case(
  i : Int, vars : Array[@kernel.Term], facts : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let mut result = @bool.specl(@list.List(vars), thm(asmgen_case_name(i)))
  for j, h in facts {
    result = @bool.mp(result, h) catch {
      e => raise Failure(asmgen_case_name(i) + " premise \{j}: " + @common.show(@kernel.concl(h)) +
        " expected " + @common.show(@basics.dest_imp(@kernel.concl(result)).0) + " " + e.to_string())
    }
  }
  result
}

///|
/// If Mach looked up the current function too, eliminate the extra
/// function witness from the match. Both lookups used the same block.
fn asmgen_current_function(
  lookup : @kernel.Thm, at : @kernel.Thm, facts : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let source = stacking_hyp(facts, "genv_find_funct_ptr")
  let equal = @kernel.trans(@equal.sym(lookup), source)
  let fn_eq = @simp.rewrite_rule(@list.List([
    @ind_types.injectivity("option"), @ind_types.injectivity("fundef"),
  ]))(equal)
  @equal.subs(@list.List([fn_eq]), at)
}

///|
fn asmgen_simulate_running(
  i : Int, vars : Array[@kernel.Term], prog : @kernel.Thm,
  facts : Array[@kernel.Thm], fields : Array[@kernel.Thm],
) -> @tactics.Tactic raise {
  let tm = @common.tm
  let regular = asmgen_is_regular(i)
  let known = vars.contains(tm("(f : Mach_function)"))
  let at = if known { asmgen_current_function(fields[5], fields[6], facts) } else { fields[6] }
  let translated = cminorgen_apply("asmgen_code_at_cons", [at])
  stacking_choose(["(k : Asm_code)"], translated, parts => {
    let (tail, instr) = @bool.conj_pair(parts)
    let additional = if known { [] } else { [tm("(current : Mach_function)")] }
    let args = vars + [tm("(rs : Asm_regset)"), tm("(t0 : Mem)")] + additional +
      ["(tf : Asm_function)", "(ep : Bool)", "(k : Asm_code)", "(tc : Asm_code)"].map(tm)
    let context = [prog, fields[1], fields[2], fields[3], fields[4]] + facts
    if regular {
      let prefix = asmgen_use_case(i, args, context + [instr])
      stacking_choose(["(out : Asm_regset)", "(t1 : Mem)"], prefix, result => {
        let a = @bool.conjuncts_rule(result).to_array()
        @tactics.accept_tac(cminorgen_apply("asmgen_exec_straight_steps",
          [prog, at, tail, fields[1], a[0], a[1], a[2], a[3]]))
      })
    } else {
      let find = if known { [] } else { [fields[5]] }
      @tactics.accept_tac(asmgen_use_case(i, args, context + find + [at, tail, instr]))
    }
  })
}

///|
fn asmgen_simulate_case(
  i : Int, vars : Array[@kernel.Term], prog : @kernel.Thm, facts : Array[@kernel.Thm],
) -> @tactics.ThmTactic {
  if i == 17 {
    let tm = @common.tm
    return matched => seq([
      @tactics.disj2_tac,
      rw([thm("asmgen_measure"), @calc_num.num_reduce_conv(tm("0 < 1")), cminorgen_apply("asmgen_match_resume", [matched])]),
    ])
  }
  let entry = i == 15 || i == 16
  let rule = if entry { "asmgen_match_call_inv" } else { "asmgen_match_running_inv" }
  let regs = ["(rs : Asm_regset)", "(t0 : Mem)"]
  let names = if entry { regs } else {
    regs + ["(current : Mach_function)", "(ep : Bool)", "(tf : Asm_function)", "(tc : Asm_code)"]
  }
  matched => stacking_choose(names, cminorgen_apply(rule, [matched]), info => {
    let fields = @bool.conjuncts_rule(info).to_array()
    seq([
      @tactics.disj1_tac, @tactics.subst1_tac(fields[0]),
      if entry {
        @tactics.accept_tac(asmgen_use_case(i, vars + regs.map(@common.tm),
          [prog] + fields[1:].to_owned() + facts))
      } else {
        asmgen_simulate_running(i, vars, prog, facts, fields)
      },
    ])
  })
}

///|
/// Eliminate the disjunction in mach_step_cases. Keep the premises
/// ordered exactly as in the original step rule, including register
/// update equalities that a general substitution tactic would remove.
fn asmgen_diagram_cases(prog : @kernel.Thm, step : @kernel.Thm) -> @tactics.Tactic raise {
  let cases = @bool.specl(@list.List(linearize_args(@kernel.concl(step))), thm("mach_step_cases"))
  fn handle(i : Int, clause : @kernel.Thm) -> @tactics.Tactic raise {
    let (vars, _, args) = asmgen_step_clause(i)
    // For builtins and external calls the trace is a variable in the
    // rule. Inversion specializes it directly to the observed trace.
    let external = @kernel.is_var(args[3])
    let count = if external { 2 } else { 3 }
    fn open_clause(j : Int, h : @kernel.Thm) -> @tactics.Tactic raise {
      if j < vars.length() && vars[j] == args[3] {
        vars[j] = linearize_args(@kernel.concl(step))[3]
        open_clause(j + 1, h)
      } else if j < vars.length() {
        @tactics.x_choose_then(vars[j])(rest => open_clause(j + 1, rest))(h)
      } else {
        let a = @bool.conjuncts_rule(h).to_array()
        seq(a[:count].to_owned().map(@tactics.subst1_tac) + [
          @tactics.gen_tac, @tactics.disch_then(asmgen_simulate_case(i, vars, prog, a[count:].to_owned())),
        ])
      }
    }
    stage(asmgen_case_name(i), g => open_clause(3, clause)(g))
  }
  fn split(i : Int, h : @kernel.Thm) -> @tactics.Tactic raise {
    if i == 17 {
      handle(i, h)
    } else {
      @tactics.disj_cases_then2(a => handle(i, a), b => split(i + 1, b))(h)
    }
  }
  split(0, @kernel.eq_mp(cases, step))
}

///|
fn prove_asmgen_diagram() -> Unit raise {
  def("asmgen_measure", (
    #|∀ s : Mach_state, asmgen_measure(s) == (match s { Mach_Returnstate(cs, ms, m) => 1; other => 0 })
  ))
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  lemma("asmgen_step_simulation", asmgen_context + (
    #|(∀ s1 : Mach_state, ∀ trace : List[Event], ∀ s2 : Mach_state,
    #| mach_step(asmgen_return_address_offset(reloc), genv_globalenv(p), s1, trace, s2) →
    #| (∀ st : Asm_state, asmgen_match_states(reloc, genv_globalenv(p), s1, st) →
    #|   (∃ st' : Asm_state, smallstep_plus(asm_step, genv_globalenv(tp), st, trace, st') &&
    #|     asmgen_match_states(reloc, genv_globalenv(p), s2, st')) ||
    #|   asmgen_measure(s2) < asmgen_measure(s1) && trace == NIL &&
    #|   asmgen_match_states(reloc, genv_globalenv(p), s2, st)))
  ), seq([
    gens, @tactics.disch_then(prog => seq([
      gens, @tactics.disch_then(step => asmgen_diagram_cases(prog, step)),
    ])),
  ]))
}
