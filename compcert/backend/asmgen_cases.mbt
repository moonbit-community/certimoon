// CompCert v3.18, riscV/Asmgenproof.v, cases of step_simulation.
// See asmgen.mbt for the license. Build each local lemma from its actual
// Mach rule, specializing the global environment and the return offsets.
// The simulation proof then applies these lemmas to the inverted step.

///|
fn asmgen_case_name(i : Int) -> String {
  "asmgen_step_" + [
    "label", "getstack", "setstack", "getparam", "op", "load", "store",
    "call", "tailcall", "builtin", "goto", "cond_true", "cond_false",
    "jumptable", "return", "internal", "external", "resume",
  ][i]
}

///|
fn asmgen_step_clause(i : Int) -> (Array[@kernel.Term], Array[@kernel.Term], Array[@kernel.Term]) raise {
  let tm = @common.tm
  let rule = @bool.conjuncts_rule(thm("mach_step_rules")).unsafe_nth(i)
  let (binders, body) = @basics.strip_forall(@kernel.concl(rule))
  let vars = [tm("(reloc : (Positive) -> Bool)"), tm("(p : Mach_program)"), tm("(tp : Asm_program)")]
  let subst = []
  for x in binders.to_array() {
    let (name, ty) = @kernel.dest_var(x)
    let arg = match name {
      "rao" => tm("asmgen_return_address_offset((reloc : (Positive) -> Bool))")
      "ge" => tm("genv_globalenv((p : Mach_program))")
      _ => {
        let y = match name {
          "rs" => @kernel.mk_var("ms", ty)
          "rs'" => @kernel.mk_var("ms'", ty)
          "f" if x == tm("(f : Positive)") => @kernel.mk_var("fb", ty)
          _ => x
        }
        vars.push(y)
        y
      }
    }
    if x != arg { subst.push((arg, x)) }
  }
  let step = @kernel.vsubst(@list.List(subst), body)
  let (inputs, action) = if @basics.is_imp(step) {
    let (ante, result) = @basics.dest_imp(step)
    (@basics.conjuncts(ante).to_array(), result)
  } else {
    ([], step)
  }
  (vars, inputs, @basics.strip_comb(action).1.to_array())
}

///|
/// Running cases include the translation of the remaining code and of
/// the current instruction. Straight-line cases need only the latter.
/// Entry cases have a PC and a saved return address in place of code.
fn asmgen_case_goal(i : Int, straight : Bool) -> @kernel.Term raise {
  let tm = @common.tm
  let mk = linearize_mk
  let (vars, inputs, action) = asmgen_step_clause(i)
  let source = @basics.strip_comb(action[2]).1.to_array()
  let dest = @basics.strip_comb(action[4]).1.to_array()
  let reloc = vars[0]
  let ge = action[1]
  let tge = tm("genv_globalenv((tp : Asm_program))")
  let s = source[0]
  let entry = i == 15 || i == 16
  let sp = if entry { mk("mach_parent_sp", [s]) } else { source[2] }
  let rs = tm("(rs : Asm_regset)")
  let t0 = tm("(t0 : Mem)")
  vars.push(rs)
  vars.push(t0)
  let premises = [
    mk("asmgen_match_prog", [reloc, vars[1], vars[2]]),
    mk("asmgen_match_stack", [reloc, ge, s]),
    mk("asmgen_agree", [tm("(ms : Mach_regset)"), sp, rs]),
    mk("mem_extends", [tm("(m : Mem)"), t0]),
  ]
  let tf = tm("(tf : Asm_function)")
  let tc = tm("(tc : Asm_code)")
  let k = tm("(k : Asm_code)")
  let ep = tm("(ep : Bool)")
  let cached = (regs : @kernel.Term, valid : @kernel.Term) => @bool.mk_imp(valid,
    @basics.mk_eq(@kernel.mk_comb(regs, tm("Asm_IR(Asm_X30)")), mk("mach_parent_sp", [s])))
  if entry {
    premises.push(tm("(rs : Asm_regset)(Asm_PC) == Vptr((fb : Positive), integers_zero)"))
    premises.push(tm("(rs : Asm_regset)(Asm_IR(Asm_X1)) == mach_parent_ra((s : List[Mach_stackframe]))"))
    for h in inputs { premises.push(h) }
  } else {
    premises.push(cached(rs, ep))
    for h in inputs { premises.push(h) }
    let f = tm("(f : Mach_function)")
    if !vars.contains(f) {
      vars.push(f)
      if !straight {
        premises.push(tm("genv_find_funct_ptr(genv_globalenv((p : Mach_program)), (fb : Positive)) == SOME(Internal((f : Mach_function)))"))
      }
    }
    for x in [tf, ep, k, tc] { vars.push(x) }
    let code = source[3]
    let instr = @kernel.rand(@kernel.rator(code))
    let next = mk("asmgen_it1_is_parent", [ep, instr])
    if !straight {
      premises.push(mk("asmgen_transl_code_at_pc", [reloc, ge, @kernel.mk_comb(rs, tm("Asm_PC")),
        source[1], f, code, ep, tf, tc]))
      premises.push(@basics.mk_eq(mk("asmgen_transl_code", [reloc, f, @kernel.rand(code), next]), mk("OK", [k])))
    }
    premises.push(@basics.mk_eq(mk("asmgen_transl_instr", [reloc, f, instr, ep, k]), mk("OK", [tc])))
  }
  let mut result = if straight {
    let out = tm("(out : Asm_regset)")
    let t1 = tm("(t1 : Mem)")
    let next = mk("asmgen_it1_is_parent", [ep, @kernel.rand(@kernel.rator(source[3]))])
    @bool.list_mk_exists(@list.List([out, t1]), @bool.list_mk_conj(@list.List([
      mk("asmgen_exec_straight", [tge, tf, tc, rs, t0, k, out, t1]),
      mk("asmgen_agree", [dest[4], dest[2], out]), mk("mem_extends", [dest[5], t1]), cached(out, next),
    ])))
  } else {
    let target = tm("(st' : Asm_state)")
    @bool.mk_exists(target, @bool.mk_conj(
      mk("smallstep_plus", [tm("asm_step"), tge, mk("Asm_State", [rs, t0]), action[3], target]),
      mk("asmgen_match_states", [reloc, ge, action[4], target])))
  }
  for j = premises.length() - 1; j >= 0; j = j - 1 {
    result = @bool.mk_imp(premises[j], result)
  }
  @bool.list_mk_forall(@list.List(vars), result)
}

///|
fn asmgen_is_regular(i : Int) -> Bool {
  i < 7 || i == 12
}

///|
fn prove_asmgen_case(i : Int, tac : @tactics.Tactic) -> Unit raise {
  let name = asmgen_case_name(i)
  let goal = asmgen_case_goal(i, asmgen_is_regular(i))
  let proof = @tactics.prove(goal, stage(name, tac))
  record(name, proof, "lemma")
}
