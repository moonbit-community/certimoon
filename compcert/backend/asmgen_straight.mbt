// CompCert v3.18, backend/Asmgenproof0.v, section STRAIGHTLINE.
// See asmgen.mbt for the license. Both the global environment and the
// current function are explicit. Each instruction advances PC by one.
// The optional relation also admits an empty prefix.

///|
let asmgen_exec_args : String = "∀ ge : Asm_genv, ∀ tf : Asm_function, "

///|
fn define_asmgen_straight() -> Unit raise {
  let env = asmgen_exec_args
  let ty = "(Asm_genv, Asm_function, Asm_code, Asm_regset, Mem, Asm_code, Asm_regset, Mem) -> Bool"
  let start = "∀ i : Asm_instruction, ∀ c : Asm_code, ∀ rs1 : Asm_regset, ∀ m1 : Mem, " +
    "∀ rs2 : Asm_regset, ∀ m2 : Mem, "
  let end = "∀ c' : Asm_code, ∀ rs3 : Asm_regset, ∀ m3 : Mem, "
  let run = "asm_exec_instr(ge, tf, i, rs1, m1) == Asm_Next(rs2, m2)"
  let next = "rs2(Asm_PC) == val_offset_ptr(rs1(Asm_PC), integers_one)"
  let straight = "asmgen_exec_straight(ge, tf, "
  let opt = "asmgen_exec_straight_opt(ge, tf, "
  let head = "CONS(i, c), rs1, m1, "
  let tail = "c, rs2, m2, c', rs3, m3)"
  let result = head + "c', rs3, m3)"
  relation("asmgen_exec_straight", ty, [
    env + start + run + " && " + next + " → " + straight + head + "c, rs2, m2)",
    env + start + end + run + " && " + next + " && " + straight + tail + " → " + straight + result,
  ])
  let state = (n : String) => "∀ c\{n} : Asm_code, ∀ rs\{n} : Asm_regset, ∀ m\{n} : Mem, "
  let src = "c1, rs1, m1, c2, rs2, m2)"
  let dst = "c2, rs2, m2, c3, rs3, m3)"
  let all = straight + "c1, rs1, m1, c3, rs3, m3)"
  relation("asmgen_exec_straight_opt", ty, [
    env + state("") + opt + "c, rs, m, c, rs, m)",
    env + state("1") + state("2") + straight + src + " → " + opt + src,
  ])
  let (one, step) = @bool.conj_pair(thm("asmgen_exec_straight_rules"))
  let (refl, intro) = @bool.conj_pair(thm("asmgen_exec_straight_opt_rules"))
  let curry = @simp.rewrite_rule(@list.List([@equal.gsym(@theorems.thm("IMP_IMP"))]))
  record("asmgen_exec_straight_one", curry(one), "lemma")
  record("asmgen_exec_straight_step", curry(step), "lemma")
  record("asmgen_exec_straight_opt_refl", refl, "lemma")
  record("asmgen_exec_straight_opt_intro", intro, "lemma")
  let trans = "asmgen_exec_straight_trans"
  lemma(trans, env + state("1") + state("2") + straight + src + " → (" +
    state("3") + straight + dst + " → " + all + ")", seq([
      @tactics.match_mp_tac(thm("asmgen_exec_straight_induct")), op_meson([step]),
    ]))
  let prefix = "asmgen_exec_straight_"
  for n in [2, 3] {
    let name = prefix + (if n == 2 { "two" } else { "three" })
    let mut args = ""
    let mut mem = ""
    let mut exec = ""
    let mut pc = ""
    let mut code = "c"
    for j in 1..=n {
      args = args + "∀ i\{j} : Asm_instruction, "
      mem = mem + "∀ rs\{j} : Asm_regset, ∀ m\{j} : Mem, "
      exec = exec + "asm_exec_instr(ge, tf, i\{j}, rs\{j}, m\{j}) == Asm_Next(rs\{j + 1}, m\{j + 1}) → "
      pc = pc + "rs\{j + 1}(Asm_PC) == val_offset_ptr(rs\{j}(Asm_PC), integers_one) → "
      code = "CONS(i\{n + 1 - j}, \{code})"
    }
    let last = "∀ rs\{n + 1} : Asm_regset, ∀ m\{n + 1} : Mem, "
    lemma(name, env + args + "∀ c : Asm_code, " + mem + last + exec + pc + straight +
      "\{code}, rs1, m1, c, rs\{n + 1}, m\{n + 1})",
      op_meson([step, if n == 2 { one } else { thm(prefix + "two") }]))
  }
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let invert = @tactics.disch_then(tailcall_inversion("asmgen_exec_straight_opt", []))
  let combine = env + state("3") + state("1") + state("2")
  lemma(prefix + "opt_left", combine + straight + src + " → " + opt + dst + " → " + all,
    seq([gens, @tactics.disch_tac, invert, op_meson([thm(trans)])]))
  lemma(prefix + "opt_right", combine + opt + src + " → " + straight + dst + " → " + all,
    seq([gens, invert, op_meson([thm(trans)])]))
  let prepend = env + start + end + run + " → " + next + " → " + opt + tail + " → "
  lemma(prefix + "opt_step", prepend + straight + result,
    seq([gens, @tactics.disch_tac, @tactics.disch_tac, invert, op_meson([one, step])]))
  lemma(prefix + "opt_step_opt", prepend + opt + result,
    op_meson([intro, thm(prefix + "opt_step")]))
}

///|
/// The RISC-V semantics groups the 168 instruction cases by class.
fn asmgen_exec_instr_rules() -> Array[@kernel.Thm] {
  ["instr", "word", "long", "jump", "memory", "single", "double", "pseudo"].map(
    name => thm("asm_exec_" + name))
}
