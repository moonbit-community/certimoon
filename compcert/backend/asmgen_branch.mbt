// CompCert v3.18, riscV/Asmgenproof1.v, conditional branches.
// See asmgen.mbt for the license.

///|
fn asmgen_branch_cmp(bits : String, sign : String) -> (String, String, String) {
  let suffix = if bits == "32" { "" } else { "l" }
  let un = if sign == "u" { "u" } else { "" }
  let ptr = if sign == "u" { "mem_valid_pointer(m), " } else { "" }
  ("cmp" + suffix + un, ptr, if bits == "32" { "asm_get0w" } else { "asm_get0l" })
}

///|
// Equality instructions accept unsigned values and pointers. When the
// signed comparison succeeds the operands must actually be integers.
fn asmgen_signed_equality(bits : String, c : String) -> @kernel.Thm raise {
  let (s, _, _) = asmgen_branch_cmp(bits, "s")
  let (u, _, _) = asmgen_branch_cmp(bits, "u")
  let lemma = @tactics.prove(@common.tm((
    $|∀ m : Mem, ∀ x : Val, ∀ y : Val, ∀ b : Bool,
    $|val_\{s}_bool(\{c}, x, y) == SOME(b) →
    $|val_\{u}_bool(mem_valid_pointer(m), \{c}, x, y) == SOME(b)
  )), seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    cases_on("x", "Val", "val"), cases_on("y", "Val", "val"),
    rw([thm("val_" + s + "_bool"), thm("val_" + u + "_bool"),
      @ind_types.distinctness("option"), @equal.gsym(@ind_types.distinctness("option")),
      thm("integers_cmp"), thm("integers_cmpu")]),
  ]))
  @bool.spec(@common.tm("(m : Mem)"), lemma)
}

///|
fn asmgen_branch_swap(cmp : String, sign : String, c : String) -> @kernel.Thm raise {
  let swap = thm("swap_" + cmp + "_bool")
  let swap = if sign == "u" {
    @bool.spec(@common.tm("mem_valid_pointer((m : Mem))"), swap)
  } else { swap }
  @simp.rewrite_rule(@list.List([thm("swap_comparison")]))(@bool.spec(@common.tm(c), swap))
}

///|
fn prove_asmgen_branch() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let env = asmgen_exec_args
  let exec = asmgen_exec_instr_rules()
  let cases = cases_on("cmp", "Comparison", "comparison")
  for (bits, sign, _) in asmgen_int_cmps {
    let (cmp, ptr, get) = asmgen_branch_cmp(bits, sign)
    let name = "asmgen_transl_cbranch_int" + bits + sign
    let swaps = ["Clt", "Cge"].map(c => asmgen_branch_swap(cmp, sign, c))
    let direct = @tactics.disch_then(h => rw([h]))
    let eq = (c : String) => {
      if sign == "u" { direct } else {
        let same = asmgen_signed_equality(bits, c)
        @tactics.disch_then(h => rw([@drule.match_mp(same)(h)]))
      }
    }
    lemma(name + "_correct", env + (
      #|∀ cmp : Comparison, ∀ r1 : Asm_ireg0, ∀ r2 : Asm_ireg0,
      #|∀ lbl : Asm_label, ∀ rs : Asm_regset, ∀ m : Mem, ∀ b : Bool,
      $|val_\{cmp}_bool(\{ptr}cmp, \{get}(rs, r1), \{get}(rs, r2)) == SOME(b) →
      $|asm_exec_instr(ge, tf, \{name}(cmp, r1, r2, lbl), rs, m) ==
      #|asm_eval_branch(tf, lbl, rs, m, SOME(b))
    ), seq([
      gens, @tactics.thenl(seq([cases, rw([thm(name)] + exec + swaps)]),
        @list.List([eq("Ceq"), eq("Cne"), direct, direct, direct, direct])),
    ]))
  }
  let nz = @drule.match_mp(thm("integers_eq_false"))(thm("integers_one_not_zero"))
  lemma("asmgen_branch_on_X31", env + (
    #|∀ normal : Bool, ∀ lbl : Asm_label, ∀ rs : Asm_regset, ∀ m : Mem, ∀ b : Bool,
    #|rs(Asm_IR(Asm_X31)) == val_of_bool(normal == b) →
    #|asm_exec_instr(ge, tf, (if normal { Asm_Pbnew(Asm_X(Asm_X31), Asm_X0, lbl) }
    #|                      else { Asm_Pbeqw(Asm_X(Asm_X31), Asm_X0, lbl) }), rs, m) ==
    #|asm_eval_branch(tf, lbl, rs, m, SOME(b))
  ), seq([
    gens, @class.bool_cases_tac(tm("(normal : Bool)")), @class.bool_cases_tac(tm("(b : Bool)")),
    @tactics.disch_then(h => rw(exec + [
      h, thm("asm_get0w"), thm("val_cmpu_bool"), thm("val_of_bool"), thm("vtrue"),
      thm("vfalse"), thm("integers_cmpu"), thm("integers_eq_true"), nz,
    ])),
  ]))
  for (kind, cmp, fp) in [("float", "val_cmpf", "float"), ("single", "val_cmpfs", "float32")] {
    let name = "asmgen_transl_cond_" + kind
    let swap = (c : String) => @simp.rewrite_rule(@list.List([thm("swap_comparison")]))(
      @bool.spec(tm(c), thm(fp + "_cmp_swap")))
    let tests = @tactics.prove(tm((
      #|∀ x : Val, ∀ y : Val,
      $|val_notbool(\{cmp}(Cne, x, y)) == \{cmp}(Ceq, x, y) &&
      $|\{cmp}(Cgt, x, y) == \{cmp}(Clt, y, x) &&
      $|\{cmp}(Cge, x, y) == \{cmp}(Cle, y, x)
    )), seq([
      gens, cases_on("x", "Val", "val"), cases_on("y", "Val", "val"),
      rw([thm(cmp), thm(cmp + "_bool"), @equal.gsym(thm("notbool_negb_3")),
        thm("option_map"), thm(fp + "_cmp_ne_eq"), swap("Clt"), swap("Cle")]),
    ]))
    let v = "\{cmp}(cmp, rs(Asm_FR(r1)), rs(Asm_FR(r2)))"
    lemma(name + "_correct", env + (
      #|∀ rs : Asm_regset, ∀ m : Mem, ∀ cmp : Comparison, ∀ rd : Asm_ireg,
      #|∀ r1 : Asm_freg, ∀ r2 : Asm_freg, ∀ insn : Asm_instruction, ∀ normal : Bool, ∀ v : Val,
      $|\{name}(cmp, rd, r1, r2) == (insn, normal) →
      $|v == (if normal { \{v} } else { val_notbool(\{v}) }) →
      #|asm_exec_instr(ge, tf, insn, rs, m) == Asm_Next(asm_nextinstr(emap_set(Asm_IR(rd), v, rs)), m)
    ), seq([
      gens, cases, rw([thm(name), @pair.thm("PAIR_EQ")]),
      cminorgen_intros(2, hs => {
        let (insn, normal) = @bool.conj_pair(hs[0])
        seq([@tactics.subst1_tac(@equal.sym(insn)), rw([hs[1], normal, tests] + exec)])
      }),
    ]))
  }
}
