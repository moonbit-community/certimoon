// CompCert's riscV/Asmgenproof.v (v3.18), by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. See LICENSE.

///|
fn prove_asmgen_cond_labels() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let cmp = "∀ c : Comparison, "
  let compare = cases_on("c", "Comparison", "comparison")
  let rd = "∀ rd : Asm_ireg, "
  let regs = "∀ r1 : Asm_ireg0, ∀ r2 : Asm_ireg0, "
  let k = "∀ k : Asm_code, "
  let no_label = thm("asmgen_nolabel")
  let extra = []
  for ty in ["float", "single"] {
    let name = "asmgen_transl_cond_" + ty
    let lemma_name = name + "_nolabel"
    lemma(lemma_name, cmp + (
      #|∀ r1 : Asm_ireg, ∀ r2 : Asm_freg, ∀ r3 : Asm_freg, ∀ insn : Asm_instruction, ∀ normal : Bool,
      $|\{name}(c, r1, r2, r3) == (insn, normal) → asmgen_nolabel(insn)
    ), seq([
      gens, compare, rw([thm(name), @pair.thm("PAIR_EQ")]),
      @tactics.disch_then(h => @tactics.subst1_tac(@equal.sym(@bool.conjunct1(h)))),
      rw([no_label]),
    ]))
    let pair = @common.tm("\{name}((c : Comparison), (r1 : Asm_ireg), (r2 : Asm_freg), (r3 : Asm_freg))")
    let split = @equal.sym(@bool.ispec(pair, @pair.thm("PAIR")))
    extra.push(@bool.gen_all(cminorgen_apply(lemma_name, [split])))
  }
  // A branch names a destination but never introduces a label. The condition
  // operators and their immediate variants only prepend instructions.
  let tail = asmgen_tail_tac()
  for (bits, sign, _) in asmgen_int_cmps {
    let branch = "asmgen_transl_cbranch_int" + bits + sign
    extra.push(@tactics.prove(@common.tm(cmp + regs +
      "∀ lbl : Asm_label, asmgen_nolabel(\{branch}(c, r1, r2, lbl))"),
      seq([gens, compare, rw([thm(branch), no_label])])))
    let cond = "asmgen_transl_cond_int" + bits + sign
    lemma(cond + "_label", cmp + rd + regs + k +
      "asmgen_tail_nolabel(k, \{cond}(c, rd, r1, r2, k))",
      seq([gens, compare, rw([thm(cond)]), tail]))
    let imm = "asmgen_transl_condimm_int" + bits + sign
    lemma(imm + "_label", cmp + rd + "∀ r1 : Asm_ireg, ∀ n : Word[\{bits}], " + k +
      "asmgen_tail_nolabel(k, \{imm}(c, rd, r1, n, k))", seq([
      gens, compare, rw([thm(imm)]), @tactics.repeat_tac(@class.cond_cases_tac), tail,
    ]))
  }
  let prove_tail = asmgen_tail_tac(extra~)
  for branch in [true, false] {
    let name = if branch { "asmgen_transl_cbranch" } else { "asmgen_transl_cond_op" }
    let params = if branch { "∀ lbl : Asm_label, " } else { rd }
    let args = if branch { "args, lbl" } else { "rd, args" }
    let unfold = seq([cases_on("cond", "Condition", "condition"), rw([thm(name), @ind_types.distinctness("res")])])
    let invert = (arity : Int) => seq([
      unfold,
      @tactics.disch_then(h => cminorgen_binds(arity, h, (_, ok) => {
        let eq = @simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))(ok)
        @tactics.subst1_tac(@equal.sym(eq))
      })),
      @tactics.try_tac(@class.cond_cases_tac), prove_tail,
    ])
    // Empty, singleton, pair and longer argument lists exhaust all shapes.
    let split = (v : String, nil : @tactics.Tactic, cons : @tactics.Tactic) =>
      @tactics.thenl(cases_on(v, "List[Mreg]", "list"), @list.List([nil, cons]))
    lemma(name + "_label", "∀ cond : Condition, ∀ args : List[Mreg], " + params + k +
      "∀ code : Asm_code, \{name}(cond, \{args}, k) == OK(code) → asmgen_tail_nolabel(k, code)", seq([
      gens,
      split("args", unfold, split("a1", invert(1), split("a1'", invert(2), unfold))),
    ]))
  }
}
