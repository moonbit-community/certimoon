// CompCert v3.18, backend/Asmgenproof0.v, find_label and tail_nolabel.
// See asmgen.mbt for the license. asm_is_label_correct completes the
// label test from riscV/Asm.v. asmgen_is_tail_trans specializes the
// transitivity of is_tail to assembly code.

///|
fn define_asmgen_tail() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let label = "∀ lbl : Asm_label, "
  let instr = "∀ i : Asm_instruction, "
  let code = "∀ c : Asm_code, "
  let suffix = "∀ k : Asm_code, " + code
  let cases = cases_on("i", "Asm_instruction", "asm_instruction")
  let yes = @tactics.prove(tm(label + instr +
    "asm_is_label(lbl, i) → i == Asm_Plabel(lbl)"), seq([
    gens, cases, rw([thm("asm_is_label")]), @tactics.disch_then(eq => @tactics.subst1_tac(eq)), rw([]),
  ]))
  let no = @tactics.prove(tm(label + instr +
    "i == Asm_Plabel(lbl) → asm_is_label(lbl, i)"), seq([
    gens, @tactics.disch_then(eq => @tactics.subst1_tac(eq)), rw([thm("asm_is_label")]),
  ]))
  lemma("asm_is_label_correct", label + instr +
    "(if asm_is_label(lbl, i) { i == Asm_Plabel(lbl) } else { !(i == Asm_Plabel(lbl)) })",
    seq([gens, @class.cond_cases_tac, op_meson([yes, no])]))
  def("asmgen_find_label", (
    #|(asmgen_find_label : (Asm_label, Asm_code) -> Option[Asm_code])(lbl, NIL) == NONE &&
    #|asmgen_find_label(lbl, CONS(i, c)) ==
    #|  (if asm_is_label(lbl, i) { SOME(c) } else { asmgen_find_label(lbl, c) })
  ))
  def("asmgen_tail_nolabel", suffix + (
    #|asmgen_tail_nolabel(k, c) == (is_tail(k, c) &&
    #|  (∀ lbl : Asm_label, asmgen_find_label(lbl, c) == asmgen_find_label(lbl, k)))
  ))
  let tails = @bool.conjuncts_rule(thm("is_tail_rules")).to_array()
  let pred = thm("asmgen_tail_nolabel")
  let args = "∀ c1 : Asm_code, ∀ c2 : Asm_code, ∀ c3 : Asm_code, "
  lemma("asmgen_is_tail_trans", (
    #|∀ c2 : Asm_code, ∀ c3 : Asm_code, is_tail(c2, c3) →
    #|  (∀ c1 : Asm_code, is_tail(c1, c2) → is_tail(c1, c3))
  ), seq([@tactics.match_mp_tac(thm("is_tail_induct")), op_meson([tails[1]])]))
  lemma("asmgen_tail_nolabel_refl", code + "asmgen_tail_nolabel(c, c)", rw([pred, tails[0]]))
  lemma("asmgen_tail_nolabel_trans", args + (
    #|asmgen_tail_nolabel(c2, c3) → asmgen_tail_nolabel(c1, c2) → asmgen_tail_nolabel(c1, c3)
  ), seq([rw([pred]), op_meson([thm("asmgen_is_tail_trans")])]))
  def("asmgen_nolabel", instr +
    "asmgen_nolabel(i) == (match i { Asm_Plabel(lbl) => F; other => T })")
  let miss = @tactics.prove(tm(instr + "asmgen_nolabel(i) → (∀ lbl : Asm_label, !asm_is_label(lbl, i))"),
    seq([gens, cases, rw([thm("asmgen_nolabel"), thm("asm_is_label")])]))
  lemma("asmgen_tail_nolabel_cons", instr + code + "∀ k : Asm_code, " + (
    #|asmgen_nolabel(i) → asmgen_tail_nolabel(k, c) → asmgen_tail_nolabel(k, CONS(i, c))
  ), seq([
    gens, @tactics.disch_then(h => seq([
      rw([pred, thm("asmgen_find_label"), @drule.match_mp(miss)(h)]), op_meson([tails[1]]),
    ])),
  ]))
  lemma("asmgen_tail_nolabel_find_label", label + suffix +
    "asmgen_tail_nolabel(k, c) → asmgen_find_label(lbl, c) == asmgen_find_label(lbl, k)", op_meson([pred]))
  lemma("asmgen_tail_nolabel_is_tail", suffix +
    "asmgen_tail_nolabel(k, c) → is_tail(k, c)", op_meson([pred]))
}
