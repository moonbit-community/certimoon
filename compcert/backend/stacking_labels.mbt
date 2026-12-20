// CompCert v3.18, backend/Stackingproof.v. See stacking.mbt for the license.
// Save and restore code introduces no labels. Branches therefore keep
// the translated suffix even when a function starts with a prologue.

///|
fn stacking_instruction_cases(name : String) -> @tactics.Tactic raise {
  let cases = Array::make(13, @tactics.all_tac)
  cases[0] = cases_on("a0", "Slot", "slot")
  cases[1] = cases_on("a1", "Slot", "slot")
  @tactics.thenl(cases_on(name, "Linear_instruction", "linear_instruction"), @list.List(cases))
}

///|
fn prove_stacking_labels() -> Unit raise {
  let tm = @common.tm
  let gen = @tactics.gen_tac
  let gens = @tactics.repeat_tac(gen)
  let mach = [thm("mach_find_label"), thm("mach_is_label")]
  let label = "∀ lbl : Positive, "
  let registers = "∀ l : List[Mreg], ∀ ofs : Int, ∀ k : Mach_code, "
  let env = "∀ fe : Frame_env, "
  let funcs = "∀ f : Linear_function, ∀ tf : Mach_function, "
  let ok = "stacking_transf_function(f) == OK(tf) → "
  let translated = "stacking_transl_code(\{stacking_env}, c)"
  let tails = @bool.conjuncts_rule(thm("is_tail_rules")).to_array()
  for action in ["save_callee_save", "restore_callee_save"] {
    let rec_name = "stacking_" + action + "_rec"
    let code = "\{rec_name}(l, ofs, k)"
    lemma("stacking_find_label_" + action, label + registers +
      "mach_find_label(lbl, \{code}) == mach_find_label(lbl, k)", seq([
        gen, @lists.list_induct_tac, kildall_asm_rw(mach + [thm(rec_name)]),
      ]))
    lemma("stacking_is_tail_" + action, registers + "is_tail(k, \{code})",
      seq([@lists.list_induct_tac, rw([thm(rec_name), tails[0]]), op_meson([tails[1]])]))
  }
  let instr = [thm("stacking_transl_instr"), thm("stacking_restore_callee_save")]
  let equations = mach + instr + [
    "linear_find_label", "linear_is_label", "stacking_transl_code_nil", "stacking_transl_code_eq",
    "stacking_find_label_restore_callee_save", "option_map",
  ].map(thm)
  lemma("stacking_find_label_transl_code", env + label + (
    #|∀ c : Linear_code, mach_find_label(lbl, stacking_transl_code(fe, c)) ==
    #|  option_map(stacking_transl_code(fe), linear_find_label(lbl, c))
  ), seq([
    gen, gen, @lists.list_induct_tac, rw(equations),
    stacking_instruction_cases("h"), kildall_asm_rw(equations),
    @class.cond_cases_tac, kildall_asm_rw(equations),
  ]))
  let body = [thm("mach_fn_code"), thm("stacking_transl_body"), thm("stacking_save_callee_save")]
  lemma("stacking_transl_find_label", funcs + label + "∀ c : Linear_code, " + ok + (
    #|linear_find_label(lbl, linear_fn_code(f)) == SOME(c) →
    $|mach_find_label(lbl, mach_fn_code(tf)) == SOME(\{translated})
  ), seq([
    gens, cminorgen_intros(2, h => rw(body + [
      cminorgen_apply("stacking_unfold_transf_function", [h[0]]), thm("stacking_find_label_save_callee_save"),
      thm("stacking_find_label_transl_code"), h[1], thm("option_map"),
    ])),
  ]))
  lemma("stacking_find_label_tail", label + (
    #|∀ c : Linear_code, ∀ c' : Linear_code, linear_find_label(lbl, c) == SOME(c') → is_tail(c', c)
  ), op_meson([thm("linearize_is_tail_find_label")]))
  let trans = @tactics.prove(tm((
    #|∀ c2 : Mach_code, ∀ c3 : Mach_code, is_tail(c2, c3) →
    #|  (∀ c1 : Mach_code, is_tail(c1, c2) → is_tail(c1, c3))
  )), seq([@tactics.match_mp_tac(thm("is_tail_induct")), op_meson([tails[1]])]))
  // A tail call or return restores saved registers immediately before
  // the final instruction. The supplied continuation follows both.
  let restore = @tactics.prove(tm((
    #|∀ l : List[Mreg], ∀ ofs : Int, ∀ i : Mach_instruction, ∀ k : Mach_code,
    #|is_tail(k, stacking_restore_callee_save_rec(l, ofs, CONS(i, k)))
  )), op_meson([trans, thm("stacking_is_tail_restore_callee_save")] + tails))
  lemma("stacking_is_tail_transl_instr", env + (
    #|∀ i : Linear_instruction, ∀ k : Mach_code, is_tail(k, stacking_transl_instr(fe, i, k))
  ), seq([
    gens, stacking_instruction_cases("i"), rw(instr + [restore, tails[0]]), op_meson(tails),
  ]))
  lemma("stacking_is_tail_transl_code", env + (
    #|∀ c1 : Linear_code, ∀ c2 : Linear_code, is_tail(c1, c2) →
    #|is_tail(stacking_transl_code(fe, c1), stacking_transl_code(fe, c2))
  ), seq([
    gen, @tactics.match_mp_tac(thm("is_tail_induct")), rw([tails[0], thm("stacking_transl_code_eq")]),
    op_meson([trans, thm("stacking_is_tail_transl_instr")]),
  ]))
  lemma("stacking_is_tail_transf_function", funcs + "∀ c : Linear_code, " + ok +
    "is_tail(c, linear_fn_code(f)) → is_tail(\{translated}, mach_fn_code(tf))", seq([
      gens, @tactics.disch_then(h => rw(body + [cminorgen_apply("stacking_unfold_transf_function", [h])])),
      op_meson([trans, thm("stacking_is_tail_save_callee_save"), thm("stacking_is_tail_transl_code")]),
    ]))
}
