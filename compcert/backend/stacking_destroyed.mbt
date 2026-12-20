// CompCert v3.18, backend/Stackingproof.v. See stacking.mbt for the license.
// On RV64 no registers are destroyed by a stack write. Function entry
// invalidates R30. Floating-point conversions can overwrite F6.

///|
fn prove_stacking_destroyed() -> Unit raise {
  def("stacking_no_callee_saves", (
    #|∀ rl : List[Mreg], stacking_no_callee_saves(rl) == !EX(is_callee_save, rl)
  ))
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let operations = cases_on("op", "Operation", "operation")
  let rules = [thm("stacking_no_callee_saves"), @lists.thm("EX"), thm("is_callee_save")]
  let arg = "∀ chunk : Memory_chunk, ∀ addr : Addressing, "
  let op = "∀ op : Operation, "
  lemma("stacking_destroyed_by_op_caller_save", op + "stacking_no_callee_saves(destroyed_by_op(op))",
    seq([gens, operations, rw([thm("destroyed_by_op")] + rules)]))
  for (name, params, args) in [
    ("destroyed_by_load", arg, "(chunk, addr)"),
    ("destroyed_by_store", arg, "(chunk, addr)"),
    ("destroyed_by_cond", "∀ cond : Condition, ", "(cond)"),
    ("destroyed_by_jumptable", "", ""),
    ("destroyed_by_setstack", "∀ ty : Typ, ", "(ty)"),
    ("destroyed_at_function_entry", "", ""),
  ] {
    lemma("stacking_" + name + "_caller_save", params + "stacking_no_callee_saves(\{name}\{args})",
      rw([thm(name)] + rules))
  }
  lemma("stacking_destroyed_by_setstack_function_entry", (
    #|∀ ty : Typ, ∀ r : Mreg, MEM(r, destroyed_by_setstack(ty)) → MEM(r, destroyed_at_function_entry)
  ), rw([thm("destroyed_by_setstack"), @lists.thm("MEM")]))
  let env = "∀ e : Frame_env, "
  lemma("stacking_transl_destroyed_by_op", op + env +
    "destroyed_by_op(stacking_transl_op(e, op)) == destroyed_by_op(op)", seq([
      gens, operations, rw([thm("stacking_transl_op"), thm("shift_stack_operation"), thm("destroyed_by_op")]),
    ]))
  for name in ["destroyed_by_load", "destroyed_by_store"] {
    lemma("stacking_transl_" + name, arg + env +
      "\{name}(chunk, stacking_transl_addr(e, addr)) == \{name}(chunk, addr)", rw([thm(name)]))
  }
}

///|
fn prove_stacking_ltl_undef() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let regs = "∀ rl : List[Mreg], ∀ ls : Linear_locset, "
  let lookup = @tactics.prove(tm(regs + (
    #|∀ r : Mreg, ltl_undef_regs(rl, ls, R(r)) == (if MEM(r, rl) { Vundef } else { ls(R(r)) })
  )), seq([
    @lists.list_induct_tac, gens, rw([thm("ltl_undef_regs"), @lists.thm("MEM")]),
    @class.asm_cases_tac(tm("(h : Mreg) == (r : Mreg)")),
    kildall_asm_rw([thm("locmap_set"), thm("loc_diff"), @ind_types.injectivity("loc")]),
    @tactics.repeat_tac(@class.cond_cases_tac), op_meson([]),
  ]))
  let reg = "∀ r : Mreg, " + regs
  let read = "ltl_undef_regs(rl, ls, R(r))"
  lemma("stacking_ltl_undef_regs_same", reg + "MEM(r, rl) → \{read} == Vundef",
    seq([gens, @tactics.disch_tac, kildall_asm_rw([lookup])]))
  lemma("stacking_ltl_undef_regs_others", reg + "!MEM(r, rl) → \{read} == ls(R(r))",
    seq([gens, @tactics.disch_tac, kildall_asm_rw([lookup])]))
  lemma("stacking_ltl_undef_regs_slot", "∀ sl : Slot, ∀ ofs : Int, ∀ ty : Typ, " + regs +
    "ltl_undef_regs(rl, ls, S(sl, ofs, ty)) == ls(S(sl, ofs, ty))", seq([
      @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @lists.list_induct_tac,
      kildall_asm_rw([thm("ltl_undef_regs"), thm("locmap_set"), thm("loc_diff"), @ind_types.distinctness("loc")]),
    ]))
  lemma("stacking_undef_regs_type", "∀ ty : Typ, ∀ l : Loc, " + regs +
    "val_has_type(ls(l), ty) → val_has_type(ltl_undef_regs(rl, ls, l), ty)", seq([
      gens, cases_on("l", "Loc", "loc"), rw([lookup, thm("stacking_ltl_undef_regs_slot")]),
      @class.cond_cases_tac, rw([thm("val_has_type")]),
    ]))
}
