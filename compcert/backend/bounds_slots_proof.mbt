// CompCert v3.18, backend/Bounds.v, correctness of the slot scan.
// See bounds_slots.mbt for the license.

///|
fn prove_bounds_slots() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let f = "∀ f : Linear_function, "
  let instr = "∀ i : Linear_instruction, "
  let slots = "∀ valu : ((Slot, Int, Typ)) -> Int, "
  let valu = "∀ valu : (Linear_instruction) -> Int, "
  let in_code = "MEM(i, linear_fn_code(f)) → "
  let nonnegative = " >= int_of_num(0)"
  let ge = @int.int_arith(tm("∀ n : Int, (n >= int_of_num(0)) == (int_of_num(0) <= n)"))
  let max = @int.thm("INT_LE_MAX")
  let refl = @int.thm("INT_LE_REFL")
  lemma("bounds_slots_of_locs_charact", (
    #|∀ sl : Slot, ∀ ofs : Int, ∀ ty : Typ, ∀ l : List[Loc],
    #|MEM((sl, ofs, ty), bounds_slots_of_locs(l)) == MEM(S(sl, ofs, ty), l)
  ), seq([
    @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac,
    @lists.list_induct_tac, rw([thm("bounds_slots_of_locs"), @lists.thm("MEM")]),
    cases_on("h", "Loc", "loc"),
    kildall_asm_rw([@lists.thm("MEM"), @pair.thm("PAIR_EQ"), @ind_types.injectivity("loc"),
      @ind_types.distinctness("loc"), @equal.gsym(@ind_types.distinctness("loc"))]),
  ]))

  // Taking a maximum preserves any existing lower bound. Processing
  // a particular element also makes its value a lower bound.
  let step = tm("(m : Int) => (x : A) => max(m, (valu : (A) -> Int)(x))")
  let list = "∀ valu : (A) -> Int, ∀ l : List[A], "
  let preserve = @bool.ispecl(@list.List([step, tm("(m : Int) => int_of_num(0) <= m")]),
    thm("bounds_fold_left_preserves"))
  let ensure = @bool.ispecl(@list.List([
    step, tm("(m : Int) => (valu : (A) -> Int)((x : A)) <= m"), tm("(x : A)"),
  ]), thm("bounds_fold_left_ensures"))
  let use_fold = (rule : @kernel.Thm) => seq([
    gens, @tactics.mp_tac(rule), rw([thm("bounds_max_over_list"), max, refl]), op_meson([@bool.spec(tm("int_of_num(0)"), refl)]),
  ])
  lemma("bounds_max_over_list_pos", list + "bounds_max_over_list(valu, l)" + nonnegative,
    seq([rw([ge]), use_fold(preserve)]))
  lemma("bounds_max_over_list_bound", list +
    "∀ x : A, MEM(x, l) → valu(x) <= bounds_max_over_list(valu, l)", use_fold(ensure))

  let project = (name : String, rule : String) => seq([
    gens, rw([thm("bounds_" + name)]), @tactics.match_accept_tac(thm("bounds_" + rule)),
  ])
  lemma("bounds_max_over_instrs_pos", f + valu + "bounds_max_over_instrs(f, valu)" + nonnegative,
    project("max_over_instrs", "max_over_list_pos"))
  lemma("bounds_max_over_instrs_bound", f + valu + instr + in_code + "valu(i) <= bounds_max_over_instrs(f, valu)",
    project("max_over_instrs", "max_over_list_bound"))
  lemma("bounds_max_over_slots_of_instr_pos", slots + instr + "bounds_max_over_slots_of_instr(valu, i)" + nonnegative,
    project("max_over_slots_of_instr", "max_over_list_pos"))
  lemma("bounds_max_over_slots_of_instr_bound", slots + instr + (
    #|∀ s : (Slot, Int, Typ), MEM(s, bounds_slots_of_instr(i)) → valu(s) <= bounds_max_over_slots_of_instr(valu, i)
  ), project("max_over_slots_of_instr", "max_over_list_bound"))
  lemma("bounds_max_over_slots_of_funct_pos", f + slots + "bounds_max_over_slots_of_funct(f, valu)" + nonnegative,
    project("max_over_slots_of_funct", "max_over_instrs_pos"))
  lemma("bounds_max_over_slots_of_funct_bound", f + slots + instr + (
    #|∀ s : (Slot, Int, Typ), MEM(i, linear_fn_code(f)) → MEM(s, bounds_slots_of_instr(i)) →
    #|  valu(s) <= bounds_max_over_slots_of_funct(f, valu)
  ), seq([
    gens, @tactics.disch_tac, @tactics.disch_tac, rw([thm("bounds_max_over_slots_of_funct")]),
    @tactics.match_mp_tac(@int.thm("INT_LE_TRANS")),
    @tactics.exists_tac(tm("bounds_max_over_slots_of_instr((valu : ((Slot, Int, Typ)) -> Int), (i : Linear_instruction))")),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      @tactics.match_mp_tac(thm("bounds_max_over_slots_of_instr_bound")),
      @tactics.match_mp_tac(thm("bounds_max_over_instrs_bound")),
    ])), kildall_asm_rw([]),
  ]))

  // Specialize the two nested maxima before packaging them as a
  // bounds record. The outgoing area must also accommodate call arguments.
  let locals = "bounds_max_over_slots_of_funct(f, bounds_local_slot)"
  let outgoing = "max(bounds_max_over_instrs(f, bounds_outgoing_space), bounds_max_over_slots_of_funct(f, bounds_outgoing_slot))"
  let fn_term = tm("(f : Linear_function)")
  for (name, area, bound) in [("local_slot", "Local", locals), ("outgoing_slot", "Outgoing", outgoing)] {
    let slot = tm("(\{area}, (ofs : Int), (ty : Typ))")
    let rule = @bool.ispecl(@list.List([fn_term, tm("bounds_" + name), tm("(i : Linear_instruction)"), slot]),
      thm("bounds_max_over_slots_of_funct_bound"))
    lemma("bounds_" + name + "_bound_raw", f + instr + "∀ ofs : Int, ∀ ty : Typ, " + in_code +
      "MEM((\{area}, ofs, ty), bounds_slots_of_instr(i)) → ofs + locations_typesize(ty) <= \{bound}",
      seq([gens, @tactics.mp_tac(rule), rw([thm("bounds_" + name), max]), op_meson([])]))
  }
  let call = @bool.ispecl(@list.List([fn_term, tm("bounds_outgoing_space"),
    tm("Linear_Lcall((sg : Signature), (ros : Sum[Mreg, Positive]))")]), thm("bounds_max_over_instrs_bound"))
  lemma("bounds_size_arguments_bound_raw", f + (
    #|∀ sg : Signature, ∀ ros : Sum[Mreg, Positive],
    #|MEM(Linear_Lcall(sg, ros), linear_fn_code(f)) → size_arguments(sg) <=
  ) + outgoing, seq([gens, @tactics.mp_tac(call), rw([thm("bounds_outgoing_space"), max]), op_meson([])]))
}
