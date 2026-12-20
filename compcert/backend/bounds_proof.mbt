// CompCert v3.18, backend/Bounds.v, the WITHIN_BOUNDS judgments
// and correctness for all Linear instructions. See bounds.mbt.

///|
fn define_bounds_within() -> Unit raise {
  let b = "∀ b : Bounds, "
  def("bounds_mreg_within_bounds", b + (
    #|∀ r : Mreg, bounds_mreg_within_bounds(b, r) == (is_callee_save(r) → MEM(r, bounds_used_callee_save(b)))
  ))
  def("bounds_slot_within_bounds", b + (
    #|∀ sl : Slot, ∀ ofs : Int, ∀ ty : Typ, bounds_slot_within_bounds(b, sl, ofs, ty) == (match sl {
    #|  Local => ofs + locations_typesize(ty) <= bounds_bound_local(b);
    #|  Outgoing => ofs + locations_typesize(ty) <= bounds_bound_outgoing(b);
    #|  Incoming => T
    #|})
  ))
  def("bounds_instr_within_bounds", b + (
    #|∀ i : Linear_instruction, bounds_instr_within_bounds(b, i) == (match i {
    #|  Linear_Lgetstack(sl, ofs, ty, r) =>
    #|    bounds_slot_within_bounds(b, sl, ofs, ty) && bounds_mreg_within_bounds(b, r);
    #|  Linear_Lsetstack(r, sl, ofs, ty) => bounds_slot_within_bounds(b, sl, ofs, ty);
    #|  Linear_Lop(op, args, res) => bounds_mreg_within_bounds(b, res);
    #|  Linear_Lload(chunk, addr, args, dst) => bounds_mreg_within_bounds(b, dst);
    #|  Linear_Lcall(sg, ros) => size_arguments(sg) <= bounds_bound_outgoing(b);
    #|  Linear_Lbuiltin(ef, args, res) =>
    #|    (∀ r : Mreg, MEM(r, params_of_builtin_res(res)) || MEM(r, destroyed_by_builtin(ef)) →
    #|      bounds_mreg_within_bounds(b, r)) &&
    #|    (∀ sl : Slot, ∀ ofs : Int, ∀ ty : Typ, MEM(S(sl, ofs, ty), params_of_builtin_args(args)) →
    #|      bounds_slot_within_bounds(b, sl, ofs, ty));
    #|  other => T
    #|})
  ))
  def("bounds_function_within_bounds", (
    #|∀ f : Linear_function, ∀ b : Bounds, bounds_function_within_bounds(f, b) ==
    #|  (∀ i : Linear_instruction, MEM(i, linear_fn_code(f)) → bounds_instr_within_bounds(b, i))
  ))
}

///|
fn prove_bounds_within() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let f = "∀ f : Linear_function, "
  let instr = f + "∀ i : Linear_instruction, "
  let in_code = "MEM(i, linear_fn_code(f)) → "
  let fields = thm("bounds_function_bounds_fields")
  let project = (name : String) => seq([
    rw([fields]), @tactics.match_accept_tac(thm("bounds_" + name + "_bound_raw")),
  ])
  for (area, sl) in [("local", "Local"), ("outgoing", "Outgoing")] {
    lemma("bounds_" + area + "_slot_bound", instr + "∀ ofs : Int, ∀ ty : Typ, " + in_code + (
      $|MEM((\{sl}, ofs, ty), bounds_slots_of_instr(i)) →
      $|  ofs + locations_typesize(ty) <= bounds_bound_\{area}(bounds_function_bounds(f))
    ), project(area + "_slot"))
  }
  lemma("bounds_size_arguments_bound", f + (
    #|∀ sg : Signature, ∀ ros : Sum[Mreg, Positive],
    #|MEM(Linear_Lcall(sg, ros), linear_fn_code(f)) →
    #|  size_arguments(sg) <= bounds_bound_outgoing(bounds_function_bounds(f))
  ), project("size_arguments"))
  lemma("bounds_mreg_is_within_bounds", instr + in_code + (
    #|(∀ r : Mreg, bounds_defined_by_instr(r, i) → bounds_mreg_within_bounds(bounds_function_bounds(f), r))
  ), seq([
    rw([thm("bounds_mreg_within_bounds"), fields]), op_meson([thm("bounds_record_regs_of_function_ok")]),
  ]))
  lemma("bounds_slot_is_within_bounds", instr + in_code + (
    #|(∀ sl : Slot, ∀ ty : Typ, ∀ ofs : Int, MEM((sl, ofs, ty), bounds_slots_of_instr(i)) →
    #|  bounds_slot_within_bounds(bounds_function_bounds(f), sl, ofs, ty))
  ), seq([
    gens, @tactics.disch_tac, gens, cases_on("sl", "Slot", "slot"), rw([thm("bounds_slot_within_bounds")]),
    op_meson([thm("bounds_local_slot_bound"), thm("bounds_outgoing_slot_bound")]),
  ]))
  let reg = thm("bounds_mreg_is_within_bounds")
  let slot = thm("bounds_slot_is_within_bounds")
  lemma("bounds_instr_is_within_bounds", instr + in_code +
    "bounds_instr_within_bounds(bounds_function_bounds(f), i)", seq([
      gens, cases_on("i", "Linear_instruction", "linear_instruction"),
      rw([thm("bounds_instr_within_bounds")]), @tactics.disch_then(h => seq([
        @tactics.mp_tac(@drule.match_mp(reg)(h)), @tactics.mp_tac(@drule.match_mp(slot)(h)),
        rw([thm("bounds_defined_by_instr"), thm("bounds_slots_of_instr"),
          thm("bounds_slots_of_locs_charact"), @lists.thm("MEM")]),
        op_meson([h, thm("bounds_size_arguments_bound")]),
      ])),
    ]))
  lemma("bounds_function_is_within_bounds", f + "bounds_function_within_bounds(f, bounds_function_bounds(f))",
    rw([thm("bounds_function_within_bounds"), thm("bounds_instr_is_within_bounds")]))
  lemma("bounds_stack_data_bound", f + "linear_fn_stacksize(f) <= bounds_bound_stack_data(bounds_function_bounds(f))",
    seq([rw([fields]), @int.int_arith_tac]))
}
