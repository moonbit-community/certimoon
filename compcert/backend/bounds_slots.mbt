// CompCert v3.18, backend/Bounds.v, resource bounds on stack slots.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. See LICENSE.
//
// A slot is described by its area, word offset and type. Local slots
// and outgoing arguments use Locations.typesize, measured in words.
// A function also reserves outgoing space for the arguments of calls.

///|
fn define_bounds_slots() -> Unit raise {
  rec_def("bounds_slots_of_locs", @ind_types.thm("list_RECURSION"), (
    #|(bounds_slots_of_locs : (List[Loc]) -> List[(Slot, Int, Typ)])(NIL) == NIL &&
    #|bounds_slots_of_locs(CONS(l, ls)) == (match l {
    #|  S(sl, ofs, ty) => CONS((sl, ofs, ty), bounds_slots_of_locs(ls));
    #|  R(r) => bounds_slots_of_locs(ls)
    #|})
  ))
  def("bounds_slots_of_instr", (
    #|∀ i : Linear_instruction, bounds_slots_of_instr(i) == (match i {
    #|  Linear_Lgetstack(sl, ofs, ty, r) => [(sl, ofs, ty)];
    #|  Linear_Lsetstack(r, sl, ofs, ty) => [(sl, ofs, ty)];
    #|  Linear_Lbuiltin(ef, args, res) => bounds_slots_of_locs(params_of_builtin_args(args));
    #|  other => NIL
    #|})
  ))
  def("bounds_max_over_list", (
    #|∀ valu : (A) -> Int, ∀ l : List[A],
    #|bounds_max_over_list(valu, l) == fold_left((m : Int) => (x : A) => max(m, valu(x)), l, int_of_num(0))
  ))
  def("bounds_max_over_instrs", (
    #|∀ f : Linear_function, ∀ valu : (Linear_instruction) -> Int,
    #|bounds_max_over_instrs(f, valu) == bounds_max_over_list(valu, linear_fn_code(f))
  ))
  def("bounds_max_over_slots_of_instr", (
    #|∀ valu : ((Slot, Int, Typ)) -> Int, ∀ i : Linear_instruction,
    #|bounds_max_over_slots_of_instr(valu, i) == bounds_max_over_list(valu, bounds_slots_of_instr(i))
  ))
  def("bounds_max_over_slots_of_funct", (
    #|∀ f : Linear_function, ∀ valu : ((Slot, Int, Typ)) -> Int,
    #|bounds_max_over_slots_of_funct(f, valu) == bounds_max_over_instrs(f, bounds_max_over_slots_of_instr(valu))
  ))
  for (name, sl) in [("bounds_local_slot", "Local"), ("bounds_outgoing_slot", "Outgoing")] {
    def(name, (
      $|∀ s : (Slot, Int, Typ), \{name}(s) == (match s {
      $|  (\{sl}, ofs, ty) => ofs + locations_typesize(ty);
      #|  other => int_of_num(0)
      #|})
    ))
  }
  def("bounds_outgoing_space", (
    #|∀ i : Linear_instruction, bounds_outgoing_space(i) == (match i {
    #|  Linear_Lcall(sg, ros) => size_arguments(sg);
    #|  other => int_of_num(0)
    #|})
  ))
}
