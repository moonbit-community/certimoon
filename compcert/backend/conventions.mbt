// CompCert's backend/Conventions.v (v3.18), by Xavier Leroy (INRIA).
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. See LICENSE.
//
// Differences from Coq:
// - In is MEM, List.map is MAP, List.forallb is ALL, and slot inequality
//   is negated equality. List.fold_left uses lib's fold_left.
// - Locations.typesize is locations_typesize, in stack slots.
// - Require Export Conventions1 is handled by the backend's load order.
//
// tailcall_is_possible_correct is proved in rtltyping_proof.mbt.
// loc_arguments_acceptable_2 is proved in allocation_call_proof.mbt.
// Omitted Coq declarations:
// - zero_size_arguments_tailcall_possible waits for Tailcall.
// - fold_max_outgoing_above,
//   size_arguments_above, loc_arguments_bounded, incoming_slot_in_parameters,
//   locmap_get_set_loc_result and locmap_get_set_loc_result_callee_save wait
//   for the backend passes that use them (Allocation, Stacking, Asmgen).

///|
fn define_conventions() -> Unit raise {
  def(
    "max_outgoing_1",
    (
      #|∀ accu : Int, ∀ l : Loc, max_outgoing_1(accu, l) == (match l {
      #|  S(Outgoing, ofs, ty) => max(accu, ofs + locations_typesize(ty));
      #|  other => accu
      #|})
    ),
  )
  def(
    "max_outgoing_2",
    (
      #|(max_outgoing_2 : (Int, Rpair[Loc]) -> Int)(accu, One(l)) == max_outgoing_1(accu, l) &&
      #|max_outgoing_2(accu, Twolong(l1, l2)) == max_outgoing_1(max_outgoing_1(accu, l1), l2)
    ),
  )
  def(
    "size_arguments",
    "∀ s : Signature, size_arguments(s) == fold_left(max_outgoing_2, loc_arguments(s), int_of_num(0))",
  )
  def(
    "parameter_of_argument",
    (
      #|∀ l : Loc, parameter_of_argument(l) == (match l {
      #|  S(Outgoing, ofs, ty) => S(Incoming, ofs, ty);
      #|  other => l
      #|})
    ),
  )
  def(
    "loc_parameters",
    "∀ s : Signature, loc_parameters(s) == MAP(map_rpair(parameter_of_argument), loc_arguments(s))",
  )
  def(
    "tailcall_possible",
    (
      #|∀ s : Signature, tailcall_possible(s) ==
      #|  (∀ l : Loc, MEM(l, regs_of_rpairs(loc_arguments(s))) →
      #|    (match l { R(r) => T; S(sl, ofs, ty) => F }))
    ),
  )
  def(
    "tailcall_is_possible",
    (
      #|∀ sg : Signature, tailcall_is_possible(sg) ==
      #|  ALL((l : Loc) => match l { R(r) => T; S(sl, ofs, ty) => F },
      #|      regs_of_rpairs(loc_arguments(sg)))
    ),
  )
  def(
    "callee_save_loc",
    (
      #|∀ l : Loc, callee_save_loc(l) == (match l {
      #|  R(r) => is_callee_save(r);
      #|  S(sl, ofs, ty) => !(sl == Outgoing)
      #|})
    ),
  )
  def(
    "agree_callee_save",
    "∀ ls1 : Locmap_t, ∀ ls2 : Locmap_t, agree_callee_save(ls1, ls2) == (∀ l : Loc, callee_save_loc(l) → ls1(l) == ls2(l))",
  )
}
