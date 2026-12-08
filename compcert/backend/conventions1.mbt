// CompCert's riscV/Conventions1.v (v3.18), by Xavier Leroy (INRIA) and
// Prashanth Mundkur (SRI International). Copyright INRIA. The SRI
// contributions are adapted under its contributor agreement with INRIA.
// Distributed under the INRIA Non-Commercial License Agreement. See LICENSE.
//
// Differences from Coq:
// - alloc_regs is a one-constructor datatype with accessors, like AST's
//   signature. allocatable_registers takes HOL's Unit.
// - In is MEM, List.filter is FILTER, and zeq, zle and negb use HOL's
//   equality, integer order and negation. Z.divide is int_divides.
// - Locations.typesize is locations_typesize, in stack slots.
// - The definitions retain Coq's Archi.ptr64 tests. In this port,
//   archi_ptr64 computes to true.
// - loc_arguments_rec uses primitive recursion on the argument type list.
//   Its three location helpers retain the continuation argument.
//
// Omitted Coq declarations:
// - loc_result_type, loc_result_caller_save, loc_result_pair and
//   loc_result_exten wait for the backend passes that use them
//   (Allocation, Stacking, Asmgen).
// - loc_arguments_rec_charact, loc_arguments_acceptable and
//   loc_arguments_main wait for the backend passes that use them
//   (Allocation, Stacking, Asmgen).

///|
fn define_conventions1_registers() -> Unit raise {
  def(
    "is_callee_save",
    (
      #|∀ r : Mreg, is_callee_save(r) == (match r {
      #|  R8 => T; R9 => T;
      #|  R18 => T; R19 => T; R20 => T; R21 => T; R22 => T;
      #|  R23 => T; R24 => T; R25 => T; R26 => T; R27 => T;
      #|  F8 => T; F9 => T;
      #|  F18 => T; F19 => T; F20 => T; F21 => T; F22 => T;
      #|  F23 => T; F24 => T; F25 => T; F26 => T; F27 => T;
      #|  other => F
      #|})
    ),
  )
  def(
    "int_caller_save_regs",
    "int_caller_save_regs == [R5, R6, R7, R10, R11, R12, R13, R14, R15, R16, R17, R28, R29, R30]",
  )
  def(
    "float_caller_save_regs",
    "float_caller_save_regs == [F0, F1, F2, F3, F4, F5, F6, F7, F10, F11, F12, F13, F14, F15, F16, F17, F28, F29, F30, F31]",
  )
  def(
    "int_callee_save_regs",
    "int_callee_save_regs == [R8, R9, R18, R19, R20, R21, R22, R23, R24, R25, R26, R27]",
  )
  def(
    "float_callee_save_regs",
    "float_callee_save_regs == [F8, F9, F18, F19, F20, F21, F22, F23, F24, F25, F26, F27]",
  )
  def(
    "destroyed_at_call",
    "destroyed_at_call == FILTER((r : Mreg) => !is_callee_save(r), all_mregs)",
  )
  def("dummy_int_reg", "dummy_int_reg == R6")
  def("dummy_float_reg", "dummy_float_reg == F0")
  def("callee_save_type", "callee_save_type == mreg_type")
  let integer = [for n in 5..<31 => "is_float_reg(R\{n}) == F"]
  let floating = [for n in 0..<32 => "is_float_reg(F\{n}) == T"]
  define_mreg_cases("is_float_reg", integer + floating)
  datatype(
    "alloc_regs",
    "enum Alloc_regs { Mk_alloc_regs(List[Mreg], List[Mreg], List[Mreg], List[Mreg]) }",
  )
  for (field, value) in [
    ("preferred_int_regs", "pi"), ("remaining_int_regs", "ri"),
    ("preferred_float_regs", "pf"), ("remaining_float_regs", "rf"),
  ] {
    def(
      field,
      "\{field}(Mk_alloc_regs(pi, ri, pf, rf)) == \{value}",
    )
  }
  def(
    "allocatable_registers",
    (
      #|∀ u : Unit, allocatable_registers(u) ==
      #|  Mk_alloc_regs(
      #|    [R10, R11, R12, R13, R14, R15],
      #|    APPEND([R5, R6, R7, R16, R17, R28, R29, R30], int_callee_save_regs),
      #|    float_caller_save_regs, float_callee_save_regs)
    ),
  )
}

///|
fn define_conventions1() -> Unit raise {
  define_conventions1_registers()
  def(
    "loc_result",
    (
      #|∀ s : Signature, loc_result(s) == (match proj_sig_res(s) {
      #|  Tint => One(R10); Tany32 => One(R10);
      #|  Tfloat => One(F10); Tsingle => One(F10); Tany64 => One(F10);
      #|  Tlong => if archi_ptr64 { One(R10) } else { Twolong(R11, R10) }
      #|})
    ),
  )
  def("int_param_regs", "int_param_regs == [R10, R11, R12, R13, R14, R15, R16, R17]")
  def("float_param_regs", "float_param_regs == [F10, F11, F12, F13, F14, F15, F16, F17]")
  def("float_extra_param_regs", "float_extra_param_regs == [F0, F1, F2, F3, F4, F5, F6, F7]")
  def(
    "int_arg",
    (
      #|∀ ri : Int, ∀ rf : Int, ∀ ofs : Int, ∀ ty : Typ, ∀ rec : (Int, Int, Int) -> List[Rpair[Loc]],
      #|int_arg(ri, rf, ofs, ty, rec) == (match list_nth_z(int_param_regs, ri) {
      #|  SOME(r) => CONS(One(R(r)), rec(ri + int_of_num(1), rf, ofs));
      #|  NONE =>
      #|    LET((aligned : Int) =>
      #|      CONS(One(S(Outgoing, aligned, ty)),
      #|           rec(ri, rf, aligned + (if archi_ptr64 { int_of_num(2) } else { locations_typesize(ty) }))),
      #|      align(ofs, locations_typesize(ty)))
      #|})
    ),
  )
  def(
    "float_arg",
    (
      #|∀ va : Bool, ∀ ri : Int, ∀ rf : Int, ∀ ofs : Int, ∀ ty : Typ, ∀ rec : (Int, Int, Int) -> List[Rpair[Loc]],
      #|float_arg(va, ri, rf, ofs, ty, rec) ==
      #|  (match list_nth_z((if va { NIL } else { float_param_regs }), rf) {
      #|    SOME(r) => CONS(One(R(r)), rec(ri, rf + int_of_num(1), ofs));
      #|    NONE =>
      #|      LET((regpair : Bool) =>
      #|        LET((ri' : Int) =>
      #|          match list_nth_z(float_extra_param_regs, ri') {
      #|            SOME(r) =>
      #|              CONS(One(R(r)),
      #|                   rec(ri' + (if archi_ptr64 { int_of_num(1) } else { locations_typesize(ty) }),
      #|                       rf, if regpair && ri' == int_of_num(7) { ofs + int_of_num(1) } else { ofs }));
      #|            NONE =>
      #|              LET((aligned : Int) =>
      #|                CONS(One(S(Outgoing, aligned, ty)),
      #|                     rec(ri', rf, aligned + (if archi_ptr64 { int_of_num(2) } else { locations_typesize(ty) }))),
      #|                align(ofs, locations_typesize(ty)))
      #|          },
      #|          if va && regpair { align(ri, int_of_num(2)) } else { ri }),
      #|        !archi_ptr64 && locations_typesize(ty) == int_of_num(2))
      #|  })
    ),
  )
  def(
    "split_long_arg",
    (
      #|∀ va : Bool, ∀ ri : Int, ∀ rf : Int, ∀ ofs : Int, ∀ rec : (Int, Int, Int) -> List[Rpair[Loc]],
      #|split_long_arg(va, ri, rf, ofs, rec) ==
      #|  LET((ri' : Int) =>
      #|    match (list_nth_z(int_param_regs, ri'), list_nth_z(int_param_regs, ri' + int_of_num(1))) {
      #|      (SOME(r1), SOME(r2)) => CONS(Twolong(R(r2), R(r1)), rec(ri' + int_of_num(2), rf, ofs));
      #|      (SOME(r1), NONE) =>
      #|        CONS(Twolong(S(Outgoing, ofs, Tint), R(r1)), rec(ri' + int_of_num(1), rf, ofs + int_of_num(1)));
      #|      (NONE, other) =>
      #|        LET((aligned : Int) =>
      #|          CONS(Twolong(S(Outgoing, aligned + int_of_num(1), Tint), S(Outgoing, aligned, Tint)),
      #|               rec(ri', rf, aligned + int_of_num(2))),
      #|          align(ofs, int_of_num(2)))
      #|    },
      #|    if va { align(ri, int_of_num(2)) } else { ri })
    ),
  )
  let arguments_rec = @recursion.new_recursive_definition(
    @ind_types.thm("list_RECURSION"),
  )(@common.tm(
    (
      #|(loc_arguments_rec : (List[Typ], Int, Int, Int, Int) -> List[Rpair[Loc]])(NIL, fixed, ri, rf, ofs) == NIL &&
      #|loc_arguments_rec(CONS(ty, tys), fixed, ri, rf, ofs) ==
      #|  LET((rec : (Int, Int, Int) -> List[Rpair[Loc]]) =>
      #|    match ty {
      #|      Tint => int_arg(ri, rf, ofs, ty, rec);
      #|      Tany32 => int_arg(ri, rf, ofs, ty, rec);
      #|      Tsingle => float_arg(fixed <= int_of_num(0), ri, rf, ofs, ty, rec);
      #|      Tlong => if archi_ptr64 { int_arg(ri, rf, ofs, ty, rec) }
      #|               else { split_long_arg(fixed <= int_of_num(0), ri, rf, ofs, rec) };
      #|      Tfloat => float_arg(fixed <= int_of_num(0), ri, rf, ofs, ty, rec);
      #|      Tany64 => float_arg(fixed <= int_of_num(0), ri, rf, ofs, ty, rec)
      #|    },
      #|    loc_arguments_rec(tys, fixed - int_of_num(1)))
    ),
  ))
  record("loc_arguments_rec", arguments_rec, "definition")
  def(
    "fixed_arguments",
    (
      #|∀ s : Signature, fixed_arguments(s) == (match cc_vararg(sig_cc(s)) {
      #|  SOME(n) => n;
      #|  NONE => list_length_z(sig_args(s))
      #|})
    ),
  )
  def(
    "loc_arguments",
    "∀ s : Signature, loc_arguments(s) == loc_arguments_rec(proj_sig_args(s), fixed_arguments(s), int_of_num(0), int_of_num(0), int_of_num(0))",
  )
  def(
    "loc_argument_acceptable",
    (
      #|∀ l : Loc, loc_argument_acceptable(l) == (match l {
      #|  R(r) => !is_callee_save(r);
      #|  S(Outgoing, ofs, ty) => ofs >= int_of_num(0) && int_divides(typealign(ty), ofs);
      #|  other => F
      #|})
    ),
  )
  def("return_value_needs_normalization", "∀ ty : Xtype, return_value_needs_normalization(ty) == F")
  def("parameter_needs_normalization", "∀ ty : Xtype, parameter_needs_normalization(ty) == F")
}
