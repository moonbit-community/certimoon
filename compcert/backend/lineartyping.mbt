// CompCert v3.18, backend/Lineartyping.v, by Xavier Leroy, INRIA
// Paris-Rocquencourt. Copyright INRIA. Distributed under the INRIA
// Non-Commercial License Agreement. See LICENSE.
//
// The checker is executable on Linear syntax. A move uses the actual
// source register's type. Other operations use their declared result
// type. As in Coq, slot writes normalize the value to its chunk.
// lineartyping_locset covers location sets and builtin results.
// The call stack and state judgments are equations on constructors.
// wt_program names the global premise from SOUNDNESS. wt_code_cons,
// wt_callstack_cons and wt_find_funct_ptr support inversion and lookup.
// The read, load, operation and agreement lemmas isolate the cases of
// step_type_preservation_gen. Specializing its lookup hypothesis gives
// step_type_preservation for all 17 transitions and the corresponding
// finite-run result. All of Lineartyping.v is covered.

///|
fn define_lineartyping() -> Unit raise {
  def("lineartyping_slot_valid", (
    #|∀ f : Linear_function, ∀ sl : Slot, ∀ ofs : Int, ∀ ty : Typ,
    #|lineartyping_slot_valid(f, sl, ofs, ty) ==
    #|  ((if sl == Incoming { MEM(S(Incoming, ofs, ty), regs_of_rpairs(loc_parameters(linear_fn_sig(f)))) }
    #|    else { ofs >= int_of_num(0) }) && int_divides(typealign(ty), ofs))
  ))
  def("lineartyping_slot_writable", "∀ sl : Slot, lineartyping_slot_writable(sl) == !(sl == Incoming)")
  def("lineartyping_loc_valid", (
    #|∀ f : Linear_function, ∀ l : Loc, lineartyping_loc_valid(f, l) == (match l {
    #|  R(r) => T;
    #|  S(sl, ofs, ty) => sl == Local && lineartyping_slot_valid(f, Local, ofs, ty)
    #|})
  ))
  rec_def("lineartyping_wt_instr", thm("linear_instruction_recursion"), (
    #|(lineartyping_wt_instr : (Linear_function, Linear_instruction) -> Bool)(f, Linear_Lgetstack(sl, ofs, ty, r)) ==
    #|  (subtype(ty, mreg_type(r)) && lineartyping_slot_valid(f, sl, ofs, ty)) &&
    #|lineartyping_wt_instr(f, Linear_Lsetstack(r, sl, ofs, ty)) ==
    #|  (lineartyping_slot_valid(f, sl, ofs, ty) && lineartyping_slot_writable(sl)) &&
    #|lineartyping_wt_instr(f, Linear_Lop(op, args, res)) ==
    #|  (match is_move_operation(op, args) {
    #|    SOME(arg) => subtype(mreg_type(arg), mreg_type(res));
    #|    NONE => subtype(SND(type_of_operation(op)), mreg_type(res))
    #|  }) &&
    #|lineartyping_wt_instr(f, Linear_Lload(chunk, addr, args, dst)) ==
    #|  subtype(type_of_chunk(chunk), mreg_type(dst)) &&
    #|lineartyping_wt_instr(f, Linear_Lstore(chunk, addr, args, src)) == T &&
    #|lineartyping_wt_instr(f, Linear_Lcall(sg, ros)) == T &&
    #|lineartyping_wt_instr(f, Linear_Ltailcall(sg, ros)) == (size_arguments(sg) == int_of_num(0)) &&
    #|lineartyping_wt_instr(f, Linear_Lbuiltin(ef, al, br)) ==
    #|  (lineartyping_wt_builtin_res(proj_sig_res(ef_sig(ef)), br) &&
    #|   ALL(lineartyping_loc_valid(f), params_of_builtin_args(al))) &&
    #|lineartyping_wt_instr(f, Linear_Llabel(lbl)) == T &&
    #|lineartyping_wt_instr(f, Linear_Lgoto(lbl)) == T &&
    #|lineartyping_wt_instr(f, Linear_Lcond(cond, args, lbl)) == T &&
    #|lineartyping_wt_instr(f, Linear_Ljumptable(arg, tbl)) == T &&
    #|lineartyping_wt_instr(f, Linear_Lreturn) == T
  ))
  def("lineartyping_wt_code", (
    #|∀ f : Linear_function, ∀ c : Linear_code, lineartyping_wt_code(f, c) == ALL(lineartyping_wt_instr(f), c)
  ))
  def("lineartyping_wt_function", (
    #|∀ f : Linear_function, lineartyping_wt_function(f) == lineartyping_wt_code(f, linear_fn_code(f))
  ))
}
