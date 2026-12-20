// CompCert v3.18, backend/Stacking.v, by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. See LICENSE.
//
// All of Stacking.v is split between this file and stacking_program.mbt.
// The equations follow the source, including the fallbacks on malformed
// stack operands. stacking_transf_function checks typing before emitting code.
// The stack delta for operations, addresses and builtin expressions is
// the start of the Cminor data area. Local and argument slots use their
// own byte offsets.

///|
fn define_stacking_instructions() -> Unit raise {
  def("stacking_offset_local", (
    #|∀ fe : Frame_env, ∀ x : Int, stacking_offset_local(fe, x) == fe_ofs_local(fe) + int_of_num(4) * x
  ))
  def("stacking_offset_arg", (
    #|∀ x : Int, stacking_offset_arg(x) == fe_ofs_arg + int_of_num(4) * x
  ))
  // Both traversals use the same layout as bounds_size_callee_save_area_rec.
  let ty = "mreg_type(r)"
  let sz = "typesize(\{ty})"
  let ofs1 = "align(ofs, \{sz})"
  for (name, instr) in [
    ("stacking_save_callee_save", "Mach_Msetstack(r, integers_repr(\{ofs1}), \{ty})"),
    ("stacking_restore_callee_save", "Mach_Mgetstack(integers_repr(\{ofs1}), \{ty}, r)"),
  ] {
    rec_def(name + "_rec", @ind_types.thm("list_RECURSION"), (
      $|(\{name}_rec : (List[Mreg], Int, Mach_code) -> Mach_code)(NIL, ofs, k) == k &&
      $|\{name}_rec(CONS(r, rl), ofs, k) == CONS(\{instr}, \{name}_rec(rl, \{ofs1} + \{sz}, k))
    ))
    def(name, (
      $|∀ fe : Frame_env, ∀ k : Mach_code, \{name}(fe, k) ==
      $|  \{name}_rec(fe_used_callee_save(fe), fe_ofs_callee_save(fe), k)
    ))
  }
  def("stacking_simplify_store", (
    #|∀ chunk : Memory_chunk, stacking_simplify_store(chunk) ==
    #|  (match chunk {
    #|    Mbool => Mint8unsigned;
    #|    Mint8signed => Mint8unsigned;
    #|    Mint16signed => Mint16unsigned;
    #|    other => chunk
    #|  })
  ))
  def("stacking_simplify_load", (
    #|∀ chunk : Memory_chunk, stacking_simplify_load(chunk) ==
    #|  (match chunk { Mbool => Mint8unsigned; other => chunk })
  ))
  def("stacking_transl_op", (
    #|∀ fe : Frame_env, ∀ op : Operation, stacking_transl_op(fe, op) ==
    #|  shift_stack_operation(fe_stack_data(fe), op)
  ))
  def("stacking_transl_addr", (
    #|∀ fe : Frame_env, ∀ addr : Addressing, stacking_transl_addr(fe, addr) ==
    #|  shift_stack_addressing(fe_stack_data(fe), addr)
  ))
  let local_ofs = "integers_repr(stacking_offset_local(fe, ofs))"
  let arg_ofs = "integers_repr(stacking_offset_arg(ofs))"
  let shifted = "integers_add(ofs, integers_repr(fe_stack_data(fe)))"
  // Well-typed builtin locations are registers or local stack slots.
  rec_def("stacking_transl_builtin_arg", thm("builtin_arg_recursion"), (
    #|(stacking_transl_builtin_arg : (Frame_env, Builtin_arg[Loc]) -> Builtin_arg[Mreg])(fe, BA(l)) ==
    #|  (match l {
    #|    R(r) => BA(r);
    $|    S(Local, ofs, ty) => BA_loadstack(chunk_of_type(ty), \{local_ofs});
    #|    other => BA_int(integers_zero)
    #|  }) &&
    #|stacking_transl_builtin_arg(fe, BA_int(n)) == BA_int(n) &&
    #|stacking_transl_builtin_arg(fe, BA_long(n1)) == BA_long(n1) &&
    #|stacking_transl_builtin_arg(fe, BA_float(n1)) == BA_float(n1) &&
    #|stacking_transl_builtin_arg(fe, BA_single(n)) == BA_single(n) &&
    $|stacking_transl_builtin_arg(fe, BA_loadstack(chunk, ofs)) == BA_loadstack(chunk, \{shifted}) &&
    $|stacking_transl_builtin_arg(fe, BA_addrstack(ofs)) == BA_addrstack(\{shifted}) &&
    #|stacking_transl_builtin_arg(fe, BA_loadglobal(chunk, id, ofs)) == BA_loadglobal(chunk, id, ofs) &&
    #|stacking_transl_builtin_arg(fe, BA_addrglobal(id, ofs)) == BA_addrglobal(id, ofs) &&
    #|stacking_transl_builtin_arg(fe, BA_splitlong(hi, lo)) ==
    #|  BA_splitlong(stacking_transl_builtin_arg(fe, hi), stacking_transl_builtin_arg(fe, lo)) &&
    #|stacking_transl_builtin_arg(fe, BA_addptr(a1, a2)) ==
    #|  BA_addptr(stacking_transl_builtin_arg(fe, a1), stacking_transl_builtin_arg(fe, a2))
  ))
  rec_def("stacking_transl_instr", thm("linear_instruction_recursion"), (
    #|(stacking_transl_instr : (Frame_env, Linear_instruction, Mach_code) -> Mach_code)
    #|  (fe, Linear_Lgetstack(sl, ofs, ty, r), k) ==
    #|  (match sl {
    $|    Local => CONS(Mach_Mgetstack(\{local_ofs}, ty, r), k);
    $|    Incoming => CONS(Mach_Mgetparam(\{arg_ofs}, ty, r), k);
    $|    Outgoing => CONS(Mach_Mgetstack(\{arg_ofs}, ty, r), k)
    #|  }) &&
    #|stacking_transl_instr(fe, Linear_Lsetstack(r, sl, ofs, ty), k) ==
    #|  (match sl {
    $|    Local => CONS(Mach_Msetstack(r, \{local_ofs}, ty), k);
    #|    Incoming => k;
    $|    Outgoing => CONS(Mach_Msetstack(r, \{arg_ofs}, ty), k)
    #|  }) &&
    #|stacking_transl_instr(fe, Linear_Lop(op, args, res), k) ==
    #|  CONS(Mach_Mop(stacking_transl_op(fe, op), args, res), k) &&
    #|stacking_transl_instr(fe, Linear_Lload(chunk, addr, args, dst), k) ==
    #|  CONS(Mach_Mload(stacking_simplify_load(chunk), stacking_transl_addr(fe, addr), args, dst), k) &&
    #|stacking_transl_instr(fe, Linear_Lstore(chunk, addr, args, src), k) ==
    #|  CONS(Mach_Mstore(stacking_simplify_store(chunk), stacking_transl_addr(fe, addr), args, src), k) &&
    #|stacking_transl_instr(fe, Linear_Lcall(sg, ros), k) == CONS(Mach_Mcall(sg, ros), k) &&
    #|stacking_transl_instr(fe, Linear_Ltailcall(sg, ros), k) ==
    #|  stacking_restore_callee_save(fe, CONS(Mach_Mtailcall(sg, ros), k)) &&
    #|stacking_transl_instr(fe, Linear_Lbuiltin(ef, al, result), k) ==
    #|  CONS(Mach_Mbuiltin(ef, MAP(stacking_transl_builtin_arg(fe), al), result), k) &&
    #|stacking_transl_instr(fe, Linear_Llabel(lbl), k) == CONS(Mach_Mlabel(lbl), k) &&
    #|stacking_transl_instr(fe, Linear_Lgoto(lbl), k) == CONS(Mach_Mgoto(lbl), k) &&
    #|stacking_transl_instr(fe, Linear_Lcond(cond, args, lbl), k) == CONS(Mach_Mcond(cond, args, lbl), k) &&
    #|stacking_transl_instr(fe, Linear_Ljumptable(reg, tbl), k) == CONS(Mach_Mjumptable(reg, tbl), k) &&
    #|stacking_transl_instr(fe, Linear_Lreturn, k) == stacking_restore_callee_save(fe, CONS(Mach_Mreturn, k))
  ))
}
