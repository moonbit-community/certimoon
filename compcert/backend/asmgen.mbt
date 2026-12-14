// CompCert's riscV/Asmgen.v (v3.18), by Xavier Leroy, INRIA, and Prashanth
// Mundkur, SRI International. Copyright INRIA. Distributed under the INRIA
// Non-Commercial License Agreement. Mundkur's contributions are reused and
// adapted under a Contributor License Agreement between SRI and INRIA.
//
// The RV64 definitions of ireg_of, freg_of, immediates, comparisons,
// operations and memory accesses are in asmgen_regs, asmgen_immediate,
// asmgen_cond, asmgen_op and asmgen_memory. This file completes the pass.
// As in Selection, reloc supplies SelectOp.symbol_is_relocatable. Both
// traversals thread the flag that says whether X30 holds the parent SP.

///|
let asmgen_reloc : String = "∀ reloc : (Positive) -> Bool, "

///|
let asmgen_function : String = "∀ f : Mach_function, "

///|
let asmgen_args : String = asmgen_reloc + asmgen_function +
  "∀ il : Mach_code, ∀ ep : Bool, "

///|
fn define_asmgen_instructions() -> Unit raise {
  def("asmgen_make_epilogue", asmgen_function + (
    #|∀ k : Asm_code, asmgen_make_epilogue(f, k) ==
    #|  asmgen_loadind_ptr(Asm_X2, mach_fn_retaddr_ofs(f), Asm_X1,
    #|    CONS(Asm_Pfreeframe(mach_fn_stacksize(f), mach_fn_link_ofs(f)), k))
  ))
  let ty = "((Positive) -> Bool, Mach_function, Mach_instruction, Bool, Asm_code) -> Res[Asm_code]"
  rec_def("asmgen_transl_instr", thm("mach_instruction_recursion"), (
    $|(asmgen_transl_instr : \{ty})(reloc, f, Mach_Mgetstack(ofs, ty, dst), ep, k) ==
    #|  asmgen_loadind(Asm_X2, ofs, ty, dst, k) &&
    #|asmgen_transl_instr(reloc, f, Mach_Msetstack(src, ofs, ty), ep, k) ==
    #|  asmgen_storeind(src, Asm_X2, ofs, ty, k) &&
    #|asmgen_transl_instr(reloc, f, Mach_Mgetparam(ofs, ty, dst), ep, k) ==
    #|  bind(asmgen_loadind(Asm_X30, ofs, ty, dst, k), (c : Asm_code) =>
    #|    OK(if ep { c } else { asmgen_loadind_ptr(Asm_X2, mach_fn_link_ofs(f), Asm_X30, c) })) &&
    #|asmgen_transl_instr(reloc, f, Mach_Mop(op, args, res), ep, k) ==
    #|  asmgen_transl_op(reloc, op, args, res, k) &&
    #|asmgen_transl_instr(reloc, f, Mach_Mload(chunk, addr, args, dst), ep, k) ==
    #|  asmgen_transl_load(chunk, addr, args, dst, k) &&
    #|asmgen_transl_instr(reloc, f, Mach_Mstore(chunk, addr, args, src), ep, k) ==
    #|  asmgen_transl_store(chunk, addr, args, src, k) &&
    #|asmgen_transl_instr(reloc, f, Mach_Mcall(sg, ros), ep, k) ==
    #|  (match ros {
    #|    INL(r) => bind(asmgen_ireg_of(r), (r1 : Asm_ireg) => OK(CONS(Asm_Pjal_r(r1, sg), k)));
    #|    INR(symb) => OK(CONS(Asm_Pjal_s(symb, sg), k))
    #|  }) &&
    #|asmgen_transl_instr(reloc, f, Mach_Mtailcall(sg, ros), ep, k) ==
    #|  (match ros {
    #|    INL(r) => bind(asmgen_ireg_of(r), (r1 : Asm_ireg) =>
    #|      OK(asmgen_make_epilogue(f, CONS(Asm_Pj_r(r1, sg), k))));
    #|    INR(symb) => OK(asmgen_make_epilogue(f, CONS(Asm_Pj_s(symb, sg), k)))
    #|  }) &&
    #|asmgen_transl_instr(reloc, f, Mach_Mbuiltin(ef, al, result), ep, k) ==
    #|  OK(CONS(Asm_Pbuiltin(ef, MAP(map_builtin_arg(asm_preg_of), al),
    #|    map_builtin_res(asm_preg_of, result)), k)) &&
    #|asmgen_transl_instr(reloc, f, Mach_Mlabel(lbl), ep, k) == OK(CONS(Asm_Plabel(lbl), k)) &&
    #|asmgen_transl_instr(reloc, f, Mach_Mgoto(lbl), ep, k) == OK(CONS(Asm_Pj_l(lbl), k)) &&
    #|asmgen_transl_instr(reloc, f, Mach_Mcond(cond, args, lbl), ep, k) ==
    #|  asmgen_transl_cbranch(cond, args, lbl, k) &&
    #|asmgen_transl_instr(reloc, f, Mach_Mjumptable(arg, tbl), ep, k) ==
    #|  bind(asmgen_ireg_of(arg), (r : Asm_ireg) => OK(CONS(Asm_Pbtbl(r, tbl), k))) &&
    #|asmgen_transl_instr(reloc, f, Mach_Mreturn, ep, k) ==
    #|  OK(asmgen_make_epilogue(f, CONS(Asm_Pj_r(Asm_X1, mach_fn_sig(f)), k)))
  ))
  def("asmgen_it1_is_parent", (
    #|∀ ep : Bool, ∀ i : Mach_instruction, asmgen_it1_is_parent(ep, i) ==
    #|  (match i {
    #|    Mach_Msetstack(src, ofs, ty) => ep;
    #|    Mach_Mgetparam(ofs, ty, dst) => !(dst == R30);
    #|    Mach_Mop(op, args, res) => ep && !(res == R30);
    #|    other => F
    #|  })
  ))
}

///|
fn define_asmgen_program() -> Unit raise {
  let list = @ind_types.thm("list_RECURSION")
  let ty = "(Positive) -> Bool, Mach_function, Mach_code, Bool"
  let kont = "(Asm_code) -> Res[Asm_code]"
  rec_def("asmgen_transl_code", list, (
    $|(asmgen_transl_code : (\{ty}) -> Res[Asm_code])(reloc, f, NIL, ep) == OK(NIL) &&
    #|asmgen_transl_code(reloc, f, CONS(i, il), ep) ==
    #|  bind(asmgen_transl_code(reloc, f, il, asmgen_it1_is_parent(ep, i)),
    #|    asmgen_transl_instr(reloc, f, i, ep))
  ))
  rec_def("asmgen_transl_code_rec", list, (
    $|(asmgen_transl_code_rec : (\{ty}, \{kont}) -> Res[Asm_code])(reloc, f, NIL, ep, k) == k(NIL) &&
    #|asmgen_transl_code_rec(reloc, f, CONS(i, il), ep, k) ==
    #|  asmgen_transl_code_rec(reloc, f, il, asmgen_it1_is_parent(ep, i),
    #|    (c : Asm_code) => bind(asmgen_transl_instr(reloc, f, i, ep, c), k))
  ))
  def("asmgen_transl_code'", asmgen_args + (
    #|asmgen_transl_code'(reloc, f, il, ep) ==
    #|  asmgen_transl_code_rec(reloc, f, il, ep, (c : Asm_code) => OK(c))
  ))
  let funs = asmgen_reloc + asmgen_function
  def("asmgen_transl_function", funs + (
    #|asmgen_transl_function(reloc, f) ==
    #|  bind(asmgen_transl_code'(reloc, f, mach_fn_code(f), T), (c : Asm_code) =>
    #|    OK(Asm_Mkfunction(mach_fn_sig(f),
    #|      CONS(Asm_Pallocframe(mach_fn_stacksize(f), mach_fn_link_ofs(f)),
    #|        asmgen_storeind_ptr(Asm_X1, Asm_X2, mach_fn_retaddr_ofs(f),
    #|          CONS(Asm_Pcfi_rel_offset(ptrofs_to_int(mach_fn_retaddr_ofs(f))), c))))))
  ))
  let overflow = @lib.coq_string("code size exceeded")
  def("asmgen_transf_function", funs + (
    #|asmgen_transf_function(reloc, f) ==
    #|  bind(asmgen_transl_function(reloc, f), (tf : Asm_function) =>
    $|    if \{asmgen_max_offset} < list_length_z(asm_fn_code(tf)) { Error(msg(\{overflow})) }
    #|    else { OK(tf) })
  ))
  def("asmgen_transf_fundef", asmgen_reloc + (
    #|∀ fd : Mach_fundef, asmgen_transf_fundef(reloc, fd) ==
    #|  transf_partial_fundef(asmgen_transf_function(reloc), fd)
  ))
  def("asmgen_transf_program", asmgen_reloc + (
    #|∀ p : Mach_program, asmgen_transf_program(reloc, p) ==
    #|  transform_partial_program(asmgen_transf_fundef(reloc), p)
  ))
}
