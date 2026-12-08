// CompCert's backend/Tailcall.v (v3.18), by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. Register, result-type and option tests use HOL equality.

///|
fn define_tailcall() -> Unit raise {
  def(
    "tailcall_is_return",
    (
      #|(tailcall_is_return : (Num, Rtl_function, Positive, Positive) -> Bool)(0, f, pc, rret) == false &&
      #|tailcall_is_return(SUC(n), f, pc, rret) == (match ptree_get(pc, rtl_fn_code(f)) {
      #|  SOME(Ireturn(NONE)) => true;
      #|  SOME(Ireturn(SOME(r))) => r == rret;
      #|  SOME(Inop(s)) => tailcall_is_return(n, f, s, rret);
      #|  SOME(Iop(op, args, dst, s)) => (match is_move_operation(op, args) {
      #|    SOME(src) => if rret == src { tailcall_is_return(n, f, s, dst) } else { false };
      #|    rest => false
      #|  });
      #|  rest => false
      #|})
    ),
  )
  def("tailcall_niter", "tailcall_niter == (5 : Num)")
  def(
    "tailcall_transf_instr",
    (
      #|∀ f : Rtl_function, ∀ pc : Positive, ∀ instr : Rtl_instruction,
      #|tailcall_transf_instr(f, pc, instr) == (match instr {
      #|  Icall(sg, ros, args, res, s) =>
      #|    if tailcall_is_return(tailcall_niter, f, s, res) && tailcall_is_possible(sg) &&
      #|       sig_res(sg) == sig_res(rtl_fn_sig(f))
      #|    { Itailcall(sg, ros, args) } else { instr };
      #|  other => instr
      #|})
    ),
  )
  def(
    "tailcall_transf_function",
    "∀ f : Rtl_function, tailcall_transf_function(f) == (if rtl_fn_stacksize(f) == int_of_num(0) && cc_vararg(sig_cc(rtl_fn_sig(f))) == NONE { rtl_transf_function(tailcall_transf_instr(f), f) } else { f })",
  )
  def(
    "tailcall_transf_fundef",
    "∀ fd : Fundef[Rtl_function], tailcall_transf_fundef(fd) == transf_fundef(tailcall_transf_function, fd)",
  )
  def(
    "tailcall_transf_program",
    "∀ p : Program[Fundef[Rtl_function], Unit], tailcall_transf_program(p) == transform_program(tailcall_transf_fundef, p)",
  )
}
