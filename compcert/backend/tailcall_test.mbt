///|
/// The continuation does a nop, copies the call result to a new register,
/// then returns the copy.
fn tailcall_test_main(stacksize : Int) -> String {
  let call = "Icall(signature_main, INR(XO(XH)), NIL, XH, XO(XH))"
  let nop = "Inop(XI(XH))"
  let copy = "Iop(Omove, [XH], XO(XH), XO(XO(XH)))"
  let ret = "Ireturn(SOME(XO(XH)))"
  let code = "Nodes(Node111(Node110(Node010(\{ret}), \{nop}), \{call}, Node010(\{copy})))"
  "Mkfunction(signature_main, NIL, int_of_num(\{stacksize}), \{code}, XH)"
}

///|
test "Tailcall recognizes a nop and a move after a call in an empty stack frame" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let empty = tailcall_test_main(0)
  let nonempty = tailcall_test_main(8)
  let goal = @common.tm(
    "ptree_get(XH, rtl_fn_code(tailcall_transf_function(\{empty}))) == SOME(Itailcall(signature_main, INR(XO(XH)), NIL)) && tailcall_transf_function(\{nonempty}) == \{nonempty}",
  )
  let rules = [
    "tailcall_transf_function", "tailcall_transf_instr", "tailcall_is_return",
    "tailcall_niter", "rtl_transf_function", "rtl_fn_code", "rtl_fn_sig",
    "rtl_fn_stacksize", "ptree_gmap", "option_map", "ptree_get", "ptree_get'",
    "is_move_operation", "signature_main", "sig_res", "sig_cc", "cc_vararg",
    "cc_default", "tailcall_is_possible", "loc_arguments", "loc_arguments_rec",
    "sig_args", "proj_sig_args", "regs_of_rpairs",
  ].map(th)
  let numerals = @int.arith_rule(@common.tm("(5 : Num) == SUC(SUC(SUC(SUC(SUC(0)))))"))
  let nonzero = @int.int_arith(@common.tm("!(int_of_num(8) == int_of_num(0))"))
  let _ = @tactics.prove(
    goal,
    @simp.rewrite_tac(@list.List(rules + [numerals, nonzero, @lists.thm("ALL"), @lists.thm("MAP")])),
  )
}

///|
test "a closed RTL program with a tail call has a forward simulation" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let main = tailcall_test_main(0)
  let callee = "Mkfunction(signature_main, NIL, int_of_num(0), Nodes(Node110(Node010(Ireturn(SOME(XH))), Iop(Ointconst(word(7)), NIL, XH, XO(XH)))), XH)"
  let program = "(Mkprogram([(XH, Gfun(Internal(\{main}))), (XO(XH), Gfun(Internal(\{callee})))], [XH], XH) : Program[Fundef[Rtl_function], Unit])"
  let source = @common.tm(program)
  let matched = @bool.ispec(source, th("tailcall_transf_program_match"))
  let correct = @drule.match_mp(th("tailcall_transf_program_correct"))(matched)
  let expected = @common.tm(
    "smallstep_forward_simulation(rtl_semantics(\{program}), rtl_semantics(tailcall_transf_program(\{program})))",
  )
  if !@kernel.frees(source).is_empty() ||
    !@kernel.hyp(correct).is_empty() ||
    !@basics.aconv(@kernel.concl(correct), expected) {
    raise Failure("expected a closed forward simulation for the Tailcall program")
  }
}
