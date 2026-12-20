// CompCert v3.18, backend/RTLgen.v, builtin arguments and results.
// See rtlgen.mbt for the license. Only BA consumes a register. Compound
// arguments consume the left subtree before the right and return the tail.

///|
fn define_rtlgen_builtin() -> Unit raise {
  rec_def("rtlgen_exprlist_of_expr_list", @ind_types.thm("list_RECURSION"), (
    #|(rtlgen_exprlist_of_expr_list : (List[Cminorsel_expr]) -> Cminorsel_exprlist)(NIL) == CminorSel_Enil &&
    #|rtlgen_exprlist_of_expr_list(CONS(a, al)) == CminorSel_Econs(a, rtlgen_exprlist_of_expr_list(al))
  ))
  let cv = "rtlgen_convert_builtin_arg"
  let first = "\{cv}(a1, rl)"
  let second = "\{cv}(a2, SND(\{first}))"
  let combine = (op : String) =>
    "\{cv}(\{op}(a1, a2), rl) == (\{op}(FST(\{first}), FST(\{second})), SND(\{second}))"
  rec_def(cv, thm("builtin_arg_recursion"), (
    #|(rtlgen_convert_builtin_arg : (Builtin_arg[Cminorsel_expr], List[A]) ->
    #|  (Builtin_arg[A], List[A]))(BA(a), rl) ==
    #|  (match rl { NIL => (BA_int(integers_zero), NIL); CONS(r, rs) => (BA(r), rs) }) &&
    #|rtlgen_convert_builtin_arg(BA_int(n), rl) == (BA_int(n), rl) &&
    #|rtlgen_convert_builtin_arg(BA_long(n1), rl) == (BA_long(n1), rl) &&
    #|rtlgen_convert_builtin_arg(BA_float(n1), rl) == (BA_float(n1), rl) &&
    #|rtlgen_convert_builtin_arg(BA_single(n), rl) == (BA_single(n), rl) &&
    #|rtlgen_convert_builtin_arg(BA_loadstack(chunk, ofs), rl) == (BA_loadstack(chunk, ofs), rl) &&
    #|rtlgen_convert_builtin_arg(BA_addrstack(ofs), rl) == (BA_addrstack(ofs), rl) &&
    #|rtlgen_convert_builtin_arg(BA_loadglobal(chunk, id, ofs), rl) == (BA_loadglobal(chunk, id, ofs), rl) &&
    #|rtlgen_convert_builtin_arg(BA_addrglobal(id, ofs), rl) == (BA_addrglobal(id, ofs), rl) &&
    $|\{combine("BA_splitlong")} && \{combine("BA_addptr")}
  ))
  rec_def("rtlgen_convert_builtin_args", @ind_types.thm("list_RECURSION"), (
    #|(rtlgen_convert_builtin_args : (List[Builtin_arg[Cminorsel_expr]], List[A]) ->
    #|  List[Builtin_arg[A]])(NIL, rl) == NIL &&
    #|rtlgen_convert_builtin_args(CONS(a, al), rl) ==
    #|  CONS(FST(rtlgen_convert_builtin_arg(a, rl)),
    #|    rtlgen_convert_builtin_args(al, SND(rtlgen_convert_builtin_arg(a, rl))))
  ))
  let result = "(r : Positive) => rtlgen_ret(BR(r))"
  let bad = @lib.coq_string("RTLgen: bad builtin_res")
  def("rtlgen_convert_builtin_res", (
    #|∀ m : Rtlgen_mapping, ∀ ty : Xtype, ∀ res : Builtin_res[Positive], ∀ s : Rtlgen_state,
    #|rtlgen_convert_builtin_res(m, ty, res, s) ==
    #|  (match res {
    $|    BR(id) => rtlgen_bind(rtlgen_find_var(m, id), \{result}, s);
    $|    BR_none => if ty == Xvoid { rtlgen_ret(BR_none, s) } else { rtlgen_bind(rtlgen_new_reg, \{result}, s) };
    $|    BR_splitlong(hi, lo) => rtlgen_error(msg(\{bad}), s)
    #|  })
  ))
}
