// CompCert v3.18, backend/RTLgen.v and RTLgenspec.v. See rtlgen.mbt
// for the license. Reserve labels before allocating registers. Even a
// void function allocates a return register, but its Ireturn ignores it.

///|
let rtlgen_function_params : String = "∀ likely : \{rtlgen_likely}, ∀ f : Cminorsel_function, "

///|
fn define_rtlgen_function() -> Unit raise {
  let ret = "rtlgen_ret_reg(cminorsel_fn_sig(f), rret)"
  def("rtlgen_transl_fun", rtlgen_function_params + (
    #|∀ s : Rtlgen_state, rtlgen_transl_fun(likely, f, s) ==
    #|  rtlgen_bind(rtlgen_reserve_labels(cminorsel_fn_body(f), ptree_empty), (ngoto : Ptree_tree[Positive]) =>
    #|  rtlgen_bind2(rtlgen_add_vars(rtlgen_init_mapping, cminorsel_fn_params(f)),
    #|    (rparams : List[Positive]) => (map1 : Rtlgen_mapping) =>
    #|  rtlgen_bind2(rtlgen_add_vars(map1, cminorsel_fn_vars(f)),
    #|    (rvars : List[Positive]) => (map2 : Rtlgen_mapping) =>
    #|  rtlgen_bind(rtlgen_new_reg, (rret : Positive) =>
    $|  rtlgen_bind(rtlgen_add_instr(Ireturn(\{ret})), (nret : Positive) =>
    $|  rtlgen_bind(rtlgen_transl_stmt(likely, map2, cminorsel_fn_body(f), nret, NIL, ngoto, nret, \{ret}),
    #|    (nentry : Positive) => rtlgen_ret((nentry, rparams))))))), s)
  ))
  def("rtlgen_transl_function", rtlgen_function_params + (
    #|rtlgen_transl_function(likely, f) ==
    #|  bind(rtlgen_transl_fun(likely, f, rtlgen_init_state),
    #|    (out : ((Positive, List[Positive]), Rtlgen_state)) =>
    #|      OK(Mkfunction(cminorsel_fn_sig(f), SND(FST(out)), cminorsel_fn_stackspace(f),
    #|        rtlgen_st_code(SND(out)), FST(FST(out)))))
  ))
  def("rtlgen_transl_fundef", (
    $|∀ likely : \{rtlgen_likely}, ∀ fd : Cminorsel_fundef,
    #|rtlgen_transl_fundef(likely, fd) == transf_partial_fundef(rtlgen_transl_function(likely), fd)
  ))
  def("rtlgen_transl_program", (
    $|∀ likely : \{rtlgen_likely}, ∀ p : Cminorsel_program,
    #|rtlgen_transl_program(likely, p) == transform_partial_program(rtlgen_transl_fundef(likely), p)
  ))
}

///|
fn define_rtlgen_function_spec() -> Unit raise {
  relation("rtlgen_tr_function", "(Cminorsel_function, Rtl_function) -> Bool", [(
    #|∀ f : Cminorsel_function, ∀ code : Ptree_tree[Rtl_instruction],
    #|∀ rparams : List[Positive], ∀ map1 : Rtlgen_mapping, ∀ s0 : Rtlgen_state, ∀ s1 : Rtlgen_state,
    #|∀ rvars : List[Positive], ∀ map2 : Rtlgen_mapping, ∀ s2 : Rtlgen_state,
    #|∀ nentry : Positive, ∀ ngoto : Ptree_tree[Positive], ∀ nret : Positive,
    #|∀ rret : Positive, ∀ orret : Option[Positive],
    #|rtlgen_add_vars(rtlgen_init_mapping, cminorsel_fn_params(f), s0) == OK(((rparams, map1), s1)) &&
    #|rtlgen_add_vars(map1, cminorsel_fn_vars(f), s1) == OK(((rvars, map2), s2)) &&
    #|orret == rtlgen_ret_reg(cminorsel_fn_sig(f), rret) &&
    #|rtlgen_tr_stmt(code, map2, cminorsel_fn_body(f), nentry, nret, NIL, ngoto, nret, orret) &&
    #|ptree_get(nret, code) == SOME(Ireturn(orret)) →
    #|  rtlgen_tr_function(f, Mkfunction(cminorsel_fn_sig(f), rparams, cminorsel_fn_stackspace(f),
    #|    code, nentry))
  )])
}
