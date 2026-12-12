// Closed Cminortyping computations. See cminortyping.mbt for the license.

///|
fn cminortyping_check(formula : String) -> @kernel.Thm raise {
  @compcert_backend.load()
  let rules = [
    "cminortyping_type_function", "cminortyping_type_stmt", "cminortyping_type_assign",
    "cminortyping_type_exprlist", "cminortyping_type_expr", "cminortyping_type_constant",
    "cminortyping_type_binop", "cminortyping_type_unop", "cminortyping_expect", "cminortyping_opt_set",
    "cminor_fn_sig", "cminor_fn_body", "cminor_fn_params",
    "signature_main", "proj_sig_args", "proj_sig_res", "sig_args", "sig_res", "proj_xtype",
    "type_of_chunk", "tptr", "archi_ptr64", "bind", "bind2", "ptree_gsspec", "ptree_gempty",
    "unityping_solve", "unityping_solve_constraints", "unityping_solve_n", "unityping_round",
    "unityping_solve_rec", "unityping_weight_typenv", "unityping_set_list", "unityping_set",
    "unityping_move", "unityping_initial", "unityping_lookup", "unityping_add", "unityping_defer",
    "unityping_te_typ", "unityping_te_equ", "unityping_makeassign",
  ].map(@compcert_backend.thm) + [
    @lists.thm("MAP"), @lists.thm("LENGTH"), @pair.thm("FST"), @pair.thm("SND"),
    @ind_types.distinctness("positive"), @ind_types.injectivity("positive"),
    @ind_types.distinctness("typ"), @ind_types.distinctness("xtype"),
  ]
  let proof = @decl.prove(@common.tm(formula), @decl.rewrite_tac(@list.List(rules)))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  proof
}

///|
fn cminortyping_accepts(f : String, tree : String) -> Unit raise {
  let env = "unityping_makeassign(Tint, Unityping_Mk(\{tree}, NIL))"
  let result = cminortyping_check("cminortyping_type_function(\{f}) == OK(\{env})")
  let typed = @decl.match_mp(@compcert_backend.thm("cminortyping_type_function_sound"))(result)
  assert_true(@basics.aconv(@kernel.concl(typed), @common.tm("cminortyping_wt_function(\{env}, \{f})")))
  assert_true(@kernel.hyp(typed).is_empty())
}

///|
test "Cminortyping infers the call result and checks both functions emitted by Cminorgen" {
  let (main_fn, helper_fn) = cminorgen_test_functions()
  cminortyping_accepts(main_fn, "ptree_set(XI(XH), Tint, ptree_empty)")
  cminortyping_accepts(helper_fn, "ptree_empty")
}

///|
test "Cminortyping propagates a 64-bit parameter through a deferred move" {
  let sg = "Mksignature([Xlong], Xvoid, cc_default)"
  let first = "Cminor_Sassign(XI(XH), Cminor_Evar(XO(XH)))"
  let second = "Cminor_Sassign(XO(XH), Cminor_Evar(XH))"
  let body = "Cminor_Sseq(\{first}, Cminor_Sseq(\{second}, Cminor_Sreturn(NONE)))"
  let f = "Cminor_Mkfunction(\{sg}, [XH], [XO(XH), XI(XH)], int_of_num(0), \{body})"
  let args = "ptree_set(XH, Tlong, ptree_empty)"
  let tree = "ptree_set(XI(XH), Tlong, ptree_set(XO(XH), Tlong, \{args}))"
  cminortyping_accepts(f, tree)
}

///|
test "Cminortyping rejects a bad operand, call arity and mismatched tail-call result" {
  let callee = "Cminor_Econst(Cminor_Oaddrsymbol(XH, integers_zero))"
  let int_arg = "Cminor_Econst(Cminor_Ointconst(word(0)))"
  let wrong = "Cminor_Ebinop(Cminor_Oshll, \{callee}, \{callee})"
  let mismatch = @lib.coq_string("type mismatch")
  let arity = @lib.coq_string("arity mismatch")
  ignore(cminortyping_check("cminortyping_type_expr(unityping_initial, \{wrong}, Tlong) == Error(msg(\{mismatch}))"))
  let call = "Cminor_Scall(NONE, signature_main, \{callee}, [\{int_arg}])"
  ignore(cminortyping_check("cminortyping_type_stmt(Xint, unityping_initial, \{call}) == Error(msg(\{arity}))"))
  // Xbool and Xint project to the same Typ. Tail calls compare Xtype.
  let tail = "Cminor_Stailcall(signature_main, \{callee}, NIL)"
  ignore(cminortyping_check("cminortyping_type_stmt(Xbool, unityping_initial, \{tail}) == assertion_failed"))
}
