// Kernel computations of Cshmgen's complete program translation.

///|
fn cshmgen_test_program(main : String, helper : String) -> String {
  let mf = "Gfun(Ctypes_Internal(\{main}))"
  let hf = "Gfun(Ctypes_Internal(\{helper}))"
  "(Ctypes_Build_program([(XH, \{mf}), (XO(XH), \{hf})], [XH], XH, NIL, ptree_empty) : Clight_program)"
}

///|
fn cshmgen_test_fixture(incomplete? : Bool = false) -> (String, String) {
  let ty = "ctypes_type_int32s"
  let local_id = "XO(XO(XH))"
  let tmp = "XI(XH)"
  let helper_id = "XO(XH)"
  let lc = (n : Int) => "Clight_Econst_int((word(\{n}) : Word[32]), \{ty})"
  let sc = (n : Int) => "Csharpminor_Econst(Csharpminor_Ointconst(word(\{n})))"
  let x = "Clight_Evar(\{local_id}, \{ty})"
  let t = "Clight_Etempvar(\{tmp}, \{ty})"
  let helper_exp = "Clight_Evar(\{helper_id}, Ctypes_Tfunction(NIL, \{ty}, cc_default))"
  let sum = "Clight_Ebinop(Cop_Oadd, \{lc(19)}, \{lc(23)}, \{ty})"
  let cmp = "Clight_Ebinop(Cop_Oeq, \{x}, \{lc(42)}, \{ty})"
  let assign = "Clight_Sassign(\{x}, \{sum})"
  let call = "Clight_Scall(SOME(\{tmp}), \{helper_exp}, NIL)"
  let succeed = "Clight_Ssequence(\{call}, Clight_Sreturn(SOME(\{t})))"
  let fail = "Clight_Sreturn(SOME(\{lc(1)}))"
  let body = "Clight_Ssequence(\{assign}, Clight_Sifthenelse(\{cmp}, \{succeed}, \{fail}))"
  let local_ty = if incomplete { "Ctypes_Tstruct(XH, ctypes_noattr)" } else { ty }
  let main_body = if incomplete { fail } else { body }
  let main = "Clight_Mkfunction(\{ty}, cc_default, NIL, [(\{local_id}, \{local_ty})], [(\{tmp}, \{ty})], \{main_body})"
  let helper = "Clight_Mkfunction(\{ty}, cc_default, NIL, NIL, NIL, Clight_Sreturn(SOME(\{lc(0)})))"
  let address = "Csharpminor_Eaddrof(\{local_id})"
  let target_assign =
    "Csharpminor_Sstore(Mint32, \{address}, Csharpminor_Ebinop(Cminor_Oadd, \{sc(19)}, \{sc(23)}))"
  let target_cmp = "Csharpminor_Ebinop(Cminor_Ocmp(Ceq), Csharpminor_Eload(Mint32, \{address}), \{sc(42)})"
  let target_call = "Csharpminor_Scall(SOME(\{tmp}), signature_main, Csharpminor_Eaddrof(\{helper_id}), NIL)"
  let target_return = "Csharpminor_Sreturn(SOME(Csharpminor_Evar(\{tmp})))"
  let target_succeed = "Csharpminor_Sseq(\{target_call}, \{target_return})"
  let target_fail = "Csharpminor_Sreturn(SOME(\{sc(1)}))"
  let target_body =
    "Csharpminor_Sseq(\{target_assign}, Csharpminor_Sifthenelse(\{target_cmp}, \{target_succeed}, \{target_fail}))"
  let target_main =
    "Csharpminor_Mkfunction(signature_main, NIL, [(\{local_id}, int_of_num(4))], [\{tmp}], \{target_body})"
  let target_helper =
    "Csharpminor_Mkfunction(signature_main, NIL, NIL, NIL, Csharpminor_Sreturn(SOME(\{sc(0)})))"
  let target =
    "(Mkprogram([(XH, Gfun(Internal(\{target_main}))), (\{helper_id}, Gfun(Internal(\{target_helper})))], [XH], XH) : Csharpminor_program)"
  (cshmgen_test_program(main, helper), target)
}

///|
fn cshmgen_test_eval() -> @equal.Conv raise {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let wf = @tactics.prove(
    @common.tm("ctypes_program_wf(NIL, ptree_empty)"),
    @simp.rewrite_tac(@list.List(
      ["ctypes_program_wf", "ctypes_build_composite_env", "ctypes_add_composite_definitions"].map(th),
    )),
  )
  let fields = @bool.ispecl(@list.List([
    @common.tm("(ds : List[(Positive, Globdef[Clight_fundef, Ctypes_type])])"),
    @common.tm("(public : List[Positive])"),
    @common.tm("(main : Positive)"),
    @common.tm("(NIL : List[Ctypes_composite_definition])"),
    @common.tm("(ptree_empty : Ctypes_composite_env)"),
  ]), th("ctypes_mk_program_fields"))
  let fields = @bool.gen_all(@bool.mp(fields, wf))
  let rules = [
    "cshmgen_transl_program", "cshmgen_transl_fundef", "cshmgen_transl_function",
    "cshmgen_transl_statement", "cshmgen_transl_expr", "cshmgen_transl_lvalue", "cshmgen_transl_expr_pair",
    "cshmgen_transl_arglist", "cshmgen_typlist_of_arglist", "cshmgen_signature_of_function",
    "cshmgen_transl_var", "cshmgen_transl_binop", "cshmgen_make_add", "cshmgen_make_cmp",
    "cshmgen_make_binarith", "cshmgen_make_cast", "cshmgen_make_cast_int", "cshmgen_make_intconst",
    "cshmgen_make_store", "cshmgen_make_load", "cshmgen_make_funcall", "cshmgen_make_boolean",
    "cshmgen_make_cmpu_ne_zero", "cshmgen_sizeof",
    "ctypes_program_of_program", "ctypes_type_int32s", "ctypes_typeconv", "ctypes_remove_attributes",
    "ctypes_change_attributes", "ctypes_access_mode", "ctypes_argtype_of_type", "ctypes_rettype_of_type",
    "ctypes_noattr", "ctypes_complete_type", "ctypes_sizeof",
    "cop_classify_add", "cop_classify_binarith", "cop_binarith_type", "cop_classify_cast",
    "cop_classify_fun", "cop_classify_cmp", "cop_classify_bool",
    "clight_typeof", "clight_fn_return", "clight_fn_body", "clight_fn_callconv",
    "clight_fn_params", "clight_fn_temps", "clight_fn_vars",
    "return_value_needs_normalization", "signature_main", "sig_res", "cc_default", "archi_ptr64",
    "ptree_gempty", "transform_partial_program2", "transf_globdefs", "prog_defs", "prog_public",
    "prog_main", "bind", "bind2", "mmap", "msg",
  ].map(th) + [fields, @pair.thm("FST"), @pair.thm("SND"), @lists.thm("MAP"),
    @theorems.thm("EXISTS_UNIQUE_REFL"), @class.thm("SELECT_REFL"),
  ]
  @equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(@simp.rewrite_conv(@list.List(rules))),
    @ind_types.match_conv,
    @equal.changed_conv(@ind_types.unwind_conv),
    @equal.beta_conv,
  ])))
}

///|
fn cshmgen_test_translation(source : String, expected : String) -> @kernel.Thm raise {
  let eval = cshmgen_test_eval()
  let result = eval(@common.tm("cshmgen_transl_program(\{source})"))
  let answer = eval(@common.tm(expected))
  let actual = @equal.rhs(@kernel.concl(result))
  guard @basics.aconv(actual, @equal.rhs(@kernel.concl(answer))) else {
    raise Failure("unexpected Cshmgen result: " + @common.show(actual))
  }
  let proof = @kernel.trans(result, @equal.sym(answer))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  proof
}

///|
test "Cshmgen translates main with a local, temporary, addition, conditional, call and return" {
  let (source, target) = cshmgen_test_fixture()
  let translation = cshmgen_test_translation(source, "OK(\{target})")
  let match_rule = @bool.specl(
    @list.List([@common.tm(source), @common.tm(target)]),
    @compcert_backend.thm("cshmgen_transf_program_match"),
  )
  let matched = @bool.mp(match_rule, translation)
  assert_true(@kernel.hyp(matched).is_empty())
  assert_true(@kernel.frees(@kernel.concl(matched)).is_empty())
}

///|
test "Cshmgen rejects an incomplete local type with the function context" {
  let (source, _) = cshmgen_test_fixture(incomplete=true)
  let prefix = @lib.coq_string("In function ")
  let separator = @lib.coq_string(": ")
  let incomplete = @lib.coq_string("incomplete type")
  ignore(cshmgen_test_translation(source,
    "(Error([MSG(\{prefix}), CTX(XH), MSG(\{separator}), MSG(\{incomplete})]) : Res[Csharpminor_program])"))
}

///|
test "Cshmgen forward simulation for the closed Clight program" {
  let (source, target) = cshmgen_test_fixture()
  let translation = cshmgen_test_translation(source, "OK(\{target})")
  let theorem = @bool.specl(
    @list.List([@common.tm(source), @common.tm(target)]),
    @compcert_backend.thm("cshmgen_transf_program_correct"),
  )
  let result = @bool.mp(theorem, translation)
  let expected = @common.tm(
    "smallstep_forward_simulation(clight_semantics2(\{source}), csharpminor_semantics(\{target}))",
  )
  assert_true(@basics.aconv(@kernel.concl(result), expected))
  assert_true(@kernel.hyp(result).is_empty())
  assert_true(@kernel.frees(@kernel.concl(result)).is_empty())
}
