// Closed computation of the Clight driver on a stack local, a branch
// and a direct call to a second function. See compiler_rtlgen.mbt.

///|
fn compiler_rtl_id(i : Int) -> String {
  if i == 1 { "XH" } else {
    let bit = if i % 2 == 0 { "XO" } else { "XI" }
    "\{bit}(\{compiler_rtl_id(i / 2)})"
  }
}

///|
/// Extract both definitions from the existing Clight and Csharpminor
/// fixtures. Identifiers 1 through 4 are already used by the example.
fn compiler_rtl_functions(p : String) -> Array[String] raise {
  let defs = @basics.strip_comb(@common.tm(p)).1.unsafe_nth(0)
  @basics.dest_list(defs).to_array().map(decl =>
    @common.show(@kernel.rand(@kernel.rand(@kernel.rand(decl)))))
}

///|
fn compiler_rtl_program(helpers : Array[String], f : Array[String], ty : String) -> String {
  let defs = helpers + ["(XH, Gfun(Internal(\{f[0]})))", "(XO(XH), Gfun(Internal(\{f[1]})))"]
  "(Mkprogram([\{defs.join(", ")}], [XH], XH) : Program[Fundef[\{ty}], Unit])"
}

///|
/// Check the two source bodies separately before traversing the list
/// of external prototypes.
fn compiler_rtl_source(hf : String, helpers : Array[String]) -> (String, String, @kernel.Thm) raise {
  let th = @compcert_backend.thm
  let tm = @common.tm
  let (source, target) = cshmgen_test_fixture()
  let f = compiler_rtl_functions(source)
  let tf = compiler_rtl_functions(target)
  let defs = compiler_selection_declarations(hf) +
    ["(XH, Gfun(Ctypes_Internal(\{f[0]})))", "(XO(XH), Gfun(Ctypes_Internal(\{f[1]})))"]
  let p = "(Ctypes_Build_program([\{defs.join(", ")}], [XH], XH, NIL, ptree_empty) : Clight_program)"
  let tp = compiler_rtl_program(helpers, tf, "Csharpminor_function")
  let eval = cshmgen_test_eval()
  let fields = [eval(tm("ctypes_program_of_program(\{p})")), eval(tm("ctypes_prog_comp_env(\{p})"))]
  let external = [
    "cshmgen_transl_program", "cshmgen_transl_fundef", "transform_partial_program2", "transf_globdefs",
    "prog_defs", "prog_public", "prog_main", "bind", "ef_sig", "ctypes_signature_of_type",
    "ctypes_type_int32s", "ctypes_noattr", "ctypes_argtype_of_type", "ctypes_rettype_of_type", "cc_default",
  ].map(th)
  let body = f.mapi((i, fn1) => {
    let result = @tactics.prove(tm("cshmgen_transl_function(ptree_empty, \{fn1}) == OK(\{tf[i]})"),
      @tactics.conv_tac(eval))
    @simp.rewrite_rule(@list.List(external))(result)
  })
  let proof = @tactics.prove(tm("cshmgen_transl_program(\{p}) == OK(\{tp})"),
    @simp.rewrite_tac(@list.List(fields + external + body + [@lists.thm("MAP")])))
  (p, tp, proof)
}

///|
fn compiler_rtl_selected() -> Array[String] {
  let stack = "Ainstack(integers_repr(int_of_num(0)))"
  let literal = (n : Int) => "CminorSel_Eop(Ointconst(word(\{n})), CminorSel_Enil)"
  let save = "CminorSel_Sstore(Mint32, \{stack}, CminorSel_Enil, \{literal(42)})"
  let load = "CminorSel_Eload(Mint32, \{stack}, CminorSel_Enil)"
  let cond = "CminorSel_CEcond(Ccompimm(Ceq, word(42)), CminorSel_Econs(\{load}, CminorSel_Enil))"
  let call = "CminorSel_Scall(SOME(XI(XH)), signature_main, INR(XO(XH)), CminorSel_Enil)"
  let yes = "CminorSel_Sseq(\{call}, CminorSel_Sreturn(SOME(CminorSel_Evar(XI(XH)))))"
  let no = "CminorSel_Sreturn(SOME(\{literal(1)}))"
  let body = "CminorSel_Sseq(\{save}, CminorSel_Sifthenelse(\{cond}, \{yes}, \{no}))"
  [
    "CminorSel_Mkfunction(signature_main, NIL, [XI(XH)], int_of_num(4), \{body})",
    "CminorSel_Mkfunction(signature_main, NIL, NIL, int_of_num(0), CminorSel_Sreturn(SOME(\{literal(0)})))",
  ]
}

///|
fn compiler_rtl_select(
  p : String, hf : String, cm : Array[String], tp : String,
) -> @kernel.Thm raise {
  let th = @compcert_backend.thm
  let tm = @common.tm
  let opts = selection_test_options()
  let found = @tactics.prove(tm("selection_get_helpers(prog_defmap(\{p})) == OK(\{hf})"), selection_helper_reduce())
  let lookup = @tactics.prove(tm("ptree_get(XO(XH), prog_defmap(\{p})) == SOME(Gfun(Internal(\{cm[1]})))"),
    @simp.rewrite_tac(@list.List(["prog_defmap", "prog_defs", "ptree_of_list", "fold_left", "ptree_gss"].map(th))))
  let typed = cm.mapi((i, f) => {
    let tree = if i == 0 { "ptree_set(XI(XH), Tint, ptree_empty)" } else { "ptree_empty" }
    let env = "unityping_makeassign(Tint, Unityping_Mk(\{tree}, NIL))"
    cminortyping_check("cminortyping_type_function(\{f}) == OK(\{env})")
  })
  let literal = (n : Int64) => selectop_literal("int", n)
  let sum = @tactics.prove(tm("selectop_add(\{literal(19)}, \{literal(23)}) == \{literal(42)}"),
    @tactics.conv_tac(@equal.top_depth_conv(@equal.first_conv(@list.List([
      @equal.changed_conv(@simp.rewrite_conv(@list.List([
        "selectop_add", "selectop_addimm", "integers_zero_word", "integers_add_word",
      ].map(th)))),
      @equal.changed_conv(@words.word_reduce_conv),
    ])))))
  let rules = [
    "selection_sel_program", "transform_partial_program", "transform_partial_program2",
    "transf_globdefs", "transf_partial_fundef", "prog_defs", "prog_public", "prog_main",
    "selection_sel_fundef", "selection_sel_function", "cminor_fn_sig", "cminor_fn_params", "cminor_fn_vars",
    "cminor_fn_stackspace", "cminor_fn_body", "selection_sel_stmt", "selection_sel_expr", "selection_sel_exprlist",
    "selection_sel_constant", "selection_sel_binop", "selection_sel_call", "selection_classify_call",
    "selection_expr_is_addrof_ident", "selection_if_conversion", "selection_classify_stmt", "selection_seq_class",
    "selection_condexpr_of_expr", "selection_condition_of_expr", "selection_store", "selection_load",
    "selectop_addrstack", "selectop_addressing", "selectop_comp", "selectop_compimm", "bind", "option_map",
  ].map(th) + [@pair.thm("FST"), @pair.thm("SND"), found, lookup, sum] + typed
  @tactics.prove(tm("selection_sel_program(\{opts}, \{p}) == OK(\{tp})"), @simp.rewrite_tac(@list.List(rules)))
}

///|
/// With the false branch predicted, RTLgen emits the true arm first.
/// At entry, node 8 puts the folded constant in register 4 and node 7
/// stores it in the stack slot. The successful branch calls function 2.
fn compiler_rtl_graphs() -> Array[String] {
  let id = compiler_rtl_id
  let stack = "Ainstack(integers_repr(int_of_num(0)))"
  let instrs = [
    "Ireturn(SOME(\{id(2)}))",
    "Iop(Omove, [XH], \{id(2)}, XH)",
    "Icall(signature_main, INR(\{id(2)}), NIL, XH, \{id(2)})",
    "Iop(Ointconst(word(1)), NIL, \{id(2)}, XH)",
    "Icond(Ccompimm(Ceq, word(42)), [\{id(3)}], \{id(3)}, \{id(4)})",
    "Iload(Mint32, \{stack}, NIL, \{id(3)}, \{id(5)})",
    "Istore(Mint32, \{stack}, NIL, \{id(4)}, \{id(6)})",
    "Iop(Ointconst(word(42)), NIL, \{id(4)}, \{id(7)})",
  ]
  let mut main = "ptree_empty"
  for i, instr in instrs {
    main = "ptree_set(\{id(i + 1)}, \{instr}, \{main})"
  }
  let exit = "ptree_set(XH, Ireturn(SOME(XH)), ptree_empty)"
  let helper = "ptree_set(XO(XH), Iop(Ointconst(word(0)), NIL, XH, XH), \{exit})"
  [
    "Mkfunction(signature_main, NIL, int_of_num(4), \{main}, \{id(8)})",
    "Mkfunction(signature_main, NIL, int_of_num(0), \{helper}, \{id(2)})",
  ]
}

///|
fn compiler_rtl_translate(p : String, tp : String) -> @kernel.Thm raise {
  let rules = [
    "rtlgen_transl_program", "rtlgen_transl_fundef", "rtlgen_transl_function", "rtlgen_transl_fun",
    "transform_partial_program", "transform_partial_program2", "transf_globdefs", "transf_partial_fundef",
    "prog_defs", "prog_public", "prog_main", "cminorsel_fn_sig", "cminorsel_fn_params",
    "cminorsel_fn_vars", "cminorsel_fn_body", "cminorsel_fn_stackspace", "signature_main", "sig_res",
    "rtlgen_reserve_labels", "rtlgen_init_mapping", "rtlgen_map_vars", "rtlgen_map_letvars",
    "rtlgen_add_vars", "rtlgen_add_var", "rtlgen_new_reg", "rtlgen_ret_reg", "rtlgen_add_instr",
    "rtlgen_init_state", "rtlgen_st_nextreg", "rtlgen_st_nextnode", "rtlgen_st_code",
    "rtlgen_transl_stmt", "rtlgen_transl_expr", "rtlgen_transl_exprlist", "rtlgen_transl_condexpr",
    "rtlgen_alloc_reg", "rtlgen_alloc_regs", "rtlgen_alloc_optreg", "rtlgen_find_var", "rtlgen_add_move",
    "rtlgen_ret", "rtlgen_error", "rtlgen_bind", "rtlgen_bind2", "bind", "ptree_gempty", "ptree_gsspec", "pos_succ",
  ].map(@compcert_backend.thm) + [
    @pair.thm("FST"), @pair.thm("SND"), @ind_types.distinctness("xtype"),
    @ind_types.distinctness("positive"), @ind_types.injectivity("positive"),
  ]
  @tactics.prove(@common.tm("rtlgen_transl_program(\{rtlgen_function_order}, \{p}) == OK(\{tp})"),
    @simp.rewrite_tac(@list.List(rules)))
}

///|
fn compiler_rtl_fixture() -> (String, Array[String], String, @kernel.Thm) raise {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let opts = selection_test_options()
  let specs = selection_helper_specs()
  let ids = specs.mapi((i, _) => compiler_rtl_id(i + 5))
  let hf = "Selection_Mkhelpers(\{ids.join(", ")})"
  let helpers = specs.mapi((i, item) =>
    "(\{ids[i]}, Gfun(External(EF_runtime(selection_name_i64_\{item.0}, \{item.1}))))")
  let (src, sm, first) = compiler_rtl_source(hf, helpers)
  let (main, helper) = cminorgen_test_functions()
  let functions = [main, helper]
  let cm = compiler_rtl_program(helpers, functions, "Cminor_function")
  let second = cminorgen_test_eq("cminorgen_transl_program(\{sm})", "OK(\{cm})")
  let selected = compiler_rtl_program(helpers, compiler_rtl_selected(), "Cminorsel_function")
  let third = compiler_rtl_select(cm, hf, functions, selected)
  let target = compiler_rtl_program(helpers, compiler_rtl_graphs(), "Rtl_function")
  let fourth = compiler_rtl_translate(selected, target)
  let call = "compiler_clight_to_rtl(\{opts}, \{rtlgen_function_order}, \{src})"
  let translation = @tactics.prove(tm("\{call} == OK(\{target})"),
    @simp.rewrite_tac(@list.List([
      th("compiler_clight_to_rtl"), th("compiler_clight_to_cminorsel"), th("compiler_clight_to_cminor"),
      th("bind"), first, second, third, fourth,
    ])))
  assert_true(@kernel.hyp(translation).is_empty())
  assert_true(@kernel.frees(@kernel.concl(translation)).is_empty())
  (src, helpers, target, translation)
}

///|
test "Clight through RTL checks the two functions, runtime helpers and generated code" {
  let (src, _, target, translation) = compiler_rtl_fixture()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let simulation = @drule.match_mp(th("compiler_clight_to_rtl_correct"))(translation)
  let expected = tm("smallstep_forward_simulation(clight_semantics2(\{src}), rtl_semantics(\{target}))")
  assert_true(@basics.aconv(@kernel.concl(simulation), expected))
  assert_true(@kernel.hyp(simulation).is_empty())
  assert_true(@kernel.frees(@kernel.concl(simulation)).is_empty())
}
