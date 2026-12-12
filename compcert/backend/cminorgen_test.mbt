// Closed kernel computations for Cminorgen. The program fixture starts
// from the expected output of the Clight-to-Csharpminor regression.

///|
fn cminorgen_test_eval() -> @equal.Conv raise {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let rules = [
    "cminorgen_transl_program", "cminorgen_transl_fundef", "cminorgen_transl_function",
    "cminorgen_transl_funbody", "cminorgen_transl_stmt", "cminorgen_transl_lblstmt",
    "cminorgen_transl_expr", "cminorgen_transl_exprlist", "cminorgen_transl_constant",
    "cminorgen_var_addr", "cminorgen_switch_table", "cminorgen_switch_env", "cminorgen_shift_exit",
    "cminorgen_build_compilenv", "cminorgen_assign_variables", "cminorgen_assign_variable",
    "cminorgen_varsort_sort", "cminorgen_varsort_iter_merge", "cminorgen_varsort_merge_stack",
    "cminorgen_varsort_merge_list_to_stack", "cminorgen_varsort_merge", "cminorgen_varorder_leb",
    "csharpminor_fn_sig", "csharpminor_fn_params", "csharpminor_fn_vars", "csharpminor_fn_temps",
    "csharpminor_bind_parameters", "csharpminor_create_undef_temps", "cminor_fn_stackspace",
    "csharpminor_fn_body", "transform_partial_program", "transform_partial_program2",
    "transf_partial_fundef", "transf_globdefs", "prog_defs", "prog_public", "prog_main",
    "fold_left", "ptree_gsspec", "ptree_gempty", "bind", "msg",
    "align", "min_safe_alignment", "zdiv", "two_power_nat",
    "switch_target", "csharpminor_select_switch", "csharpminor_select_switch_default",
    "csharpminor_select_switch_case", "csharpminor_find_label", "csharpminor_find_label_ls",
    "csharpminor_seq_of_lbl_stmt", "cminor_find_label",
  ].map(th) + [
    @pair.thm("FST"), @pair.thm("SND"), @ind_types.distinctness("res"), @ind_types.injectivity("res"),
    @theorems.thm("EXISTS_UNIQUE_REFL"), @class.thm("SELECT_REFL"),
    @ind_types.injectivity("option"), @ind_types.distinctness("option"),
    @ind_types.injectivity("positive"), @ind_types.distinctness("positive"),
  ]
  @equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(@simp.rewrite_conv(@list.List(rules))),
    @ind_types.match_conv,
    @equal.changed_conv(@ind_types.unwind_conv),
    @equal.beta_conv,
    @int.int_red_conv,
    @calc_num.num_red_conv,
  ])))
}

///|
fn cminorgen_test_eq(source : String, expected : String) -> @kernel.Thm raise {
  let eval = cminorgen_test_eval()
  let result = eval(@common.tm(source))
  let answer = eval(@common.tm(expected))
  let actual = @equal.rhs(@kernel.concl(result))
  guard @basics.aconv(actual, @equal.rhs(@kernel.concl(answer))) else {
    raise Failure("unexpected Cminorgen result: " + @common.show(actual))
  }
  let proof = @kernel.trans(result, @equal.sym(answer))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  proof
}

///|
fn cminorgen_test_functions() -> (String, String) {
  let tmp = "XI(XH)"
  let helper_id = "XO(XH)"
  let c = (n : Int) => "Cminor_Econst(Cminor_Ointconst(word(\{n})))"
  let address = "Cminor_Econst(Cminor_Oaddrstack(integers_repr(int_of_num(0))))"
  let assign = "Cminor_Sstore(Mint32, \{address}, Cminor_Ebinop(Cminor_Oadd, \{c(19)}, \{c(23)}))"
  let cmp = "Cminor_Ebinop(Cminor_Ocmp(Ceq), Cminor_Eload(Mint32, \{address}), \{c(42)})"
  let helper = "Cminor_Econst(Cminor_Oaddrsymbol(\{helper_id}, integers_zero))"
  let call = "Cminor_Scall(SOME(\{tmp}), signature_main, \{helper}, NIL)"
  let succeed = "Cminor_Sseq(\{call}, Cminor_Sreturn(SOME(Cminor_Evar(\{tmp}))))"
  let fail = "Cminor_Sreturn(SOME(\{c(1)}))"
  let body = "Cminor_Sseq(\{assign}, Cminor_Sifthenelse(\{cmp}, \{succeed}, \{fail}))"
  let main_fn = "Cminor_Mkfunction(signature_main, NIL, [\{tmp}], int_of_num(4), \{body})"
  let helper_fn = "Cminor_Mkfunction(signature_main, NIL, NIL, int_of_num(0), Cminor_Sreturn(SOME(\{c(0)})))"
  (main_fn, helper_fn)
}

///|
fn cminorgen_test_fixture() -> (String, String) {
  let (_, source) = cshmgen_test_fixture()
  let (main_fn, helper_fn) = cminorgen_test_functions()
  let helper_id = "XO(XH)"
  let target =
    "(Mkprogram([(XH, Gfun(Internal(\{main_fn}))), (\{helper_id}, Gfun(Internal(\{helper_fn})))], [XH], XH) : Cminor_program)"
  (source, target)
}

///|
test "Cminorgen translates the Cshmgen example with a stack local and a global call" {
  let (source, target) = cminorgen_test_fixture()
  let translated = cminorgen_test_eq("cminorgen_transl_program(\{source})", "OK(\{target})")
  let matched = @drule.match_mp(@compcert_backend.thm("cminorgen_transf_program_match"))(translated)
  assert_true(@basics.aconv(@kernel.concl(matched), @common.tm("cminorgen_match_prog(\{source}, \{target})")))
  assert_true(@kernel.hyp(matched).is_empty())
  assert_true(@kernel.frees(@kernel.concl(matched)).is_empty())
}

///|
test "Cminorgen forward simulation for the two-function Cshmgen example" {
  let (source, target) = cminorgen_test_fixture()
  let translation = cminorgen_test_eq("cminorgen_transl_program(\{source})", "OK(\{target})")
  let theorem = @bool.specl(
    @list.List([@common.tm(source), @common.tm(target)]),
    @compcert_backend.thm("cminorgen_transf_program_correct"),
  )
  let simulation = @bool.mp(theorem, translation)
  let expected = @common.tm("smallstep_forward_simulation(csharpminor_semantics(\{source}), cminor_semantics(\{target}))")
  assert_true(@basics.aconv(@kernel.concl(simulation), expected))
  assert_true(@kernel.hyp(simulation).is_empty())
  assert_true(@kernel.frees(@kernel.concl(simulation)).is_empty())
}

///|
test "Cminorgen sorts locals by size and aligns their offsets" {
  let vars = "[(XH, int_of_num(8)), (XI(XH), int_of_num(1)), (XO(XH), int_of_num(4))]"
  let f = "Csharpminor_Mkfunction(signature_main, NIL, \{vars}, NIL, Csharpminor_Sskip)"
  let env = "ptree_set(XH, int_of_num(8), ptree_set(XO(XH), int_of_num(4), ptree_set(XI(XH), int_of_num(0), ptree_empty)))"
  ignore(cminorgen_test_eq("cminorgen_build_compilenv(\{f})", "(\{env}, int_of_num(16))"))
}

///|
test "Cminorgen accepts the RV64 stack limit and rejects one extra byte" {
  let fn_of_size = (sz : String) =>
    "Csharpminor_Mkfunction(signature_main, NIL, [(XH, int_of_num(\{sz}))], NIL, Csharpminor_Sskip)"
  let max_size = "18446744073709551615"
  let fits = fn_of_size(max_size)
  let too_big = fn_of_size("18446744073709551616")
  let msg = @lib.coq_string("Cminorgen: too many local variables, stack size exceeded")
  ignore(cminorgen_test_eq("cminorgen_transl_function(\{fits})",
    "OK(Cminor_Mkfunction(signature_main, NIL, NIL, int_of_num(\{max_size}), Cminor_Sskip))"))
  ignore(cminorgen_test_eq("cminorgen_transl_function(\{too_big})",
    "(Error(msg(\{msg})) : Res[Cminor_function])"))
}

///|
test "Cminorgen inserts switch blocks and shifts exits past case and default" {
  let default = "Csharpminor_LScons(NONE, Csharpminor_Sexit(0), Csharpminor_LSnil)"
  let cases = "Csharpminor_LScons(SOME(int_of_num(7)), Csharpminor_Sexit(0), \{default})"
  let source = "Csharpminor_Sblock(Csharpminor_Sswitch(F, Csharpminor_Evar(XH), \{cases}))"
  let switch = "Cminor_Sswitch(F, Cminor_Evar(XH), [(int_of_num(7), 0)], 1)"
  let first = "Cminor_Sseq(Cminor_Sblock(\{switch}), Cminor_Sexit(2))"
  let last = "Cminor_Sseq(Cminor_Sblock(\{first}), Cminor_Sexit(1))"
  let target = "Cminor_Sblock(Cminor_Sseq(Cminor_Sblock(\{last}), Cminor_Sskip))"
  ignore(cminorgen_test_eq("cminorgen_transl_stmt(ptree_empty, NIL, \{source})", "OK(\{target})"))
}

///|
test "Cminorgen selects a case after default and falls back on a miss" {
  let eval = cminorgen_test_eval()
  let rule = @compcert_backend.thm("cminorgen_switch_table_select")
  let last = "Csharpminor_LScons(SOME(int_of_num(9)), Csharpminor_Sskip, Csharpminor_LSnil)"
  let fallback = "Csharpminor_LScons(NONE, Csharpminor_Sexit(0), \{last})"
  let labels = "Csharpminor_LScons(SOME(int_of_num(4)), Csharpminor_Sskip, \{fallback})"
  // The default sits between two cases. Check that the block nesting
  // produced by translation can actually be unwound at every table index.
  let tm = @common.tm
  let th = @compcert_backend.thm
  let spec = (h : @kernel.Thm, args : Array[String]) => @bool.ispecl(@list.List(args.map(tm)), h)
  let ce = "(ptree_empty : Cminorgen_compilenv)"
  let xe = "(NIL : Cminorgen_exit_env)"
  let body = "Cminor_Sswitch(F, Cminor_Evar(XH), [(int_of_num(4), 0), (int_of_num(9), 2)], 1)"
  let tr = eval(tm("cminorgen_transl_lblstmt(\{ce}, cminorgen_switch_env(\{labels}, \{xe}), \{labels}, \{body})"))
  let ts = @kernel.rand(@equal.rhs(@kernel.concl(tr)))
  let descend = spec(th("cminorgen_switch_descent"), [ce, xe, "Cminor_Kstop", labels, body])
  let entered = @bool.mp(@bool.spec(ts, descend), tr)
  let ge = "genv_globalenv((Mkprogram(NIL, NIL, XH) : Cminor_program))"
  let tf = "Cminor_Mkfunction(signature_main, NIL, NIL, int_of_num(0), Cminor_Sskip)"
  let env = [ge, tf, "Vundef", "(ptree_empty : Cminor_env)", "mem_empty"]
  let ascend = spec(th("cminorgen_switch_ascent"), env + [ce, xe])
  let exit_state = (n : Int, k : String) =>
    "Cminor_State(\{tf}, Cminor_Sexit(\{n}), \{k}, Vundef, ptree_empty, mem_empty)"
  for (key, index, rest) in [(4, 0, labels), (9, 2, last), (12, 1, fallback)] {
    let dispatch = @bool.specl(@list.List([@common.tm("int_of_num(\{key})"), @common.tm(labels)]), rule)
    let proof = @equal.conv_rule(eval, dispatch)
    let expected = @common.tm("cminorgen_lbl_stmt_tail(\{labels}, \{index}, \{rest})")
    guard @basics.aconv(@kernel.concl(proof), expected) else {
      raise Failure("unexpected case for key \{key}: " + @common.show(@kernel.concl(proof)))
    }
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
    let jump = @drule.match_mp(ascend)(proof)
    let result = @tactics.prove(tm((
      $|∃ k1 : Cminor_cont, cminorgen_transl_lblstmt_cont(\{ce}, \{xe}, \{labels}, Cminor_Kstop, k1) &&
      $| (∃ k2 : Cminor_cont, smallstep_star(cminor_step, \{ge}, \{exit_state(index, "k1")}, e0,
      $|    \{exit_state(0, "k2")}) && cminorgen_transl_lblstmt_cont(\{ce}, \{xe}, \{rest}, Cminor_Kstop, k2))
    )), @tactics.choose_then(h => {
      let cont = @bool.conjunct1(h)
      let path = @drule.match_mp(jump)(cont)
      @tactics.every(@list.List([
        @tactics.exists_tac(@kernel.rand(@kernel.concl(cont))), @tactics.accept_tac(@bool.conj(cont, path)),
      ]))
    })(entered))
    assert_true(@kernel.hyp(result).is_empty())
    assert_true(@kernel.frees(@kernel.concl(result)).is_empty())
  }
}

///|
test "Cminorgen preserves a jump into a switch default inside a block" {
  let label = "XO(XH)"
  let jump = "Csharpminor_Slabel(\{label}, Csharpminor_Sexit(0))"
  let fallback = "Csharpminor_LScons(NONE, \{jump}, Csharpminor_LSnil)"
  let labels = "Csharpminor_LScons(SOME(int_of_num(7)), Csharpminor_Sskip, \{fallback})"
  let src = "Csharpminor_Sblock(Csharpminor_Sswitch(F, Csharpminor_Evar(XH), \{labels}))"
  let switch = "Cminor_Sswitch(F, Cminor_Evar(XH), [(int_of_num(7), 0)], 1)"
  let first = "Cminor_Sseq(Cminor_Sblock(\{switch}), Cminor_Sskip)"
  let last = "Cminor_Sseq(Cminor_Sblock(\{first}), Cminor_Slabel(\{label}, Cminor_Sexit(1)))"
  let dst = "Cminor_Sblock(Cminor_Sseq(Cminor_Sblock(\{last}), Cminor_Sskip))"
  let tr = cminorgen_test_eq("cminorgen_transl_stmt(ptree_empty, NIL, \{src})", "OK(\{dst})")
  let tm = @common.tm
  let th = @compcert_backend.thm
  let ce = "(ptree_empty : Cminorgen_compilenv)"
  let cs = "(NIL : Cminorgen_callstack)"
  let xe = "(NIL : Cminorgen_exit_env)"
  let k = "Csharpminor_Kseq(Csharpminor_Sskip, Csharpminor_Kblock(Csharpminor_Kstop))"
  let tk = "Cminor_Kblock(Cminor_Kseq(Cminor_Sskip, Cminor_Kblock(Cminor_Kstop)))"
  let hit = "SOME((Csharpminor_Sexit(0), \{k}))"
  let translated = "SOME((Cminor_Sexit(1), \{tk}))"
  let lookup = cminorgen_test_eq("csharpminor_find_label(\{label}, \{src}, Csharpminor_Kstop)", hit)
  let target = cminorgen_test_eq("cminor_find_label(\{label}, \{dst}, Cminor_Kstop)", translated)
  let cont = @bool.specl(@list.List([tm(ce), tm(xe)]), @bool.conjunct1(th("cminorgen_match_cont_rules")))
  let rule = @bool.specl(@list.List([tm(label), tm(ce), tm(cs)]), th("cminorgen_transl_find_label"))
  let matched = @drule.match_mp(@drule.match_mp(rule)(tr))(cont)
  let proof = @simp.rewrite_rule(@list.List([lookup, target]))(matched)
  let expected = tm("cminorgen_match_label(\{ce}, \{cs}, \{hit}, \{translated})")
  assert_true(@basics.aconv(@kernel.concl(proof), expected))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}
