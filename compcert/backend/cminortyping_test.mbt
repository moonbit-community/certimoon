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
  let proof = @tactics.prove(@common.tm(formula), @simp.rewrite_tac(@list.List(rules)))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  proof
}

///|
fn cminortyping_accepts(f : String, tree : String) -> Unit raise {
  let env = "unityping_makeassign(Tint, Unityping_Mk(\{tree}, NIL))"
  let result = cminortyping_check("cminortyping_type_function(\{f}) == OK(\{env})")
  let typed = @drule.match_mp(@compcert_backend.thm("cminortyping_type_function_sound"))(result)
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

///|
test "Cminortyping preserves a local assignment across two Cminor steps" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let prove = (goal : String, tac : @tactics.Tactic) => @tactics.prove(tm(goal), tac)
  let seq = (steps : Array[@tactics.Tactic]) => @tactics.every(@list.List(steps))
  let rw = (facts : Array[@kernel.Thm]) => @simp.rewrite_tac(@list.List(facts))
  let write = "Cminor_Sassign(XH, Cminor_Econst(Cminor_Ointconst(word(42))))"
  let ret = "Cminor_Sreturn(SOME(Cminor_Evar(XH)))"
  let f = "Cminor_Mkfunction(signature_main, NIL, [XH], int_of_num(0), Cminor_Sseq(\{write}, \{ret}))"
  let program = "(Mkprogram([(XH, Gfun(Internal(\{f})))], [XH], XH) : Cminor_program)"
  let ge = "genv_globalenv(\{program})"
  let env = "unityping_makeassign(Tint, Unityping_Mk(ptree_set(XH, Tint, ptree_empty), NIL))"
  let inferred = cminortyping_check("cminortyping_type_function(\{f}) == OK(\{env})")
  let typed = @drule.match_mp(th("cminortyping_type_function_sound"))(inferred)
  let program_wt = prove("cminortyping_wt_program(\{program})", seq([
    rw([th("cminortyping_wt_program"), th("prog_defs"), @lists.thm("MEM"), @pair.thm("PAIR_EQ"),
      @ind_types.injectivity("globdef")]),
    @tactics.repeat_tac(@tactics.strip_tac),
    @simp.asm_rewrite_tac(@list.List([th("cminortyping_wt_fundef")])),
    @tactics.exists_tac(tm(env)), @tactics.accept_tac(typed),
  ]))
  let k = "Cminor_Kseq(\{ret}, Cminor_Kstop)"
  let locals = "cminor_set_locals(cminor_fn_vars(\{f}), cminor_set_params(NIL, cminor_fn_params(\{f})))"
  let no_args = prove("val_has_type_list(NIL, proj_sig_args(cminor_fn_sig(\{f})))",
    rw([th("cminor_fn_sig"), th("signature_main"), th("proj_sig_args"), th("sig_args"),
      @lists.thm("MAP"), th("val_has_type_list")]))
  let entry = @drule.match_mp(@drule.match_mp(th("cminortyping_wt_entry"))(typed))(no_args)
  let updated = "ptree_set(XH, Vint(word(42)), \{locals})"
  let state = (s : String, cont : String, e : String) =>
    "Cminor_State(\{f}, \{s}, \{cont}, Vundef, \{e}, mem_empty)"
  let start = state(write, k, locals)
  let mid = state("Cminor_Sskip", k, updated)
  let finish = state(ret, "Cminor_Kstop", updated)
  let start_wt = prove("cminortyping_wt_state(\{start})", seq([
    rw([th("cminortyping_wt_state")]), @tactics.exists_tac(tm(env)),
    rw([typed, th("cminortyping_wt_stmt"), th("cminortyping_wt_cont"),
      th("cminortyping_wt_expr"), th("cminortyping_type_constant"),
      th("cminor_fn_sig"), th("signature_main"), th("sig_res"), th("proj_xtype"),
      th("unityping_makeassign"), th("unityping_lookup"), th("unityping_te_typ"),
      th("ptree_gsspec"), entry]),
  ]))
  let steps = @bool.conjuncts_rule(th("cminor_step_rules")).to_array()
  let constant = @bool.conjuncts_rule(th("cminor_eval_expr_rules")).to_array()[1]
  let first = prove("cminor_step(\{ge}, \{start}, NIL, \{mid})", seq([
    @tactics.match_mp_tac(steps[3]), @tactics.match_mp_tac(constant), rw([th("cminor_eval_constant")]),
  ]))
  let second = prove("cminor_step(\{ge}, \{mid}, NIL, \{finish})", @tactics.match_accept_tac(steps[0]))
  let silent = tm("(NIL : List[Event])")
  let two = @bool.ispecl(@list.List([tm("cminor_step"), tm(ge), tm(start), silent,
    tm(mid), silent, tm(finish), silent]), th("smallstep_star_two"))
  let trace = prove("(NIL : List[Event]) == eapp(NIL, NIL)", rw([th("eapp"), @lists.thm("APPEND")]))
  let run = @bool.mp(@bool.mp(@bool.mp(two, first), second), trace)
  let preserves = @drule.match_mp(th("cminortyping_subject_reduction_star"))(program_wt)
  let result = @bool.mp(@drule.match_mp(preserves)(run), start_wt)
  assert_true(@basics.aconv(@kernel.concl(result), tm("cminortyping_wt_state(\{finish})")))
  assert_true(@kernel.hyp(result).is_empty())
  assert_true(@kernel.frees(@kernel.concl(result)).is_empty())
}

///|
test "Cminortyping distinguishes safe operations from partial ones" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let f = "Cminor_Mkfunction(signature_main, [XH], [XO(XH)], int_of_num(0), Cminor_Sskip)"
  let x = "Cminor_Evar(XH)"
  let y = "Cminor_Evar(XO(XH))"
  let accepted = "Cminor_Ebinop(Cminor_Oadd, Cminor_Eunop(Cminor_Onegint, \{x}), \{y})"
  let rules = [
    "cminortyping_safe_expr", "cminortyping_safe_unop", "cminortyping_safe_binop",
    "cminortyping_is_known", "cminortyping_known_id", "pset_in", "pset_mem",
    "pset_add", "pset_empty", "fold_left", "cminor_fn_vars", "cminor_fn_params",
    "ptree_gsspec", "ptree_gempty",
  ].map(th) + [@ind_types.distinctness("positive"), @ind_types.distinctness("option")]
  let check = (a : String, expect : Bool) => {
    let safe = "cminortyping_safe_expr(cminortyping_known_id(\{f}), \{a})"
    let formula = if expect { safe } else { "!\{safe}" }
    let proof = @tactics.prove(@common.tm(formula), @simp.rewrite_tac(@list.List(rules)))
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
  check(accepted, true)
  check("Cminor_Evar(XI(XH))", false)
  check("Cminor_Eload(Mint32, \{x})", false)
  check("Cminor_Eunop(Cminor_Ointoffloat, \{y})", false)
  check("Cminor_Ebinop(Cminor_Odiv, \{x}, \{y})", false)
  check("Cminor_Ebinop(Cminor_Ocmplu(Ceq), \{x}, \{y})", false)
}
