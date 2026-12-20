// Closed RTLtyping computations. See rtltyping.mbt for the license.

///|
fn rtltyping_check(f : String, expected : String) -> @kernel.Thm raise {
  @compcert_backend.load()
  let rules = [
    "rtltyping_type_function", "rtltyping_type_code", "rtltyping_type_code_step", "rtltyping_at_pc",
    "rtltyping_type_instr", "rtltyping_type_ros", "rtltyping_type_move", "rtltyping_is_move",
    "rtltyping_check_successor", "rtltyping_check_successors", "rtltyping_check_params_norepet",
    "rtl_fn_sig", "rtl_fn_code", "rtl_fn_entrypoint", "rtl_fn_params",
    "type_of_chunk", "type_of_condition", "type_of_addressing", "type_of_operation",
    "signature_main", "proj_sig_args", "proj_sig_res", "sig_args", "sig_res", "proj_xtype",
    "msg", "list_norepet_nil_iff", "list_norepet_cons_iff", "bind", "bind2", "tptr", "archi_ptr64",
    "ptree_fold", "ptree_fold'", "prev", "prev_append", "ptree_get", "ptree_get'",
    "ptree_set", "ptree_set'", "ptree_set0", "ptree_empty",
    "unityping_solve", "unityping_solve_constraints", "unityping_solve_n", "unityping_round",
    "unityping_solve_rec", "unityping_weight_typenv", "unityping_set_list", "unityping_set",
    "unityping_move", "unityping_initial", "unityping_lookup", "unityping_add", "unityping_defer",
    "unityping_te_typ", "unityping_te_equ",
  ].map(@compcert_backend.thm) + [
    @lists.thm("MAP"), @lists.thm("LENGTH"), @lists.thm("MEM"), @pair.thm("FST"), @pair.thm("SND"),
    @ind_types.distinctness("positive"), @ind_types.injectivity("positive"),
    @ind_types.distinctness("typ"), @ind_types.distinctness("xtype"), @ind_types.distinctness("operation"),
  ]
  let goal = @common.tm("rtltyping_type_function(\{f}) == \{expected}")
  let result = @tactics.prove(goal, @simp.rewrite_tac(@list.List(rules)))
  assert_true(@kernel.hyp(result).is_empty())
  assert_true(@kernel.frees(@kernel.concl(result)).is_empty())
  result
}

///|
fn rtltyping_accepts(f : String, regs : Int, ty : String, moves? : String = "NIL") -> Unit raise {
  let mut tree = "ptree_empty"
  for i in 1..=regs {
    tree = "ptree_set(\{compiler_rtl_id(i)}, \{ty}, \{tree})"
  }
  let env = "unityping_makeassign(Tint, Unityping_Mk(\{tree}, \{moves}))"
  let result = rtltyping_check(f, "OK(\{env})")
  let wt = @drule.match_mp(@compcert_backend.thm("rtltyping_type_function_correct"))(result)
  assert_true(@basics.aconv(@kernel.concl(wt), @common.tm("rtltyping_wt_function(\{f}, \{env})")))
  assert_true(@kernel.hyp(wt).is_empty())
}

///|
test "RTLtyping infers register assignments for both functions compiled from Clight" {
  let functions = compiler_rtl_graphs()
  rtltyping_accepts(functions[1], 1, "Tint")
  rtltyping_accepts(functions[0], 4, "Tint")
}

///|
test "RTLtyping propagates a 64-bit parameter across a move before returning" {
  let signature = "Mksignature([Xlong], Xlong, cc_default)"
  let code = "Nodes(Node110(Node010(Iop(Omove, [XH], XO(XH), XH)), Ireturn(SOME(XO(XH)))))"
  rtltyping_accepts("Mkfunction(\{signature}, [XH], int_of_num(0), \{code}, XO(XH))", 2, "Tlong", moves="[(XO(XH), XH)]")
}

///|
test "RTLtyping distinguishes an invalid entry from a bad successor and retains the offending PC" {
  let prefix = "Mkfunction(signature_main, NIL, int_of_num(0), "
  let bad = "MSG(\{@lib.coq_string("bad successor ")}), POS(XO(XH))"
  let at = "MSG(\{@lib.coq_string("At PC ")}), POS(XH), MSG(\{@lib.coq_string(": ")})"
  ignore(rtltyping_check(prefix + "Nodes(Node010(Inop(XH))), XO(XH))", "Error([\{bad}])"))
  // A missing successor is diagnosed before malformed move operands.
  for instr in ["Inop(XO(XH))", "Ijumptable(XH, [XH, XO(XH)])", "Iop(Omove, NIL, XH, XO(XH))"] {
    ignore(rtltyping_check(prefix + "Nodes(Node010(\{instr})), XH)", "Error([\{at}, \{bad}])"))
  }
  let tail = "Itailcall(Mksignature(NIL, Xbool, cc_default), INR(XH), NIL)"
  for (instr, err) in [
    ("Iop(Omove, NIL, XH, XH)", "ill-formed move"),
    ("Ireturn(NONE)", "bad return"),
    (tail, "bad return type in tailcall"),
  ] {
    let msg = "MSG(\{@lib.coq_string(err)})"
    ignore(rtltyping_check(prefix + "Nodes(Node010(\{instr})), XH)", "Error([\{at}, \{msg}])"))
  }
}

///|
test "RTLtyping rejects duplicate parameters and a register with conflicting types" {
  let f = (args : String, params : String) =>
    "Mkfunction(Mksignature(\{args}, Xint, cc_default), \{params}, int_of_num(0), Nodes(Node010(Ireturn(SOME(XH)))), XH)"
  let duplicate = @lib.coq_string("duplicate parameters")
  let mismatch = @lib.coq_string("bad definition/use of variable ")
  ignore(rtltyping_check(f("[Xint, Xint]", "[XH, XH]"), "Error(msg(\{duplicate}))"))
  ignore(rtltyping_check(f("[Xlong]", "[XH]"), "Error([MSG(\{mismatch}), POS(XH)])"))
}

///|
test "RTLtyping preserves the generated helper's assignment and types its return instruction" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let prove = (goal : String, tac : @tactics.Tactic) => @tactics.prove(tm(goal), tac)
  let seq = (steps : Array[@tactics.Tactic]) => @tactics.every(@list.List(steps))
  let rw = (facts : Array[@kernel.Thm]) => @simp.rewrite_tac(@list.List(facts))
  let f = compiler_rtl_graphs()[1]
  let program = "(Mkprogram([(XH, Gfun(Internal(\{f})))], [XH], XH) : Program[Fundef[Rtl_function], Unit])"
  let env = "unityping_makeassign(Tint, Unityping_Mk(ptree_set(XH, Tint, ptree_empty), NIL))"
  let typed = @drule.match_mp(th("rtltyping_type_function_correct"))(rtltyping_check(f, "OK(\{env})"))
  let program_wt = prove("rtltyping_wt_program(\{program})", seq([
    rw([th("rtltyping_wt_program"), th("prog_defs"), @lists.thm("MEM"), @pair.thm("PAIR_EQ"),
      @ind_types.injectivity("globdef")]),
    @tactics.repeat_tac(@tactics.strip_tac),
    @simp.asm_rewrite_tac(@list.List([th("rtltyping_wt_fundef")])),
    @tactics.exists_tac(tm(env)), @tactics.accept_tac(typed),
  ]))
  let regs = "pmap_init(Vundef)"
  let start = "State(NIL, \{f}, Vundef, XO(XH), \{regs}, mem_empty)"
  let finish = "State(NIL, \{f}, Vundef, XH, pmap_set(XH, Vint(word(0)), \{regs}), mem_empty)"
  let start_wt = prove("rtltyping_wt_state(\{start})", seq([
    rw([th("rtltyping_wt_state")]), @tactics.exists_tac(tm(env)),
    rw([typed, th("rtltyping_wt_stackframes"), th("rtl_fn_sig"), th("signature_main"),
      th("sig_res"), th("rtltyping_wt_regset"), th("pmap_gi"), th("val_has_type")]),
  ]))
  let iop = @bool.conjuncts_rule(th("rtl_step_rules")).to_array()[1]
  let constant = @bool.ispecl(@list.List([tm("Ointconst(word(0))"), tm("(NIL : List[Positive])")]), iop)
  let step = prove("rtl_step(genv_globalenv(\{program}), \{start}, NIL, \{finish})", seq([
    @tactics.match_mp_tac(constant),
    rw([th("rtl_fn_code"), th("ptree_gss"), @lists.thm("MAP"), th("eval_operation"), th("eval_operation_with_symbols")]),
  ]))
  let preserves = @drule.match_mp(th("rtltyping_subject_reduction"))(program_wt)
  let finish_wt = @bool.mp(@drule.match_mp(preserves)(step), start_wt)
  let next = prove("ptree_get(XH, rtl_fn_code(\{f})) == SOME(Ireturn(SOME(XH)))",
    rw([th("rtl_fn_code"), th("ptree_gsspec"), @ind_types.distinctness("positive")]))
  let inv = @drule.match_mp(@drule.match_mp(th("rtltyping_wt_instr_inv"))(finish_wt))(next)
  let result = "pmap_set(XH, Vint(word(0)), \{regs})"
  let expected = "∃ te : (Positive) -> Typ, rtltyping_wt_instr(\{f}, te, Ireturn(SOME(XH))) && rtltyping_wt_regset(te, \{result})"
  assert_true(@basics.aconv(@kernel.concl(inv), tm(expected)))
  assert_true(@kernel.hyp(inv).is_empty())
  assert_true(@kernel.frees(@kernel.concl(inv)).is_empty())
}
