// Closed constraint solver computations. See unityping.mbt for the license.

///|
fn unityping_check(formula : String) -> @kernel.Thm raise {
  @common.load()
  let rules = [
    "unityping_solve", "unityping_solve_constraints", "unityping_solve_n", "unityping_round",
    "unityping_solve_rec", "unityping_weight_typenv", "unityping_set_list", "unityping_set",
    "unityping_move", "unityping_initial", "unityping_lookup", "unityping_add", "unityping_defer",
    "unityping_te_typ", "unityping_te_equ", "unityping_makeassign",
    "bind", "bind2", "ptree_gsspec", "ptree_gempty",
  ].map(@common.thm) + [
    @lists.thm("LENGTH"), @pair.thm("FST"), @pair.thm("SND"),
    @ind_types.distinctness("positive"), @ind_types.injectivity("positive"),
    @ind_types.distinctness("typ"),
  ]
  let proof = @tactics.prove(@common.tm(formula), @simp.rewrite_tac(@list.List(rules)))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  proof
}

///|
test "Unityping revisits an equality after the type becomes known" {
  let seed = "ptree_set(XH, Tlong, ptree_empty)"
  let e = "Unityping_Mk(\{seed}, [(XI(XH), XO(XH)), (XO(XH), XH)])"
  let map1 = "ptree_set(XO(XH), Tlong, \{seed})"
  let first = "Unityping_Mk(\{map1}, [(XI(XH), XO(XH))])"
  ignore(unityping_check("unityping_round(\{e}) == OK((\{first}, T))"))
  let final_env = "Unityping_Mk(ptree_set(XI(XH), Tlong, \{map1}), NIL)"
  let sol = "unityping_makeassign(Tint, \{final_env})"
  let result = unityping_check("unityping_solve(Tint, \{e}) == OK(\{sol})")
  let valid = @drule.match_mp(@common.thm("unityping_solve_sound"))(result)
  assert_true(@basics.aconv(@kernel.concl(valid), @common.tm("unityping_satisf(\{sol}, \{e})")))
  assert_true(@kernel.hyp(valid).is_empty())
  ignore(unityping_check("\{sol}(XI(XH)) == Tlong"))
}

///|
test "Unityping defaults an unconstrained cycle and reports inconsistent moves and arity" {
  let cycle = "Unityping_Mk((ptree_empty : Ptree_tree[Typ]), [(XH, XO(XH)), (XO(XH), XH)])"
  ignore(unityping_check("unityping_solve(Tsingle, \{cycle}) == OK(unityping_makeassign(Tsingle, \{cycle}))"))
  ignore(unityping_check("unityping_makeassign(Tsingle, \{cycle}, XH) == Tsingle"))
  let map1 = "ptree_set(XI(XH), Tfloat, ptree_set(XH, Tlong, ptree_empty))"
  let bad = "Unityping_Mk(\{map1}, [(XO(XH), XH), (XI(XH), XO(XH))])"
  let from_msg = @lib.coq_string("ill-typed move from ")
  let to_msg = @lib.coq_string(" to ")
  ignore(unityping_check("unityping_solve(Tint, \{bad}) == Error([MSG(\{from_msg}), POS(XI(XH)), MSG(\{to_msg}), POS(XO(XH))])"))
  let arity = @lib.coq_string("arity mismatch")
  ignore(unityping_check("unityping_set_list((unityping_initial : Unityping_typenv[Typ]), [XH], NIL) == Error(msg(\{arity}))"))
}
