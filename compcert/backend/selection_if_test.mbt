// Closed if-conversion cases for Selection.v. See selection.mbt for the license.

///|
fn selection_if_reduce() -> @tactics.Tactic raise {
  let rules = [
    "selection_if_conversion", "selection_if_conversion_base", "selection_classify_stmt",
    "selectop_select_supported", "cminortyping_safe_expr", "cminortyping_safe_binop",
    "cminortyping_is_known", "cminortyping_known_id", "pset_in", "pset_mem", "pset_add", "pset_empty",
    "fold_left", "cminor_fn_vars", "cminor_fn_params", "ptree_gsspec", "ptree_gempty",
  ].map(@compcert_backend.thm) + [
    @ind_types.distinctness("option"), @ind_types.distinctness("positive"),
    @ind_types.distinctness("cminor_expr"), @ind_types.distinctness("cminorsel_stmt"),
  ]
  @simp.rewrite_tac(@list.List(rules))
}

///|
test "Selection converts a single destination only with safe operands and heuristic approval" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let reduce = selection_if_reduce()
  let reloc = "((id : Positive) => F)"
  let heuristic = "((dst : Positive) => (c : Cminor_expr) => (a : Cminor_expr) => " +
    "(b : Cminor_expr) => (ty : Typ) => (k : Cminorsel_stmt) => k == CminorSel_Sskip)"
  let ki = "pset_add(XH, pset_add(XO(XH), pset_empty))"
  let cond = "Cminor_Evar(XO(XH))"
  let old = "Cminor_Evar(XH)"
  let one = "Cminor_Econst(Cminor_Ointconst(word(1)))"
  let two = "Cminor_Econst(Cminor_Ointconst(word(2)))"
  let assign = (a : String) => "Cminor_Sassign(XH, \{a})"
  let skip = "Cminor_Sskip"
  let kont = "CminorSel_Sskip"
  let check = (ty : String, left : String, right : String, k : String, target : String) => {
    let env = "((id : Positive) => \{ty})"
    let call = "selection_if_conversion(\{reloc}, F, \{heuristic}, \{ki}, \{env}, \{cond}, \{left}, \{right}, \{k})"
    let proof = @tactics.prove(@common.tm("\{call} == \{target}"), reduce)
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
    if target != "NONE" {
      let labels = @drule.match_mp(th("selection_if_conversion_nolabel"))(proof)
      assert_true(@kernel.hyp(labels).is_empty())
      assert_true(@kernel.frees(@kernel.concl(labels)).is_empty())
    }
  }
  let select = (a : String, b : String) =>
    "SOME(CminorSel_Sassign(XH, selection_sel_select_expr(\{reloc}, F, Tint, \{cond}, \{a}, \{b})))"
  check("Tint", skip, assign(two), kont, select(old, two))
  check("Tint", assign(one), assign(old), kont, select(one, old))
  check("Tint", assign(one), assign(two), kont, select(one, two))
  check("Tint", assign(one), assign(two), "CminorSel_Sreturn(NONE)", "NONE")
  check("Tfloat", assign(one), assign(two), kont, "NONE")
  check("Tint", skip, skip, kont, "NONE")
  check("Tint", assign(one), "Cminor_Sassign(XO(XH), \{two})", kont, "NONE")
  check("Tint", skip, "Cminor_Sassign(XI(XH), \{one})", kont, "NONE")
  check("Tint", assign("Cminor_Eload(Mint32, \{old})"), skip, kont, "NONE")
  check("Tint", skip, assign("Cminor_Ebinop(Cminor_Odivu, \{one}, \{two})"), kont, "NONE")
  check("Tint", assign(one), "Cminor_Slabel(XH, \{skip})", kont, "NONE")
}

///|
/// With a false condition the source skips, and the target assigns the
/// previous value of the destination. Discharge every simulation premise.
test "Selection simulates the skipped arm of a converted conditional" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let ge = "(genv_empty_genv(NIL) : Cminor_genv)"
  let tge = "(genv_empty_genv(NIL) : Cminorsel_genv)"
  let reloc = "((id : Positive) => F)"
  let heuristic = "((dst : Positive) => (c : Cminor_expr) => (a : Cminor_expr) => " +
    "(b : Cminor_expr) => (ty : Typ) => (k : Cminorsel_stmt) => T)"
  let cond = "Cminor_Econst(Cminor_Ointconst(integers_zero))"
  let one = "Cminor_Econst(Cminor_Ointconst(word(1)))"
  let yes = "Cminor_Sassign(XH, \{one})"
  let src = "Cminor_Sifthenelse(\{cond}, \{yes}, Cminor_Sskip)"
  let sel = "selection_sel_select_expr(\{reloc}, F, Tint, \{cond}, \{one}, Cminor_Evar(XH))"
  let dst = "CminorSel_Sassign(XH, \{sel})"
  let f = "Cminor_Mkfunction(signature_main, NIL, [XH], int_of_num(0), \{src})"
  let tf = "CminorSel_Mkfunction(signature_main, NIL, [XH], int_of_num(0), \{dst})"
  let e = "ptree_set(XH, Vint(word(7)), ptree_empty)"
  let args = [
    ge, tge, reloc, "F", heuristic, f, "((id : Positive) => Tint)", "Xint", cond,
    yes, "Cminor_Sskip", "CminorSel_Sskip", dst, "Vint(integers_zero)", "F",
    "Cminor_Kstop", tf, "CminorSel_Kstop", "Vundef", e, "mem_empty", e, "mem_empty",
  ]
  let mut rule = @bool.specl(@list.List(args.map(tm)), th("selection_if_conversion_correct"))
  let discharge = (tac : @tactics.Tactic) => {
    let goal = @basics.dest_imp(@kernel.concl(rule)).0
    rule = @bool.mp(rule, @tactics.prove(goal, tac))
  }
  let rw = (names : Array[String]) => @simp.rewrite_tac(@list.List(names.map(th)))
  let seq = (steps : Array[@tactics.Tactic]) => @tactics.every(@list.List(steps))
  let lookup = @simp.rewrite_tac(@list.List([
    th("ptree_gempty"), th("ptree_gss"), @ind_types.distinctness("option"),
  ]))
  discharge(rw(["genv_find_symbol", "genv_empty_genv_fields"]))
  discharge(selection_if_reduce())
  discharge(seq([
    rw(["cminortyping_def_env", "cminor_fn_vars", "cminor_fn_params"]),
    @simp.rewrite_tac(@list.List([@lists.thm("MEM")])), @tactics.gen_tac,
    @tactics.disch_then(h => @tactics.subst1_tac(h)),
    @tactics.exists_tac(tm("Vint(word(7))")), lookup,
  ]))
  discharge(seq([
    rw(["cminortyping_wt_env", "ptree_gsspec"]), @tactics.gen_tac, @tactics.gen_tac,
    @class.cond_cases_tac, lookup, @simp.rewrite_tac(@list.List([@ind_types.injectivity("option")])),
    @tactics.disch_then(h => @tactics.subst1_tac(@equal.sym(h))), rw(["val_has_type"]),
  ]))
  discharge(rw(["cminortyping_wt_stmt", "cminortyping_wt_expr", "cminortyping_type_constant"]))
  discharge(rw(["cminortyping_wt_stmt"]))
  let constant = @bool.conjuncts_rule(th("cminor_eval_expr_rules")).to_array()[1]
  discharge(seq([@tactics.match_mp_tac(constant), rw(["cminor_eval_constant"])]))
  let truth = @bool.spec(tm("(integers_zero : Word[32])"), th("val_bool_of_val_rules"))
  discharge(@tactics.accept_tac(@simp.rewrite_rule(@list.List([th("integers_eq_true")]))(truth)))
  discharge(seq([rw(["selection_env_lessdef"]), @meson.meson_tac(@list.List([th("val_lessdef_rules")]))]))
  discharge(rw(["mem_extends_refl"]))
  assert_true(@kernel.hyp(rule).is_empty())
  assert_true(@kernel.frees(@kernel.concl(rule)).is_empty())
  let result = @simp.rewrite_rule(@list.List([]))(rule)
  let expected = tm((
    #|∃ n : Num, ∃ e1 : Cminor_env, ∃ e1' : Cminor_env,
    $|cminorsel_step(\{tge}, CminorSel_State(\{tf}, \{dst}, CminorSel_Kstop, Vundef, \{e}, mem_empty), NIL,
    $|  CminorSel_State(\{tf}, CminorSel_Sskip, CminorSel_Kstop, Vundef, e1', mem_empty)) &&
    $|selection_eventually(\{ge}, n, Cminor_State(\{f}, Cminor_Sskip, Cminor_Kstop, Vundef, \{e}, mem_empty),
    $|  (u : Cminor_state) => u == Cminor_State(\{f}, Cminor_Sskip, Cminor_Kstop, Vundef, e1, mem_empty)) &&
    #|selection_env_lessdef(e1, e1')
  ))
  assert_true(@basics.aconv(@kernel.concl(result), expected))
}
