// CompCert v3.18, RTLgen.v and RTLgenspec.v, expression graphs.
// See rtlgen.mbt for the license. Mutual induction first recovers
// the graph invariants carried by successful computations in Coq.

///|
let rtlgen_expr_translators : Array[(String, String, String, String)] = [
  ("expr", "Cminorsel_expr", "∀ rd : Positive, ∀ nd : Positive, ", "rd, nd"),
  ("exprlist", "Cminorsel_exprlist", "∀ rl : List[Positive], ∀ nd : Positive, ", "rl, nd"),
  ("condexpr", "Cminorsel_condexpr", "∀ nt : Positive, ∀ nf : Positive, ", "nt, nf"),
]

///|
fn rtlgen_composition(names : Array[String]) -> @tactics.Tactic raise {
  let expand = @simp.rewrite_rule(@list.List([thm("rtlgen_preserves")]))
  let combine = (name : String) => {
    let joint = @simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))(thm(name))
    seq([@tactics.match_mp_tac(expand(joint)), rw([])])
  }
  let leaves = names.map(name =>
    @tactics.match_accept_tac(expand(thm("rtlgen_" + name + "_preserves"))))
  @tactics.repeat_tac(@tactics.first(@list.List(leaves + [
    @tactics.first_assum(h => @tactics.match_accept_tac(h)),
    combine("rtlgen_bind_preserves"), combine("rtlgen_bind2_preserves"), combine("rtlgen_handle_error_preserves"),
    @tactics.conj_tac, @tactics.gen_tac,
  ])))
}

///|
fn prove_rtlgen_expr_preserves() -> Unit raise {
  let pass = thm("rtlgen_preserves")
  let expand = @simp.rewrite_rule(@list.List([pass]))
  let solve = rtlgen_composition([
    "find_var", "find_letvar", "new_reg", "alloc_regs", "add_instr", "add_move", "ret", "error",
  ])
  let step = (list : Bool) => seq([
    @tactics.repeat_tac(@tactics.strip_tac),
    if list { cases_on("rl", "List[Positive]", "list") } else { @tactics.all_tac },
    @tactics.rule_assum_tac(expand),
    rw([pass, thm("rtlgen_transl_expr"), thm("rtlgen_transl_exprlist"), thm("rtlgen_transl_condexpr")]),
    solve,
  ])
  let targets = rtlgen_expr_translators.map(item => {
    let (name, ty, params, args) = item
    "(∀ a : \{ty}, ∀ m : Rtlgen_mapping, \{params}rtlgen_preserves(rtlgen_transl_\{name}(m, a, \{args})))"
  })
  let normal = step(false)
  let lists = step(true)
  let all = @tactics.prove(@common.tm(targets.join(" && ")), seq([
    @tactics.match_mp_tac(thm("cminorsel_expr_induct")),
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
      normal, normal, normal, normal, normal, normal, normal, normal,
      lists, lists, normal, normal, normal,
    ])),
  ]))
  for i, item in rtlgen_expr_translators {
    record("rtlgen_transl_" + item.0 + "_preserves", @bool.conjuncts_rule(all).to_array()[i], "lemma")
  }
}

///|
// Keep the successful calls in bind order, with the intermediate state
// shared by adjacent calls.
fn rtlgen_runs(
  n : Int,
  run : @kernel.Thm,
  done : (Array[@kernel.Thm]) -> @tactics.Tactic raise,
) -> @tactics.Tactic raise {
  if n == 1 {
    return done([run])
  }
  let parts = @simp.rewrite_rule(@list.List([]))(cminorgen_apply("rtlgen_bind_inversion", [run]))
  @tactics.choose_then(x => @tactics.choose_then(y => {
    let (head, tail) = @bool.conj_pair(y)
    seq([@tactics.assume_tac(head), rtlgen_runs(n - 1, tail, rest => done([head] + rest))])
  })(x))(parts)
}

///|
fn rtlgen_apply(rule : @kernel.Thm, hs : Array[@kernel.Thm]) -> @kernel.Thm raise {
  let mut result = rule
  for h in hs {
    result = @drule.match_mp(result)(h)
  }
  result
}

///|
fn prove_rtlgen_expr_aux() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let regs = "∀ r : Positive, ∀ rl : List[Positive], "
  lemma("rtlgen_regs_valid_uncons", regs + (
    #|∀ s : Rtlgen_state, rtlgen_regs_valid(CONS(r, rl), s) →
    #|  rtlgen_reg_valid(r, s) && rtlgen_regs_valid(rl, s)
  ), seq([rw([thm("rtlgen_regs_valid"), @lists.thm("MEM")]), op_meson([])]))
  lemma("rtlgen_target_regs_uncons", rtlgen_tr_prefix + regs + (
    #|∀ a : Cminorsel_expr, ∀ al : Cminorsel_exprlist,
    #|rtlgen_target_regs_ok(map, pr, CminorSel_Econs(a, al), CONS(r, rl)) →
    #|  rtlgen_target_reg_ok(map, pr, a, r) && rtlgen_target_regs_ok(map, CONS(r, pr), al, rl)
  ), seq([gens, @tactics.disch_then(h => {
    let inv = @simp.rewrite_rule(@list.List([
      @ind_types.distinctness("cminorsel_exprlist"),
      @ind_types.injectivity("cminorsel_exprlist"), @ind_types.injectivity("list"),
    ]))
    @tactics.mp_tac(inv(@simp.once_rewrite_rule(@list.List([thm("rtlgen_target_regs_ok_cases")]))(h)))
  }), @tactics.strip_tac, subst_vars(), @simp.asm_rewrite_tac(@list.List([]))]))
  lemma("rtlgen_alloc_optreg_map_ok", (
    #|∀ m : Rtlgen_mapping, ∀ dst : Option[Positive], ∀ r : Positive, ∀ s : Rtlgen_state, ∀ t : Rtlgen_state,
    #|rtlgen_map_valid(m, s) → rtlgen_alloc_optreg(m, dst, s) == OK((r, t)) → rtlgen_reg_map_ok(m, r, dst)
  ), seq([
    gens, cases_on("dst", "Option[Positive]", "option"), rw([thm("rtlgen_alloc_optreg")]),
    op_meson([thm("rtlgen_find_var_inv"), thm("rtlgen_new_reg_not_in_map"), thm("rtlgen_reg_map_ok_rules")]),
  ]))
}
