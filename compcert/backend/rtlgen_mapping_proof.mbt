// CompCert v3.18, RTLgenspec.v and RTLgenproof.v. See rtlgen.mbt
// for the license. Register validity bounds the registers in a mapping.
// Well-formedness separates the locals from each other and from the
// let-bound registers. Two let-bound variables may share a register.

///|
let rtlgen_map_inj : String = (
  #|(∀ id1 : Positive, ∀ id2 : Positive, ∀ r : Positive,
  #|  ptree_get(id1, rtlgen_map_vars(m)) == SOME(r) →
  #|  ptree_get(id2, rtlgen_map_vars(m)) == SOME(r) → id1 == id2)
)

///|
let rtlgen_map_disj : String = (
  #|(∀ id : Positive, ∀ r : Positive, ptree_get(id, rtlgen_map_vars(m)) == SOME(r) →
  #|  MEM(r, rtlgen_map_letvars(m)) → F)
)

///|
fn define_rtlgen_map_wf() -> Unit raise {
  def("rtlgen_map_wf", "∀ m : Rtlgen_mapping, rtlgen_map_wf(m) == (\{rtlgen_map_inj} && \{rtlgen_map_disj})")
}

///|
fn prove_rtlgen_reg_validity() -> Unit raise {
  let valid = thm("rtlgen_reg_valid")
  let fresh = thm("rtlgen_reg_fresh")
  let regs = thm("rtlgen_regs_valid")
  let map_valid = thm("rtlgen_map_valid")
  let states = "∀ s1 : Rtlgen_state, ∀ s2 : Rtlgen_state, "
  let incr = "rtlgen_state_incr(s1, s2) → "
  let r = "∀ r : Positive, "
  lemma("rtlgen_valid_fresh_absurd", r + (
    #|∀ s : Rtlgen_state, rtlgen_reg_valid(r, s) → rtlgen_reg_fresh(r, s) → F
  ), seq([rw([valid, fresh]), op_meson([])]))
  lemma("rtlgen_valid_fresh_different", (
    #|∀ r1 : Positive, ∀ r2 : Positive, ∀ s : Rtlgen_state,
    #|rtlgen_reg_valid(r1, s) → rtlgen_reg_fresh(r2, s) → !(r1 == r2)
  ), op_meson([thm("rtlgen_valid_fresh_absurd")]))
  lemma("rtlgen_reg_valid_incr", r + states + incr + (
    #|rtlgen_reg_valid(r, s1) → rtlgen_reg_valid(r, s2)
  ), seq([rw([thm("rtlgen_state_incr"), valid]), op_meson([thm("Plt_Ple_trans")])]))
  let more = thm("rtlgen_reg_valid_incr")
  lemma("rtlgen_reg_fresh_decr", r + states + incr + (
    #|rtlgen_reg_fresh(r, s2) → rtlgen_reg_fresh(r, s1)
  ), seq([rw([fresh]), op_meson([@simp.rewrite_rule(@list.List([valid]))(more)])]))
  lemma("rtlgen_regs_valid_nil", "∀ s : Rtlgen_state, rtlgen_regs_valid(NIL, s)",
    rw([regs, @lists.thm("MEM")]))
  lemma("rtlgen_regs_valid_cons", (
    #|∀ r1 : Positive, ∀ rl : List[Positive], ∀ s : Rtlgen_state,
    #|rtlgen_reg_valid(r1, s) → rtlgen_regs_valid(rl, s) → rtlgen_regs_valid(CONS(r1, rl), s)
  ), seq([rw([regs, @lists.thm("MEM")]), op_meson([])]))
  lemma("rtlgen_regs_valid_app", (
    #|∀ rl1 : List[Positive], ∀ rl2 : List[Positive], ∀ s : Rtlgen_state,
    #|rtlgen_regs_valid(rl1, s) → rtlgen_regs_valid(rl2, s) → rtlgen_regs_valid(APPEND(rl1, rl2), s)
  ), seq([rw([regs, @lists.thm("MEM_APPEND")]), op_meson([])]))
  lemma("rtlgen_regs_valid_incr", states + "∀ rl : List[Positive], " + incr + (
    #|rtlgen_regs_valid(rl, s1) → rtlgen_regs_valid(rl, s2)
  ), seq([rw([regs]), op_meson([more])]))
  lemma("rtlgen_map_valid_incr", states + "∀ m : Rtlgen_mapping, " + incr + (
    #|rtlgen_map_valid(m, s1) → rtlgen_map_valid(m, s2)
  ), seq([rw([map_valid]), op_meson([more])]))
  let new_reg = "rtlgen_new_reg(s1) == OK((r, s2)) → "
  let alloc = seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    rw([thm("rtlgen_new_reg"), @ind_types.injectivity("res"), @pair.thm("PAIR_EQ")]),
    @tactics.strip_tac, subst_vars(),
  ])
  lemma("rtlgen_new_reg_valid", states + r + new_reg + "rtlgen_reg_valid(r, s2)",
    seq([alloc, rw([valid, thm("rtlgen_st_nextreg"), thm("Plt_succ")])]))
  lemma("rtlgen_new_reg_fresh", states + r + new_reg + "rtlgen_reg_fresh(r, s1)",
    seq([alloc, rw([fresh, thm("Plt_strict")])]))
  lemma("rtlgen_new_reg_not_in_map", states + "∀ m : Rtlgen_mapping, " + r + new_reg + (
    #|rtlgen_map_valid(m, s1) → !rtlgen_reg_in_map(m, r)
  ), seq([rw([map_valid]), op_meson([thm("rtlgen_new_reg_fresh"), thm("rtlgen_valid_fresh_absurd")])]))
}

///|
fn prove_rtlgen_mapping() -> Unit raise {
  prove_rtlgen_reg_validity()
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let valid = thm("rtlgen_map_valid")
  let inside = thm("rtlgen_reg_in_map")
  let none = @ind_types.distinctness("option")
  let wf = thm("rtlgen_map_wf")
  for (suffix, body) in [("inj", rtlgen_map_inj), ("disj", rtlgen_map_disj)] {
    lemma("rtlgen_map_wf_" + suffix, "∀ m : Rtlgen_mapping, rtlgen_map_wf(m) → " + body,
      seq([rw([wf]), op_meson([])]))
  }
  let empty = [thm("rtlgen_init_mapping"), thm("rtlgen_map_vars"), thm("rtlgen_map_letvars"),
    thm("ptree_gempty"), @lists.thm("MEM"), none]
  lemma("rtlgen_init_mapping_valid", "∀ s : Rtlgen_state, rtlgen_map_valid(rtlgen_init_mapping, s)",
    rw([valid, inside] + empty))
  lemma("rtlgen_init_mapping_wf", "rtlgen_map_wf(rtlgen_init_mapping)", rw([wf] + empty))
  let res = [thm("rtlgen_ret"), thm("rtlgen_error"), @ind_types.distinctness("res"),
    @ind_types.injectivity("res"), @pair.thm("PAIR_EQ"), @ind_types.injectivity("option"), none]
  for (op, ty, lookup) in [
    ("rtlgen_find_var", "Positive", "ptree_get(x, rtlgen_map_vars(m))"),
    ("rtlgen_find_letvar", "Num", "list_nth_z(rtlgen_map_letvars(m), int_of_num(x))"),
  ] {
    let key = if ty == "Positive" {
      "ptree_get((x : Positive), rtlgen_map_vars((m : Rtlgen_mapping)))"
    } else {
      "list_nth_z(rtlgen_map_letvars((m : Rtlgen_mapping)), int_of_num((x : Num)))"
    }
    let split = @tactics.struct_cases_tac(@bool.ispec(@common.tm(key), @ind_types.cases("option")))
    lemma(op + "_inv", (
      $|∀ m : Rtlgen_mapping, ∀ x : \{ty}, ∀ s : Rtlgen_state, ∀ r : Positive, ∀ t : Rtlgen_state,
      $|\{op}(m, x, s) == OK((r, t)) → t == s && \{lookup} == SOME(r)
    ), seq([gens, rw([thm(op)]), split, rw(res), op_meson([])]))
    let ctx = (
      $|∀ s1 : Rtlgen_state, ∀ s2 : Rtlgen_state, ∀ m : Rtlgen_mapping, ∀ x : \{ty}, ∀ r : Positive,
      $|\{op}(m, x, s1) == OK((r, s2)) →
    )
    lemma(op + "_in_map", ctx + "rtlgen_reg_in_map(m, r)",
      seq([rw([inside]), op_meson([thm(op + "_inv"), thm("list_nth_z_in")])]))
    lemma(op + "_valid", ctx + "rtlgen_map_valid(m, s1) → rtlgen_reg_valid(r, s1)",
      seq([rw([valid]), op_meson([thm(op + "_in_map")])]))
    lemma(op + "_incr", ctx + "rtlgen_state_incr(s1, s2)",
      op_meson([thm(op + "_inv"), thm("rtlgen_state_incr_refl")]))
  }
  prove_rtlgen_add_var()
  prove_rtlgen_add_vars()
}

///|
fn prove_rtlgen_add_var() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let valid = thm("rtlgen_map_valid")
  let inside = thm("rtlgen_reg_in_map")
  let wf = thm("rtlgen_map_wf")
  let fields = [thm("rtlgen_map_vars"), thm("rtlgen_map_letvars")]
  let updated = "Rtlgen_Mkmapping(ptree_set(name, r, rtlgen_map_vars(m)), rtlgen_map_letvars(m))"
  let call = "rtlgen_add_var(m, name, s1) == OK(((r, m'), s2)) → "
  let states = "∀ s1 : Rtlgen_state, ∀ s2 : Rtlgen_state, ∀ m : Rtlgen_mapping, "
  let operation = states + "∀ m' : Rtlgen_mapping, ∀ name : Positive, ∀ r : Positive, " + call
  let find = states + "∀ name : Positive, ∀ r : Positive, ∀ m' : Rtlgen_mapping, " + call
  lemma("rtlgen_add_var_inv", operation + "rtlgen_new_reg(s1) == OK((r, s2)) && m' == " + updated,
    seq([gens, rw([thm("rtlgen_add_var"), thm("rtlgen_bind"), thm("rtlgen_new_reg"),
      thm("bind"), @pair.thm("FST"), @pair.thm("SND"), thm("rtlgen_ret"),
      @ind_types.injectivity("res"), @pair.thm("PAIR_EQ")]),
      @tactics.strip_tac, subst_vars(), rw([])]))
  let inv = thm("rtlgen_add_var_inv")
  lemma("rtlgen_add_var_incr", operation + "rtlgen_state_incr(s1, s2)",
    op_meson([inv, thm("rtlgen_new_reg_incr")]))
  let result = seq([gens, @tactics.disch_then(h =>
    rw([@bool.conjunct2(@drule.match_mp(inv)(h)), thm("ptree_gss")] + fields))])
  lemma("rtlgen_add_var_find", find + "ptree_get(name, rtlgen_map_vars(m')) == SOME(r)", result)
  lemma("rtlgen_add_var_letenv", (
    #|∀ m : Rtlgen_mapping, ∀ name : Positive, ∀ s1 : Rtlgen_state,
    #|∀ r : Positive, ∀ m' : Rtlgen_mapping, ∀ s2 : Rtlgen_state,
  ) + call + "rtlgen_map_letvars(m') == rtlgen_map_letvars(m)", result)
  let lookup = @tactics.prove(@common.tm((
    #|∀ t : Ptree_tree[Positive], ∀ id : Positive, ∀ name : Positive, ∀ r : Positive, ∀ x : Positive,
    #|ptree_get(id, ptree_set(name, r, t)) == SOME(x) → x == r || ptree_get(id, t) == SOME(x)
  )), seq([gens, rw([thm("ptree_gsspec")]), @class.cond_cases_tac,
    rw([@ind_types.injectivity("option")]), op_meson([])]))
  lemma("rtlgen_add_var_valid", operation + (
    #|rtlgen_map_valid(m, s1) → rtlgen_reg_valid(r, s2) && rtlgen_map_valid(m', s2)
  ), seq([gens, @tactics.disch_then(h => @tactics.disch_then(old => {
    let facts = @drule.match_mp(inv)(h)
    let new_reg = @bool.conjunct1(facts)
    let allocated = cminorgen_apply("rtlgen_new_reg_valid", [new_reg])
    let incr = cminorgen_apply("rtlgen_add_var_incr", [h])
    let prior = cminorgen_apply("rtlgen_map_valid_incr", [incr, old])
    seq([rw([@bool.conjunct2(facts), allocated, valid, inside] + fields),
      op_meson([allocated, lookup, @simp.rewrite_rule(@list.List([valid, inside]))(prior)])])
  }))]))
  lemma("rtlgen_add_var_wf", find + (
    #|rtlgen_map_wf(m) → rtlgen_map_valid(m, s1) → rtlgen_map_wf(m')
  ), seq([gens, @tactics.disch_then(h => @tactics.disch_then(pre => @tactics.disch_then(old => {
    let facts = @drule.match_mp(inv)(h)
    let fresh = cminorgen_apply("rtlgen_new_reg_not_in_map", [@bool.conjunct1(facts), old])
    seq([rw([@bool.conjunct2(facts), wf, thm("ptree_gsspec")] + fields),
      @tactics.conj_tac, gens, @tactics.repeat_tac(@class.cond_cases_tac),
      rw([@ind_types.injectivity("option")]), op_meson([
        @simp.rewrite_rule(@list.List([wf]))(pre), @simp.rewrite_rule(@list.List([inside]))(fresh),
      ])])
  })))]))
  let letvar = [thm("rtlgen_add_letvar"), inside, @lists.thm("MEM")] + fields
  lemma("rtlgen_add_letvar_valid", (
    #|∀ m : Rtlgen_mapping, ∀ s : Rtlgen_state, ∀ r : Positive,
    #|rtlgen_map_valid(m, s) → rtlgen_reg_valid(r, s) → rtlgen_map_valid(rtlgen_add_letvar(m, r), s)
  ), seq([rw([valid] + letvar), op_meson([])]))
  lemma("rtlgen_add_letvar_wf", (
    #|∀ m : Rtlgen_mapping, ∀ r : Positive,
    #|rtlgen_map_wf(m) → !rtlgen_reg_in_map(m, r) → rtlgen_map_wf(rtlgen_add_letvar(m, r))
  ), seq([rw([wf] + letvar), op_meson([])]))
}

///|
/// Apply the tail induction hypothesis to the first successful computation.
/// The callback receives this instance, the tail run and the head run.
fn rtlgen_add_vars_induct(
  step : (@kernel.Thm, @kernel.Thm, @kernel.Thm) -> @tactics.Tactic raise,
) -> @tactics.Tactic raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ret = [thm("rtlgen_ret"), @ind_types.injectivity("res"), @pair.thm("PAIR_EQ")]
  let nil = seq([gens, rw([thm("rtlgen_add_vars")] + ret),
    @tactics.strip_tac, subst_vars(), rw([thm("rtlgen_regs_valid_nil"), thm("rtlgen_state_incr_refl")]),
    op_meson([])])
  @tactics.thenl(@lists.list_induct_tac, @list.List([
    nil,
    seq([gens, @tactics.pop_assum(ih => @tactics.disch_then(run => {
      let parts = cminorgen_apply("rtlgen_add_vars_cons_inv", [run])
      let combine = (h : @kernel.Thm) => {
        let tail = @bool.conjunct1(h)
        let head = @bool.conjunct1(@bool.conjunct2(h))
        seq([rw([@bool.conjunct2(@bool.conjunct2(h))]), step(@drule.match_mp(ih)(tail), tail, head)])
      }
      @tactics.choose_then(@tactics.choose_then(
        @tactics.choose_then(@tactics.choose_then(combine))))(parts)
    }))]),
  ]))
}

///|
/// The recursive call allocates the tail first. The head allocation
/// preserves the tail registers and can shadow a local of the same name.
fn prove_rtlgen_add_vars() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ret = [thm("rtlgen_ret"), @ind_types.injectivity("res"), @pair.thm("PAIR_EQ")]
  let unpack = (run : @kernel.Thm) => @tactics.strip_assume_tac(
    @simp.rewrite_rule(@list.List(ret))(cminorgen_apply("rtlgen_bind2_inversion", [run])),
  )
  lemma("rtlgen_add_vars_cons_inv", (
    #|∀ m : Rtlgen_mapping, ∀ head : Positive, ∀ tail : List[Positive], ∀ s1 : Rtlgen_state,
    #|∀ regs : List[Positive], ∀ m2 : Rtlgen_mapping, ∀ s2 : Rtlgen_state,
    #|rtlgen_add_vars(m, CONS(head, tail), s1) == OK(((regs, m2), s2)) →
    #|  (∃ rest : List[Positive], ∃ mid : Rtlgen_mapping, ∃ s : Rtlgen_state, ∃ r : Positive,
    #|  rtlgen_add_vars(m, tail, s1) == OK(((rest, mid), s)) &&
    #|  rtlgen_add_var(mid, head, s) == OK(((r, m2), s2)) && regs == CONS(r, rest))
  ), seq([gens, rw([thm("rtlgen_add_vars")]), @tactics.disch_then(unpack),
    @tactics.pop_assum(unpack), subst_vars(), op_meson([])]))
  let names = "∀ names : List[Positive], "
  let states = "∀ s1 : Rtlgen_state, ∀ s2 : Rtlgen_state, "
  let maps = "∀ m1 : Rtlgen_mapping, ∀ m2 : Rtlgen_mapping, ∀ rl : List[Positive], "
  let run = "rtlgen_add_vars(m1, names, s1) == OK(((rl, m2), s2)) → "
  let context = names + states + maps + run
  lemma("rtlgen_add_vars_incr", context + "rtlgen_state_incr(s1, s2)",
    rtlgen_add_vars_induct((ih, _, head) => @tactics.accept_tac(cminorgen_apply("rtlgen_state_incr_trans", [
      ih, cminorgen_apply("rtlgen_add_var_incr", [head]),
    ]))))
  lemma("rtlgen_add_vars_valid", context + (
    #|rtlgen_map_valid(m1, s1) → rtlgen_regs_valid(rl, s2) && rtlgen_map_valid(m2, s2)
  ), rtlgen_add_vars_induct((ih, _, head) => @tactics.disch_then(old => {
    let tail_ok = @bool.mp(ih, old)
    let head_ok = cminorgen_apply("rtlgen_add_var_valid", [head, @bool.conjunct2(tail_ok)])
    let incr = cminorgen_apply("rtlgen_add_var_incr", [head])
    let regs = cminorgen_apply("rtlgen_regs_valid_incr", [incr, @bool.conjunct1(tail_ok)])
    let cons = cminorgen_apply("rtlgen_regs_valid_cons", [@bool.conjunct1(head_ok), regs])
    @tactics.accept_tac(@bool.conj(cons, @bool.conjunct2(head_ok)))
  })))
  lemma("rtlgen_add_vars_letenv", names + (
    #|∀ m1 : Rtlgen_mapping, ∀ s1 : Rtlgen_state, ∀ rl : List[Positive],
    #|∀ m2 : Rtlgen_mapping, ∀ s2 : Rtlgen_state,
  ) + run + "rtlgen_map_letvars(m2) == rtlgen_map_letvars(m1)",
    rtlgen_add_vars_induct((ih, _, head) => rw([cminorgen_apply("rtlgen_add_var_letenv", [head]), ih])))
  lemma("rtlgen_add_vars_wf", context + (
    #|rtlgen_map_wf(m1) → rtlgen_map_valid(m1, s1) → rtlgen_map_wf(m2)
  ), rtlgen_add_vars_induct((ih, tail, head) => @tactics.disch_then(wf => @tactics.disch_then(old => {
    let valid = @bool.conjunct2(cminorgen_apply("rtlgen_add_vars_valid", [tail, old]))
    let mid = @bool.mp(@bool.mp(ih, wf), old)
    @tactics.accept_tac(cminorgen_apply("rtlgen_add_var_wf", [head, mid, valid]))
  }))))
}

///|
/// The state validity carried by a Coq success is explicit in HOL.
fn prove_rtlgen_mapping_preserves() -> Unit raise {
  let pass = thm("rtlgen_preserves")
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let m = "∀ m : Rtlgen_mapping, "
  for (op, ty) in [("rtlgen_find_var", "Positive"), ("rtlgen_find_letvar", "Num")] {
    lemma(op + "_preserves", m + "∀ id : \{ty}, rtlgen_preserves(\{op}(m, id))",
      seq([rw([pass]), op_meson([thm(op + "_inv"), thm("rtlgen_state_incr_refl")])]))
  }
  let post = "rtlgen_st_wf(s1) → rtlgen_st_wf(s2)"
  let ctx = "∀ s1 : Rtlgen_state, ∀ s2 : Rtlgen_state, ∀ m1 : Rtlgen_mapping, ∀ m2 : Rtlgen_mapping, "
  lemma("rtlgen_add_var_st_wf", ctx + (
    #|∀ name : Positive, ∀ r : Positive, rtlgen_add_var(m1, name, s1) == OK(((r, m2), s2)) →
  ) + post, seq([gens, cminorgen_intros(2, hs => {
    let run = @bool.conjunct1(cminorgen_apply("rtlgen_add_var_inv", [hs[0]]))
    @tactics.accept_tac(cminorgen_apply("rtlgen_new_reg_wf", [hs[1], run]))
  })]))
  lemma("rtlgen_add_vars_st_wf", "∀ names : List[Positive], " + ctx + (
    #|∀ rl : List[Positive], rtlgen_add_vars(m1, names, s1) == OK(((rl, m2), s2)) →
  ) + post, rtlgen_add_vars_induct((ih, _, head) => @tactics.disch_then(wf =>
    @tactics.accept_tac(cminorgen_apply("rtlgen_add_var_st_wf", [head, @bool.mp(ih, wf)])))))
  for (op, ty) in [("rtlgen_add_var", "Positive"), ("rtlgen_add_vars", "List[Positive]")] {
    lemma(op + "_preserves", m + "∀ ids : \{ty}, rtlgen_preserves(\{op}(m, ids))",
      seq([rw([pass, @pair.thm("FORALL_PAIR_THM")]), gens, cminorgen_intros(2, hs => {
        let wf = cminorgen_apply(op + "_st_wf", [hs[1], hs[0]])
        let incr = cminorgen_apply(op + "_incr", [hs[1]])
        @tactics.accept_tac(@bool.conj(wf, incr))
      })]))
  }
}
