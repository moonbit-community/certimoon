// CompCert v3.18, backend/RTLgenspec.v and RTLgen.v. See rtlgen.mbt
// for the license. The target may reuse the source variable's register.
// A temporary must be outside the mapping and the preserved registers.

///|
fn define_rtlgen_targets() -> Unit raise {
  let ctx = "∀ m : Rtlgen_mapping, ∀ pr : List[Positive], "
  relation("rtlgen_target_reg_ok",
    "(Rtlgen_mapping, List[Positive], Cminorsel_expr, Positive) -> Bool", [
      ctx + (
        #|∀ id : Positive, ∀ r : Positive, ptree_get(id, rtlgen_map_vars(m)) == SOME(r) →
        #|  rtlgen_target_reg_ok(m, pr, CminorSel_Evar(id), r)
      ),
      ctx + (
        #|∀ idx : Num, ∀ r : Positive, list_nth_z(rtlgen_map_letvars(m), int_of_num(idx)) == SOME(r) →
        #|  rtlgen_target_reg_ok(m, pr, CminorSel_Eletvar(idx), r)
      ),
      ctx + (
        #|∀ a : Cminorsel_expr, ∀ r : Positive, !rtlgen_reg_in_map(m, r) && !MEM(r, pr) →
        #|  rtlgen_target_reg_ok(m, pr, a, r)
      ),
    ])
  relation("rtlgen_target_regs_ok",
    "(Rtlgen_mapping, List[Positive], Cminorsel_exprlist, List[Positive]) -> Bool", [
      ctx + "rtlgen_target_regs_ok(m, pr, CminorSel_Enil, NIL)",
      ctx + (
        #|∀ a : Cminorsel_expr, ∀ al : Cminorsel_exprlist, ∀ r : Positive, ∀ rl : List[Positive],
        #|rtlgen_target_reg_ok(m, pr, a, r) && rtlgen_target_regs_ok(m, CONS(r, pr), al, rl) →
        #|  rtlgen_target_regs_ok(m, pr, CminorSel_Econs(a, al), CONS(r, rl))
      ),
    ])
  let ret = "∀ s : Rtlgen_state, ∀ m : Rtlgen_mapping, "
  relation("rtlgen_return_reg_ok", "(Rtlgen_state, Rtlgen_mapping, Option[Positive]) -> Bool", [
    ret + "rtlgen_return_reg_ok(s, m, NONE)",
    ret + (
      #|∀ r : Positive, !rtlgen_reg_in_map(m, r) && rtlgen_reg_valid(r, s) →
      #|  rtlgen_return_reg_ok(s, m, SOME(r))
    ),
  ])
  def("rtlgen_ret_reg", (
    #|∀ sg : Signature, ∀ r : Positive, rtlgen_ret_reg(sg, r) == (if sig_res(sg) == Xvoid { NONE } else { SOME(r) })
  ))
}

///|
fn prove_rtlgen_targets() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let ctx = "∀ m : Rtlgen_mapping, ∀ pr : List[Positive], "
  let head = ctx + "∀ a : Cminorsel_expr, ∀ r : Positive, rtlgen_target_reg_ok(m, pr, a, r) → "
  let rules = @bool.conjuncts_rule(thm("rtlgen_target_reg_ok_rules")).to_array()
  lemma("rtlgen_target_reg_ok_append", head + (
    #|(∀ pr' : List[Positive], (∀ u : Positive, MEM(u, pr') → rtlgen_reg_in_map(m, u) || !(u == r)) →
    #|  rtlgen_target_reg_ok(m, APPEND(pr', pr), a, r))
  ), seq([
    @tactics.match_mp_tac(thm("rtlgen_target_reg_ok_induct")),
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List(rules.map(rule => seq([
      strip, @tactics.match_mp_tac(rule), rw([@lists.thm("MEM_APPEND")]), op_meson([]),
    ])))),
  ]))
  lemma("rtlgen_target_reg_ok_cons", head + (
    #|(∀ u : Positive, rtlgen_reg_in_map(m, u) || !(u == r) → rtlgen_target_reg_ok(m, CONS(u, pr), a, r))
  ), seq([
    gens, @tactics.disch_then(h => {
      let append = cminorgen_apply("rtlgen_target_reg_ok_append", [h])
      let cons = @bool.spec(@common.tm("[(u : Positive)]"), append)
      seq([gens, @tactics.disch_tac, @tactics.mp_tac(cons),
        rw([@lists.thm("APPEND"), @lists.thm("MEM")]), op_meson([])])
    }),
  ]))
  lemma("rtlgen_new_reg_target_ok", ctx + (
    #|∀ s1 : Rtlgen_state, ∀ a : Cminorsel_expr, ∀ r : Positive, ∀ s2 : Rtlgen_state,
    #|rtlgen_map_valid(m, s1) → rtlgen_regs_valid(pr, s1) → rtlgen_new_reg(s1) == OK((r, s2)) →
    #|  rtlgen_target_reg_ok(m, pr, a, r)
  ), seq([
    rw([thm("rtlgen_regs_valid")]), strip, @tactics.match_mp_tac(rules[2]),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      op_meson([thm("rtlgen_new_reg_not_in_map")]),
      op_meson([thm("rtlgen_new_reg_fresh"), thm("rtlgen_valid_fresh_absurd")]),
    ])),
  ]))
  let (none, some) = @bool.conj_pair(thm("rtlgen_return_reg_ok_rules"))
  lemma("rtlgen_return_reg_ok_incr", (
    #|∀ s : Rtlgen_state, ∀ m : Rtlgen_mapping, ∀ r : Option[Positive], rtlgen_return_reg_ok(s, m, r) →
    #|  (∀ t : Rtlgen_state, rtlgen_state_incr(s, t) → rtlgen_return_reg_ok(t, m, r))
  ), seq([
    @tactics.match_mp_tac(thm("rtlgen_return_reg_ok_induct")), rw([none]), strip,
    @tactics.match_mp_tac(some), op_meson([thm("rtlgen_reg_valid_incr")]),
  ]))
  lemma("rtlgen_new_reg_return_ok", (
    #|∀ s1 : Rtlgen_state, ∀ r : Positive, ∀ s2 : Rtlgen_state, ∀ m : Rtlgen_mapping, ∀ sg : Signature,
    #|rtlgen_new_reg(s1) == OK((r, s2)) → rtlgen_map_valid(m, s1) →
    #|  rtlgen_return_reg_ok(s2, m, rtlgen_ret_reg(sg, r))
  ), seq([
    strip, rw([thm("rtlgen_ret_reg")]), @class.cond_cases_tac, rw([none]),
    @tactics.match_mp_tac(some), op_meson([thm("rtlgen_new_reg_not_in_map"), thm("rtlgen_new_reg_valid")]),
  ]))
}

///|
// Both a call destination and an expression can reuse a local. Only
// expressions can also read a register from the let environment.
fn prove_rtlgen_single_alloc() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let local_var = "rtlgen_find_var"
  let bound = "rtlgen_find_letvar"
  let m = "∀ m : Rtlgen_mapping, "
  let r = "∀ r : Positive, "
  let states = "∀ s1 : Rtlgen_state, ∀ s2 : Rtlgen_state, "
  let valid = "rtlgen_map_valid(m, s1) → "
  for (name, input) in [
    ("rtlgen_alloc_reg", "Cminorsel_expr"), ("rtlgen_alloc_optreg", "Option[Positive]"),
  ] {
    let expr = name == "rtlgen_alloc_reg"
    let a = "∀ a : \{input}, "
    let ok = "\{name}(m, a, s1) == OK((r, s2)) → "
    let run = (lookup : (String) -> @tactics.Tactic raise, fresh : @tactics.Tactic) => {
      let branch = if expr {
        selectop_match([lookup(local_var), lookup(bound), fresh])
      } else {
        @tactics.thenl(cases_on("a", input, "option"), @list.List([
          seq([rw([]), fresh]), seq([rw([]), lookup(local_var)]),
        ]))
      }
      seq([gens, rw([thm(name)]), branch])
    }
    lemma(name + "_incr", a + states + m + r + ok + "rtlgen_state_incr(s1, s2)",
      run(op => op_meson([thm(op + "_incr")]), op_meson([thm("rtlgen_new_reg_incr")])))
    lemma(name + "_valid", a + states + m + r + valid + ok + "rtlgen_reg_valid(r, s2)",
      run(op => op_meson([thm(op + "_valid"), thm(op + "_inv")]), op_meson([thm("rtlgen_new_reg_valid")])))
    lemma(name + "_fresh_or_in_map", m + a + "∀ s1 : Rtlgen_state, " + r + "∀ s2 : Rtlgen_state, " +
      valid + ok + "rtlgen_reg_in_map(m, r) || rtlgen_reg_fresh(r, s1)",
      run(op => op_meson([thm(op + "_in_map")]), op_meson([thm("rtlgen_new_reg_fresh")])))
  }
  let rules = @bool.conjuncts_rule(thm("rtlgen_target_reg_ok_rules")).to_array()
  lemma("rtlgen_alloc_reg_target_ok", m + (
    #|∀ pr : List[Positive], ∀ s1 : Rtlgen_state, ∀ a : Cminorsel_expr, ∀ r : Positive, ∀ s2 : Rtlgen_state,
    #|rtlgen_map_valid(m, s1) → rtlgen_regs_valid(pr, s1) → rtlgen_alloc_reg(m, a, s1) == OK((r, s2)) →
    #|  rtlgen_target_reg_ok(m, pr, a, r)
  ), seq([
    gens, rw([thm("rtlgen_alloc_reg")]), selectop_match([
      op_meson([thm(local_var + "_inv"), rules[0]]), op_meson([thm(bound + "_inv"), rules[1]]),
      op_meson([thm("rtlgen_new_reg_target_ok")]),
    ]),
  ]))
}

///|
// Invert both monadic binds. The head allocation's final state is
// the initial state for the tail, and only the list result is combined.
fn rtlgen_alloc_regs_inv() -> @kernel.Thm raise {
  let inversion = thm("rtlgen_bind_inversion")
  let finish = @simp.rewrite_rule(@list.List([
    thm("rtlgen_ret"), @ind_types.injectivity("res"), @pair.thm("PAIR_EQ"),
  ]))
  @tactics.prove(@common.tm((
    #|∀ m : Rtlgen_mapping, ∀ a : Cminorsel_expr, ∀ al : Cminorsel_exprlist,
    #|∀ s1 : Rtlgen_state, ∀ rl : List[Positive], ∀ s2 : Rtlgen_state,
    #|rtlgen_alloc_regs(m, CminorSel_Econs(a, al), s1) == OK((rl, s2)) →
    #|  (∃ r : Positive, ∃ u : Rtlgen_state, ∃ rs : List[Positive],
    #|    rl == CONS(r, rs) && rtlgen_alloc_reg(m, a, s1) == OK((r, u)) &&
    #|    rtlgen_alloc_regs(m, al, u) == OK((rs, s2)))
  )), seq([
    @tactics.repeat_tac(@tactics.gen_tac), rw([thm("rtlgen_alloc_regs")]),
    @tactics.disch_then(h => @tactics.strip_assume_tac(finish(@drule.match_mp(inversion)(h)))),
    cshmgen_apply_facts(inversion, 1, h => @tactics.strip_assume_tac(finish(h))),
    subst_vars(), op_meson([]),
  ]))
}

///|
fn prove_rtlgen_alloc_regs() -> Unit raise {
  let gen = @tactics.gen_tac
  let gens = @tactics.repeat_tac(gen)
  let induct = @tactics.match_mp_tac(thm("cminorsel_exprlist_induct"))
  let (empty, cons) = @bool.conj_pair(thm("rtlgen_target_regs_ok_rules"))
  let inv = rtlgen_alloc_regs_inv()
  let nil = seq([
    rw([thm("rtlgen_alloc_regs"), thm("rtlgen_ret"), @ind_types.injectivity("res"), @pair.thm("PAIR_EQ")]),
    @tactics.repeat_tac(@tactics.strip_tac), subst_vars(),
    rw([thm("rtlgen_state_incr_refl"), thm("rtlgen_regs_valid_nil"), empty]),
    op_meson([@lists.thm("MEM")]),
  ])
  let step = (count : Int, finish : (@kernel.Thm, @kernel.Thm, @kernel.Thm, @kernel.Thm) -> @tactics.Tactic raise) => seq([
    gens, @tactics.disch_then(ih => seq([
      gens, @tactics.replicate_tac(count, @tactics.disch_tac),
      @tactics.disch_then(h => @tactics.strip_assume_tac(@drule.match_mp(inv)(h))),
      subst_vars(), g => {
        let head = cminorgen_fact(g, "rtlgen_alloc_reg")
        let tail = cminorgen_fact(g, "rtlgen_alloc_regs")
        let incr = cminorgen_apply("rtlgen_alloc_reg_incr", [head])
        finish(ih, head, tail, incr)(g)
      },
    ])),
  ])
  let split = (proof : @tactics.Tactic) => seq([
    induct, @tactics.thenl(@tactics.conj_tac, @list.List([nil, proof])),
  ])
  let al = "∀ al : Cminorsel_exprlist, "
  let m = "∀ m : Rtlgen_mapping, "
  let rl = "∀ rl : List[Positive], "
  let initial = "∀ s1 : Rtlgen_state, "
  let final_state = "∀ s2 : Rtlgen_state, "
  let valid = "rtlgen_map_valid(m, s1) → "
  let ok = "rtlgen_alloc_regs(m, al, s1) == OK((rl, s2)) → "
  let params = al + initial + final_state + m + rl
  lemma("rtlgen_alloc_regs_incr", params + ok + "rtlgen_state_incr(s1, s2)",
    split(step(0, (ih, _, tail, incr) => {
      let rest = @drule.match_mp(ih)(tail)
      @tactics.accept_tac(cminorgen_apply("rtlgen_state_incr_trans", [incr, rest]))
    })))
  lemma("rtlgen_alloc_regs_valid", params + valid + ok + "rtlgen_regs_valid(rl, s2)",
    split(step(1, (ih, head, tail, incr) => g => {
      let before = cminorgen_fact(g, "rtlgen_map_valid")
      let after = cminorgen_apply("rtlgen_map_valid_incr", [incr, before])
      let r = cminorgen_apply("rtlgen_alloc_reg_valid", [before, head])
      let rest = @drule.match_mp(@drule.match_mp(ih)(after))(tail)
      let more = cminorgen_apply("rtlgen_alloc_regs_incr", [tail])
      let still = cminorgen_apply("rtlgen_reg_valid_incr", [more, r])
      @tactics.accept_tac(cminorgen_apply("rtlgen_regs_valid_cons", [still, rest]))(g)
    })))
  let fresh = step(1, (ih, head, tail, incr) => g => {
    let before = cminorgen_fact(g, "rtlgen_map_valid")
    let after = cminorgen_apply("rtlgen_map_valid_incr", [incr, before])
    let r = cminorgen_apply("rtlgen_alloc_reg_fresh_or_in_map", [before, head])
    let rest = @drule.match_mp(@drule.match_mp(ih)(after))(tail)
    seq([
      rw([@lists.thm("MEM")]), gen, @tactics.strip_tac, subst_vars(),
      op_meson([r, rest, @drule.match_mp(thm("rtlgen_reg_fresh_decr"))(incr)]),
    ])(g)
  })
  lemma("rtlgen_alloc_regs_fresh_or_in_map", m + al + initial + rl + final_state + valid + ok + (
    #|(∀ r : Positive, MEM(r, rl) → rtlgen_reg_in_map(m, r) || rtlgen_reg_fresh(r, s1))
  ), seq([gen, split(fresh)]))
  // Preserve the new head as well as all earlier results while evaluating
  // the tail, even when the head reused an existing variable.
  let targets = step(2, (ih, head, tail, incr) => g => {
    let before = cminorgen_fact(g, "rtlgen_map_valid")
    let pr = cminorgen_fact(g, "rtlgen_regs_valid")
    let first = cminorgen_apply("rtlgen_alloc_reg_target_ok", [before, pr, head])
    let after = cminorgen_apply("rtlgen_map_valid_incr", [incr, before])
    let keep = cminorgen_apply("rtlgen_regs_valid_incr", [incr, pr])
    let r = cminorgen_apply("rtlgen_alloc_reg_valid", [before, head])
    let preserved = cminorgen_apply("rtlgen_regs_valid_cons", [r, keep])
    let rest = @drule.match_mp(@drule.match_mp(@drule.match_mp(ih)(after))(preserved))(tail)
    @tactics.accept_tac(@drule.match_mp(cons)(@bool.conj(first, rest)))(g)
  })
  lemma("rtlgen_alloc_regs_target_ok", m + al + "∀ pr : List[Positive], " +
    initial + rl + final_state + valid + "rtlgen_regs_valid(pr, s1) → " + ok +
    "rtlgen_target_regs_ok(m, pr, al, rl)", seq([gen, split(targets)]))
}

///|
fn prove_rtlgen_alloc() -> Unit raise {
  prove_rtlgen_targets()
  prove_rtlgen_single_alloc()
  prove_rtlgen_alloc_regs()
}

///|
// Successful computations from well-formed states also preserve the
// code bound. Pass the intermediate state's invariant to the tail.
fn prove_rtlgen_alloc_preserves() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let pass = thm("rtlgen_preserves")
  let open_rule = @simp.rewrite_rule(@list.List([pass]))
  let apply_rule = (name : String) => @tactics.match_accept_tac(open_rule(thm("rtlgen_" + name + "_preserves")))
  let local_reg = apply_rule("find_var")
  let fresh = apply_rule("new_reg")
  let ctx = "∀ m : Rtlgen_mapping, "
  lemma("rtlgen_alloc_reg_preserves", ctx + (
    #|∀ a : Cminorsel_expr, rtlgen_preserves(rtlgen_alloc_reg(m, a))
  ), seq([
    rw([pass, thm("rtlgen_alloc_reg")]), gens, selectop_match([local_reg, apply_rule("find_letvar"), fresh]),
  ]))
  lemma("rtlgen_alloc_optreg_preserves", ctx + (
    #|∀ dst : Option[Positive], rtlgen_preserves(rtlgen_alloc_optreg(m, dst))
  ), seq([
    rw([pass, thm("rtlgen_alloc_optreg")]), gens, @tactics.thenl(cases_on("dst", "Option[Positive]", "option"),
      @list.List([seq([rw([]), fresh]), seq([rw([]), local_reg])])),
  ]))
  let inv = rtlgen_alloc_regs_inv()
  let single = open_rule(thm("rtlgen_alloc_reg_preserves"))
  let cons = seq([
    gens, @tactics.disch_then(ih => seq([
      gens, cminorgen_intros(2, hs => {
        let more = cminorgen_apply("rtlgen_alloc_regs_incr", [hs[1]])
        let hit = @drule.match_mp(inv)(hs[1])
        seq([@tactics.strip_assume_tac(hit), g => {
          let head = cminorgen_fact(g, "rtlgen_alloc_reg")
          let tail = cminorgen_fact(g, "rtlgen_alloc_regs")
          let first = @drule.match_mp(@drule.match_mp(single)(hs[0]))(head)
          let rest = @drule.match_mp(@drule.match_mp(ih)(@bool.conjunct1(first)))(tail)
          @tactics.accept_tac(@bool.conj(@bool.conjunct1(rest), more))(g)
        }])
      }),
    ])),
  ])
  lemma("rtlgen_alloc_regs_preserves", ctx + (
    #|∀ al : Cminorsel_exprlist, rtlgen_preserves(rtlgen_alloc_regs(m, al))
  ), seq([
    @tactics.gen_tac, @tactics.match_mp_tac(thm("cminorsel_exprlist_induct")), rw([pass]),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([rw([thm("rtlgen_alloc_regs")]), apply_rule("ret")]), cons,
    ])),
  ]))
}
