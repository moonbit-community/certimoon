// CompCert v3.18, RTLgen.v and RTLgenspec.v. Translation and
// specification of exits and jump tables. See rtlgen.mbt for the license.

///|
fn define_rtlgen_exit() -> Unit raise {
  def("rtlgen_transl_exit", (
    #|∀ nexits : List[Positive], ∀ n : Num, ∀ s : Rtlgen_state, rtlgen_transl_exit(nexits, n, s) ==
    #|  (match list_nth_z(nexits, int_of_num(n)) {
    $|    NONE => rtlgen_error(msg(\{@lib.coq_string("RTLgen: wrong exit")}), s);
    #|    SOME(ne) => rtlgen_ret(ne, s)
    #|  })
  ))
  rec_def("rtlgen_transl_jumptable", @ind_types.thm("list_RECURSION"), (
    #|(rtlgen_transl_jumptable : (List[Positive], List[Num], Rtlgen_state) ->
    #|  Res[(List[Positive], Rtlgen_state)])(nexits, NIL, s) == rtlgen_ret(NIL, s) &&
    #|rtlgen_transl_jumptable(nexits, CONS(t1, tl), s) ==
    #|  rtlgen_bind(rtlgen_transl_exit(nexits, t1), (n1 : Positive) =>
    #|    rtlgen_bind(rtlgen_transl_jumptable(nexits, tl), (nl : List[Positive]) =>
    #|      rtlgen_ret(CONS(n1, nl))), s)
  ))
  def("rtlgen_tr_jumptable", (
    #|∀ nexits : List[Positive], ∀ tbl : List[Num], ∀ ttbl : List[Positive],
    #|rtlgen_tr_jumptable(nexits, tbl, ttbl) ==
    #|  (∀ v : Int, ∀ act : Num, list_nth_z(tbl, v) == SOME(act) →
    #|    (∃ n : Positive, list_nth_z(ttbl, v) == SOME(n) && list_nth_z(nexits, int_of_num(act)) == SOME(n)))
  ))
}

///|
fn prove_rtlgen_exit() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let nexits = "∀ nexits : List[Positive], "
  let s = "∀ s : Rtlgen_state, "
  let t = "∀ t : Rtlgen_state, "
  let exit = nexits + "∀ n : Num, "
  let table = nexits + "∀ tbl : List[Num], "
  let ok = [thm("rtlgen_ret"), thm("rtlgen_error"), @ind_types.distinctness("res"),
    @ind_types.injectivity("res"), @pair.thm("PAIR_EQ"), @ind_types.injectivity("option")]
  let key = @common.tm("list_nth_z((nexits : List[Positive]), int_of_num((n : Num)))")
  lemma("rtlgen_transl_exit_charact", exit + s + "∀ ne : Positive, " + t + (
    #|rtlgen_transl_exit(nexits, n, s) == OK((ne, t)) →
    #|  list_nth_z(nexits, int_of_num(n)) == SOME(ne) && t == s
  ), seq([
    gens, rw([thm("rtlgen_transl_exit")]),
    @tactics.struct_cases_tac(@bool.ispec(key, @ind_types.cases("option"))), rw(ok), op_meson([]),
  ]))
  let spec = thm("rtlgen_tr_jumptable")
  let lookup = thm("list_nth_z")
  let cons = @tactics.prove(@common.tm(table + (
    #|∀ n : Num, ∀ ne : Positive, ∀ nl : List[Positive],
    #|list_nth_z(nexits, int_of_num(n)) == SOME(ne) → rtlgen_tr_jumptable(nexits, tbl, nl) →
    #|  rtlgen_tr_jumptable(nexits, CONS(n, tbl), CONS(ne, nl))
  )), seq([
    gens, rw([spec, lookup]), @tactics.disch_tac, @tactics.disch_tac,
    gens, @class.cond_cases_tac, rw(ok), op_meson([]),
  ]))
  let run = thm("rtlgen_transl_jumptable")
  let bind = thm("rtlgen_bind_inversion")
  let nil = seq([
    rw([run, spec, lookup, @ind_types.distinctness("option")] + ok), op_meson([]),
  ])
  let step = seq([
    gens, @tactics.disch_then(ih => seq([
      gens, rw([run]), @tactics.disch_then(h => @tactics.strip_assume_tac(@simp.rewrite_rule(@list.List(ok))(@drule.match_mp(bind)(h)))),
      cshmgen_apply_facts(bind, 1, h => @tactics.strip_assume_tac(@simp.rewrite_rule(@list.List(ok))(h))),
      subst_vars(), g => {
        let head = cminorgen_apply("rtlgen_transl_exit_charact", [cminorgen_fact(g, "rtlgen_transl_exit")])
        let tail = @drule.match_mp(ih)(cminorgen_fact(g, "rtlgen_transl_jumptable"))
        let result = @drule.match_mp(@drule.match_mp(cons)(@bool.conjunct1(head)))(@bool.conjunct1(tail))
        @tactics.accept_tac(@bool.conj(result, @kernel.trans(@bool.conjunct2(tail), @bool.conjunct2(head))))(g)
      },
    ])),
  ])
  lemma("rtlgen_transl_jumptable_charact", table + s + "∀ nl : List[Positive], " + t + (
    #|rtlgen_transl_jumptable(nexits, tbl, s) == OK((nl, t)) →
    #|  rtlgen_tr_jumptable(nexits, tbl, nl) && t == s
  ), seq([
    @tactics.gen_tac, @tactics.match_mp_tac(@ind_types.thm("list_INDUCT")),
    @tactics.thenl(@tactics.conj_tac, @list.List([nil, step])),
  ]))
  for (name, params, arg, ty) in [
    ("transl_exit", exit, "n", "Positive"),
    ("transl_jumptable", table, "tbl", "List[Positive]"),
  ] {
    let op = "rtlgen_" + name
    let rule = thm(op + "_charact")
    let comp = op + "(nexits, " + arg
    let valid = op_meson([rule, thm("rtlgen_state_incr_refl")])
    lemma(op + "_incr", params + s + "∀ x : \{ty}, " + t +
      "\{comp}, s) == OK((x, t)) → rtlgen_state_incr(s, t)", valid)
    lemma(op + "_preserves", params + "rtlgen_preserves(\{comp}))", seq([rw([thm("rtlgen_preserves")]), valid]))
  }
}

///|
fn define_rtlgen_exitexpr() -> Unit raise {
  rec_def("rtlgen_transl_exitexpr", thm("cminorsel_exitexpr_recursion"), (
    #|(rtlgen_transl_exitexpr : (Rtlgen_mapping, Cminorsel_exitexpr, List[Positive], Rtlgen_state) ->
    #|  Res[(Positive, Rtlgen_state)])(m, CminorSel_XEexit(n), nexits, s) ==
    #|  rtlgen_transl_exit(nexits, n, s) &&
    #|rtlgen_transl_exitexpr(m, CminorSel_XEjumptable(a, tbl), nexits, s) ==
    #|  rtlgen_bind(rtlgen_alloc_reg(m, a), (r : Positive) =>
    #|    rtlgen_bind(rtlgen_transl_jumptable(nexits, tbl), (tbl' : List[Positive]) =>
    #|      rtlgen_bind(rtlgen_add_instr(Ijumptable(r, tbl')), (n1 : Positive) =>
    #|        rtlgen_transl_expr(m, a, r, n1))), s) &&
    #|rtlgen_transl_exitexpr(m, CminorSel_XEcondition(c, b1, b2), nexits, s) ==
    #|  rtlgen_bind(rtlgen_transl_exitexpr(m, b2, nexits), (nc : Positive) =>
    #|    rtlgen_bind(rtlgen_transl_exitexpr(m, b1, nexits), (nb : Positive) =>
    #|      rtlgen_transl_condexpr(m, c, nb, nc)), s) &&
    #|rtlgen_transl_exitexpr(m, CminorSel_XElet(a, b), nexits, s) ==
    #|  rtlgen_bind(rtlgen_new_reg, (r : Positive) =>
    #|    rtlgen_bind(rtlgen_transl_exitexpr(rtlgen_add_letvar(m, r), b, nexits), (n1 : Positive) =>
    #|      rtlgen_transl_expr(m, a, r, n1)), s)
  ))
  relation("rtlgen_tr_exitexpr",
    "(Ptree_tree[Rtl_instruction], Rtlgen_mapping, Cminorsel_exitexpr, Positive, List[Positive]) -> Bool", [
      (
        #|list_nth_z(nexits, int_of_num(x)) == SOME(n) →
        #|  rtlgen_tr_exitexpr(c, m, CminorSel_XEexit(x), n, nexits)
      ),
      (
        #|rtlgen_tr_jumptable(nexits, tbl, tbl') && rtlgen_tr_expr(c, m, NIL, a, ns, n1, r, NONE) &&
        #|ptree_get(n1, c) == SOME(Ijumptable(r, tbl')) →
        #|  rtlgen_tr_exitexpr(c, m, CminorSel_XEjumptable(a, tbl), ns, nexits)
      ),
      (
        #|rtlgen_tr_condition(c, m, NIL, a1, ns, n2, n3) &&
        #|rtlgen_tr_exitexpr(c, m, a2, n2, nexits) && rtlgen_tr_exitexpr(c, m, a3, n3, nexits) →
        #|  rtlgen_tr_exitexpr(c, m, CminorSel_XEcondition(a1, a2, a3), ns, nexits)
      ),
      (
        #|!rtlgen_reg_in_map(m, r) && rtlgen_tr_expr(c, m, NIL, a, ns, n1, r, NONE) &&
        #|rtlgen_tr_exitexpr(c, rtlgen_add_letvar(m, r), b, n1, nexits) →
        #|  rtlgen_tr_exitexpr(c, m, CminorSel_XElet(a, b), ns, nexits)
      ),
    ])
}

///|
fn prove_rtlgen_exitexpr_incr() -> Unit raise {
  let states = "∀ s1 : Rtlgen_state, ∀ s2 : Rtlgen_state, rtlgen_state_incr(s1, s2) → "
  let args = "∀ m : Rtlgen_mapping, ∀ a : Cminorsel_exitexpr, ∀ ns : Positive, ∀ nexits : List[Positive], "
  let at = (c : String) => "rtlgen_tr_exitexpr(\{c}, m, a, ns, nexits)"
  let old = "rtlgen_st_code(s1)"
  let next = at("rtlgen_st_code(s2)")
  let rules = @bool.conjuncts_rule(thm("rtlgen_tr_exitexpr_rules")).to_array()
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let step = rules.mapi(fn(i, rule) raise {
    let keep = match i {
      1 => [thm("rtlgen_tr_expr_incr"), thm("rtlgen_instr_at_incr")]
      2 => [thm("rtlgen_tr_condition_incr")]
      3 => [thm("rtlgen_tr_expr_incr")]
      _ => []
    }
    seq([gens, @tactics.disch_tac, @tactics.disch_tac, subst_vars(), op_meson([rule] + keep)])
  })
  let induction = @tactics.prove(@common.tm(states +
    "(∀ c : Ptree_tree[Rtl_instruction], \{args}\{at("c")} → c == \{old} → \{next})"), seq([
    gens, @tactics.disch_tac, @tactics.match_mp_tac(thm("rtlgen_tr_exitexpr_induct")),
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List(step)),
  ]))
  lemma("rtlgen_tr_exitexpr_incr", states + "(\{args}\{at(old)} → \{next})", seq([
    gens, @tactics.disch_then(inc => seq([
      gens, @tactics.disch_then(h => @tactics.accept_tac(@bool.mp(
        @drule.match_mp(@drule.match_mp(induction)(inc))(h),
        @kernel.refl(@common.tm("rtlgen_st_code((s1 : Rtlgen_state))")),
      ))),
    ])),
  ]))
}

///|
let rtlgen_exit_context : String =
  "∀ nexits : List[Positive], ∀ a : Cminorsel_exitexpr, ∀ m : Rtlgen_mapping, "

///|
let rtlgen_exit_success : String = rtlgen_exit_context + (
  #|∀ s : Rtlgen_state, ∀ ns : Positive, ∀ t : Rtlgen_state,
  #|rtlgen_transl_exitexpr(m, a, nexits, s) == OK((ns, t)) → rtlgen_st_wf(s) →
)

///|
// Each recursive call advances the state used by the next call.
// The false branch is generated first, then the true branch.
fn rtlgen_exit_induct(
  expr : @kernel.Thm,
  cond : @kernel.Thm,
  finish : (Int, Array[@kernel.Thm], Array[@kernel.Thm], Array[@kernel.Thm], Array[@kernel.Thm]) -> @tactics.Tactic raise,
) -> @tactics.Tactic raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let expand = @simp.rewrite_rule(@list.List([thm("rtlgen_preserves")]))
  let op = (name : String) => expand(thm("rtlgen_" + name + "_preserves"))
  let branch = (i : Int, ih : Array[@kernel.Thm]) => {
    let ops = match i {
      0 => [op("transl_exit")]
      1 => [op("alloc_reg"), op("transl_jumptable"), op("add_instr"), expand(expr)]
      2 => [ih[1], ih[0], expand(cond)]
      _ => [op("new_reg"), ih[0], expand(expr)]
    }
    seq([gens, rw([thm("rtlgen_transl_exitexpr")]), cminorgen_intros(2, hs =>
      rtlgen_runs(ops.length(), hs[0], runs => {
        let valid = [hs[1]]
        let growth = []
        for j, call in runs {
          let recursive = (i == 2 && j < 2) || (i == 3 && j == 1)
          let proof = if recursive {
            rtlgen_apply(ops[j], [call, valid[j]])
          } else {
            rtlgen_apply(ops[j], [valid[j], call])
          }
          valid.push(@bool.conjunct1(proof))
          let progress = @bool.conjunct2(proof)
          growth.push(if recursive { @bool.conjunct1(progress) } else { progress })
        }
        finish(i, ih, runs, valid, growth)
      }))])
  }
  let recursive = (i : Int) => seq([
    gens, @tactics.disch_then(h => branch(i, @bool.conjuncts_rule(h).to_array())),
  ])
  seq([
    @tactics.gen_tac, @tactics.match_mp_tac(thm("cminorsel_exitexpr_induct")),
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac),
      @list.List([branch(0, []), branch(1, []), recursive(2), recursive(3)])),
  ])
}

///|
let rtlgen_exit_spec : String =
  "rtlgen_map_valid(m, s) → rtlgen_tr_exitexpr(rtlgen_st_code(t), m, a, ns, nexits)"

///|
let rtlgen_exit_full : String = rtlgen_exit_success + (
  #|rtlgen_st_wf(t) && rtlgen_state_incr(s, t) &&
) + "(" + rtlgen_exit_spec + ")"

///|
fn rtlgen_exitexpr_proof(
  expr_ok : @kernel.Thm,
  cond_ok : @kernel.Thm,
  expr : @kernel.Thm,
  cond : @kernel.Thm,
) -> @tactics.Tactic raise {
  let rules = @bool.conjuncts_rule(thm("rtlgen_tr_exitexpr_rules")).to_array()
  let apply = rtlgen_apply
  let empty = (wf : @kernel.Thm) => {
    let (_, s) = @kernel.dest_comb(@kernel.concl(wf))
    @bool.ispec(s, thm("rtlgen_regs_valid_nil"))
  }
  let more = (inc : @kernel.Thm, map : @kernel.Thm) => cminorgen_apply("rtlgen_map_valid_incr", [inc, map])
  let reg = (inc : @kernel.Thm, r : @kernel.Thm) => cminorgen_apply("rtlgen_reg_valid_incr", [inc, r])
  let lift = (inc : @kernel.Thm, piece : @kernel.Thm) => cminorgen_apply("rtlgen_tr_exitexpr_incr", [inc, piece])
  let combine = (a : @kernel.Thm, b : @kernel.Thm) => cminorgen_apply("rtlgen_state_incr_trans", [a, b])
  let fragment = (ih : @kernel.Thm, run : @kernel.Thm, wf : @kernel.Thm, map : @kernel.Thm) => {
    let result = apply(ih, [run, wf])
    @bool.mp(@bool.conjunct2(@bool.conjunct2(result)), map)
  }
  rtlgen_exit_induct(expr_ok, cond_ok, (i, ih, runs, wf, inc) => {
    let mut total = inc[0]
    for k = 1; k < inc.length(); k = k + 1 {
      total = combine(total, inc[k])
    }
    let front = [@tactics.accept_tac(wf[runs.length()]), @tactics.accept_tac(total)]
    let body = @tactics.disch_then(map => {
      let intro = (a : @kernel.Thm, b : @kernel.Thm, c : @kernel.Thm) =>
        @tactics.accept_tac(@drule.match_mp(rules[i])(@bool.conj(a, @bool.conj(b, c))))
      match i {
        0 => {
          let found = cminorgen_apply("rtlgen_transl_exit_charact", runs)
          @tactics.match_accept_tac(@drule.match_mp(rules[0])(@bool.conjunct1(found)))
        }
        1 => {
          let (alloc, table, emit, run) = (runs[0], runs[1], runs[2], runs[3])
          let tbl = @bool.conjunct1(cminorgen_apply("rtlgen_transl_jumptable_charact", [table]))
          let at = cminorgen_apply("rtlgen_add_instr_at", [emit])
          let keep = cminorgen_apply("rtlgen_instr_at_incr", [inc[3], at])
          let target = cminorgen_apply("rtlgen_alloc_reg_target_ok", [map, empty(wf[0]), alloc])
          let valid = cminorgen_apply("rtlgen_alloc_reg_valid", [map, alloc])
          let growth = combine(inc[1], inc[2])
          let input = more(growth, more(inc[0], map))
          let translated = apply(expr, [run, wf[3], input, target, empty(wf[3]), reg(growth, valid)])
          intro(tbl, translated, keep)
        }
        2 => {
          let no = fragment(ih[1], runs[0], wf[0], map)
          let next = more(inc[0], map)
          let yes = fragment(ih[0], runs[1], wf[1], next)
          let guarded = apply(cond, [runs[2], wf[2], more(inc[1], next), empty(wf[2])])
          intro(guarded, lift(inc[2], yes), lift(combine(inc[1], inc[2]), no))
        }
        _ => {
          let fresh = cminorgen_apply("rtlgen_new_reg_not_in_map", [runs[0], map])
          let valid = cminorgen_apply("rtlgen_new_reg_valid", [runs[0]])
          let next = more(inc[0], map)
          let scope = cminorgen_apply("rtlgen_add_letvar_valid", [next, valid])
          let body = fragment(ih[0], runs[1], wf[1], scope)
          let target = cminorgen_apply("rtlgen_new_reg_target_ok", [map, empty(wf[0]), runs[0]])
          let arg = rtlgen_expr_arg(runs[2])
          let translated = apply(expr, [
            runs[2], wf[2], more(inc[1], next), @bool.ispec(arg, target), empty(wf[2]), reg(inc[1], valid),
          ])
          intro(fresh, translated, lift(inc[2], body))
        }
      }
    })
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List(front + [body]))
  })
}

///|
// Prove the graph specification together with state growth. In the
// recursive cases the graph is needed only for valid mappings, while
// state well-formedness is independent of the mapping.
fn prove_rtlgen_exitexpr() -> Unit raise {
  let full = @tactics.prove(@common.tm(rtlgen_exit_full), rtlgen_exitexpr_proof(
    thm("rtlgen_transl_expr_preserves"), thm("rtlgen_transl_condexpr_preserves"),
    thm("rtlgen_transl_expr_charact"), thm("rtlgen_transl_condexpr_charact"),
  ))
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let result = (index : Int) => seq([
    gens, cminorgen_intros(2, hs => {
      let parts = @bool.conjuncts_rule(rtlgen_apply(full, hs)).to_array()
      @tactics.accept_tac(parts[index])
    }),
  ])
  lemma("rtlgen_transl_exitexpr_charact", rtlgen_exit_success + rtlgen_exit_spec, result(2))
  lemma("rtlgen_transl_exitexpr_incr", rtlgen_exit_success + "rtlgen_state_incr(s, t)", result(1))
  lemma("rtlgen_transl_exitexpr_preserves", rtlgen_exit_context +
    "rtlgen_preserves(rtlgen_transl_exitexpr(m, a, nexits))", seq([
      rw([thm("rtlgen_preserves")]), gens, cminorgen_intros(2, hs => {
        let parts = @bool.conjuncts_rule(rtlgen_apply(full, [hs[1], hs[0]])).to_array()
        @tactics.accept_tac(@bool.conj(parts[0], parts[1]))
      }),
    ]))
}
