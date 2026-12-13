// CompCert v3.18, backend/RTLgenspec.v. See rtlgen.mbt for the license.
// The graph for a statement has a normal continuation, enclosing exits,
// reserved label nodes, and the function's return node and register.

///|
fn define_rtlgen_stmt_spec() -> Unit raise {
  let ctx = "∀ c : Ptree_tree[Rtl_instruction], ∀ map : Rtlgen_mapping, "
  let exits = "∀ nexits : List[Positive], ∀ ngoto : Ptree_tree[Positive], "
  let ret = "∀ nret : Positive, ∀ rret : Option[Positive], "
  let nodes = "∀ ns : Positive, ∀ nd : Positive, "
  let flow = nodes + exits + ret
  let id = "∀ id : Positive, "
  let cl = "∀ cl : Cminorsel_exprlist, "
  let reg = "∀ rd : Positive, "
  let indirect = "∀ b : Cminorsel_expr, " + cl + flow
  let direct = id + cl + flow
  let call = ctx + "∀ optid : Option[Positive], ∀ sg : Signature, "
  let tail = ctx + "∀ sg : Signature, "
  let func = "∀ n1 : Positive, ∀ rf : Positive, "
  let args = "∀ n2 : Positive, ∀ rargs : List[Positive], "
  let eval = (
    #|rtlgen_tr_expr(c, map, NIL, b, ns, n1, rf, NONE) &&
    #|rtlgen_tr_exprlist(c, map, [rf], cl, n1, n2, rargs) &&
  )
  let imm = "rtlgen_tr_exprlist(c, map, NIL, cl, ns, n2, rargs) && "
  let result = "rtlgen_reg_map_ok(map, rd, optid) → "
  let after = "nexits, ngoto, nret, rret)"
  let stmt = (s : String) => "rtlgen_tr_stmt(c, map, CminorSel_" + s + ", ns, nd, " + after
  let body = ctx + "∀ sbody : Cminorsel_stmt, " + flow
  let label = ctx + "∀ lbl : Positive, "
  relation("rtlgen_tr_stmt", (
    #|(Ptree_tree[Rtl_instruction], Rtlgen_mapping, Cminorsel_stmt, Positive, Positive,
    #|  List[Positive], Ptree_tree[Positive], Positive, Option[Positive]) -> Bool
  ), [
    ctx + "∀ ns : Positive, " + exits + ret + "rtlgen_tr_stmt(c, map, CminorSel_Sskip, ns, ns, " + after,
    ctx + id + "∀ a : Cminorsel_expr, " + flow + (
      #|∀ r : Positive, ptree_get(id, rtlgen_map_vars(map)) == SOME(r) &&
      #|rtlgen_tr_expr(c, map, NIL, a, ns, nd, r, SOME(id)) →
    ) + stmt("Sassign(id, a)"),
    ctx + (
      #|∀ chunk : Memory_chunk, ∀ addr : Addressing, ∀ al : Cminorsel_exprlist, ∀ b : Cminorsel_expr,
    ) + flow + reg + (
      #|∀ n1 : Positive, ∀ rl : List[Positive], ∀ n2 : Positive,
      #|rtlgen_tr_exprlist(c, map, NIL, al, ns, n1, rl) &&
      #|rtlgen_tr_expr(c, map, rl, b, n1, n2, rd, NONE) &&
      #|ptree_get(n2, c) == SOME(Istore(chunk, addr, rl, rd, nd)) →
    ) + stmt("Sstore(chunk, addr, al, b)"),
    call + indirect + reg + func + args + eval +
      "ptree_get(n2, c) == SOME(Icall(sg, INL(rf), rargs, rd, nd)) && " + result +
      stmt("Scall(optid, sg, INL(b), cl)"),
    call + direct + reg + args + imm +
      "ptree_get(n2, c) == SOME(Icall(sg, INR(id), rargs, rd, nd)) && " + result +
      stmt("Scall(optid, sg, INR(id), cl)"),
    tail + indirect + func + args + eval +
      "ptree_get(n2, c) == SOME(Itailcall(sg, INL(rf), rargs)) → " +
      stmt("Stailcall(sg, INL(b), cl)"),
    tail + direct + args + imm +
      "ptree_get(n2, c) == SOME(Itailcall(sg, INR(id), rargs)) → " +
      stmt("Stailcall(sg, INR(id), cl)"),
    ctx + (
      #|∀ res : Builtin_res[Positive], ∀ ef : External_function, ∀ args : List[Builtin_arg[Cminorsel_expr]],
    ) + flow + (
      #|∀ res' : Builtin_res[Positive], ∀ n1 : Positive, ∀ rargs : List[Positive],
      #|rtlgen_tr_exprlist(c, map, NIL, rtlgen_exprlist_of_expr_list(params_of_builtin_args(args)), ns, n1, rargs) &&
      #|ptree_get(n1, c) == SOME(Ibuiltin(ef, rtlgen_convert_builtin_args(args, rargs), res', nd)) &&
      #|rtlgen_tr_builtin_res(map, res, res') →
    ) + stmt("Sbuiltin(res, ef, args)"),
    ctx + "∀ s1 : Cminorsel_stmt, ∀ s2 : Cminorsel_stmt, " + flow + (
      $|∀ n : Positive, rtlgen_tr_stmt(c, map, s2, n, nd, \{after} &&
      $|rtlgen_tr_stmt(c, map, s1, ns, n, \{after} →
    ) + stmt("Sseq(s1, s2)"),
    ctx + (
      #|∀ a : Cminorsel_condexpr, ∀ strue : Cminorsel_stmt, ∀ sfalse : Cminorsel_stmt,
    ) + flow + (
      #|∀ ntrue : Positive, ∀ nfalse : Positive,
      $|rtlgen_tr_stmt(c, map, strue, ntrue, nd, \{after} &&
      $|rtlgen_tr_stmt(c, map, sfalse, nfalse, nd, \{after} &&
      #|rtlgen_tr_condition(c, map, NIL, a, ns, ntrue, nfalse) →
    ) + stmt("Sifthenelse(a, strue, sfalse)"),
    body + (
      #|∀ nloop : Positive, ∀ nend : Positive,
      $|rtlgen_tr_stmt(c, map, sbody, nloop, nend, \{after} &&
      #|ptree_get(ns, c) == SOME(Inop(nloop)) && ptree_get(nend, c) == SOME(Inop(nloop)) →
    ) + stmt("Sloop(sbody)"),
    body + "rtlgen_tr_stmt(c, map, sbody, ns, nd, CONS(nd, nexits), ngoto, nret, rret) → " +
      stmt("Sblock(sbody)"),
    ctx + "∀ n : Num, " + flow + "list_nth_z(nexits, int_of_num(n)) == SOME(ns) → " + stmt("Sexit(n)"),
    ctx + "∀ a : Cminorsel_exitexpr, " + flow + "rtlgen_tr_exitexpr(c, map, a, ns, nexits) → " +
      stmt("Sswitch(a)"),
    ctx + "∀ nret : Positive, ∀ nd : Positive, " + exits + "∀ rret : Option[Positive], " +
      "rtlgen_tr_stmt(c, map, CminorSel_Sreturn(NONE), nret, nd, " + after,
    ctx + "∀ a : Cminorsel_expr, " + nodes + exits + (
      #|∀ nret : Positive, ∀ rret : Positive, rtlgen_tr_expr(c, map, NIL, a, ns, nret, rret, NONE) →
      #|rtlgen_tr_stmt(c, map, CminorSel_Sreturn(SOME(a)), ns, nd, nexits, ngoto, nret, SOME(rret))
    ),
    label + "∀ s : Cminorsel_stmt, " + flow + (
      #|∀ n : Positive, ptree_get(lbl, ngoto) == SOME(n) && ptree_get(n, c) == SOME(Inop(ns)) &&
      $|rtlgen_tr_stmt(c, map, s, ns, nd, \{after} →
    ) + stmt("Slabel(lbl, s)"),
    label + flow + "ptree_get(lbl, ngoto) == SOME(ns) → " + stmt("Sgoto(lbl)"),
  ])
}

///|
// Each constructor remains valid as the code grows. Retain the
// original code in the induction predicate to use the same extension
// for every nested statement, expression and instruction.
fn prove_rtlgen_stmt_incr() -> Unit raise {
  let states = "∀ s1 : Rtlgen_state, ∀ s2 : Rtlgen_state, rtlgen_state_incr(s1, s2) → "
  let args = (
    #|∀ map : Rtlgen_mapping, ∀ s : Cminorsel_stmt, ∀ ns : Positive, ∀ nd : Positive,
    #|∀ nexits : List[Positive], ∀ ngoto : Ptree_tree[Positive], ∀ nret : Positive, ∀ rret : Option[Positive],
  )
  let at = (c : String) => "rtlgen_tr_stmt(\{c}, map, s, ns, nd, nexits, ngoto, nret, rret)"
  let old = "rtlgen_st_code(s1)"
  let next = at("rtlgen_st_code(s2)")
  let instructions = thm("rtlgen_instr_at_incr")
  let expr = thm("rtlgen_tr_expr_incr")
  let list = thm("rtlgen_tr_exprlist_incr")
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let rules = @bool.conjuncts_rule(thm("rtlgen_tr_stmt_rules")).to_array()
  let steps = rules.mapi(fn(i, rule) raise {
    if i == 0 || i == 14 {
      return seq([gens, @tactics.disch_tac, @tactics.match_accept_tac(rule)])
    }
    let keep = match i {
      1 | 15 => [expr]
      2 | 3 | 5 => [expr, list, instructions]
      4 | 6 | 7 => [list, instructions]
      9 => [thm("rtlgen_tr_condition_incr")]
      10 | 16 => [instructions]
      13 => [thm("rtlgen_tr_exitexpr_incr")]
      _ => []
    }
    stage("tr_stmt rule \{i}", seq([
      gens, @tactics.disch_tac, @tactics.disch_tac, subst_vars(), op_meson([rule] + keep),
    ]))
  })
  let induction = @tactics.prove(@common.tm(states +
    "(∀ c : Ptree_tree[Rtl_instruction], \{args}\{at("c")} → c == \{old} → \{next})"), seq([
    gens, @tactics.disch_tac, @tactics.match_mp_tac(thm("rtlgen_tr_stmt_induct")),
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List(steps)),
  ]))
  lemma("rtlgen_tr_stmt_incr", states + "(\{args}\{at(old)} → \{next})", seq([
    gens, @tactics.disch_then(inc => seq([
      gens, @tactics.disch_then(h => @tactics.accept_tac(@bool.mp(
        @drule.match_mp(@drule.match_mp(induction)(inc))(h),
        @kernel.refl(@common.tm("rtlgen_st_code((s1 : Rtlgen_state))")),
      ))),
    ])),
  ]))
}
