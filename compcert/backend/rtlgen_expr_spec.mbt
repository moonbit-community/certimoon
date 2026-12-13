// CompCert v3.18, backend/RTLgenspec.v. See rtlgen.mbt for the license.
// Graph fragments for expressions, argument lists and conditions,
// ordered as in CminorSel evaluation.

///|
let rtlgen_tr_prefix : String =
  "∀ map : Rtlgen_mapping, ∀ pr : List[Positive], "

///|
fn define_rtlgen_expr_spec() -> Unit raise {
  let context = "∀ c : Ptree_tree[Rtl_instruction], " + rtlgen_tr_prefix
  let dest = "∀ ns : Positive, ∀ nd : Positive, ∀ rd : Positive, "
  let dst = "∀ dst : Option[Positive], "
  let after = "∀ n1 : Positive, ∀ rl : List[Positive], "
  let branches = "∀ ns : Positive, ∀ ntrue : Positive, ∀ nfalse : Positive, "
  let write = "rtlgen_reg_map_ok(map, rd, dst) && !MEM(rd, pr)"
  let movement = "((rd == r && dst == NONE) || (\{write})) && rtlgen_tr_move(c, ns, r, nd, rd)"
  let expr = "rtlgen_tr_expr(c, map, pr, "
  let args = "rtlgen_tr_exprlist(c, map, pr, "
  let cond = "rtlgen_tr_condition(c, map, pr, "
  let expr_rules = [
    (
      $|\{context}∀ id : Positive, ∀ ns : Positive, ∀ nd : Positive, ∀ r : Positive, ∀ rd : Positive, \{dst}
      $|ptree_get(id, rtlgen_map_vars(map)) == SOME(r) && \{movement} →
      $|\{expr}CminorSel_Evar(id), ns, nd, rd, dst)
    ),
    (
      $|\{context}∀ op : Operation, ∀ al : Cminorsel_exprlist, \{dest}\{after}\{dst}
      $|\{args}al, ns, n1, rl) && ptree_get(n1, c) == SOME(Iop(op, rl, rd, nd)) && \{write} →
      $|\{expr}CminorSel_Eop(op, al), ns, nd, rd, dst)
    ),
    (
      $|\{context}∀ chunk : Memory_chunk, ∀ addr : Addressing, ∀ al : Cminorsel_exprlist, \{dest}\{after}\{dst}
      $|\{args}al, ns, n1, rl) && ptree_get(n1, c) == SOME(Iload(chunk, addr, rl, rd, nd)) && \{write} →
      $|\{expr}CminorSel_Eload(chunk, addr, al), ns, nd, rd, dst)
    ),
    (
      $|\{context}∀ a : Cminorsel_condexpr, ∀ ifso : Cminorsel_expr, ∀ ifnot : Cminorsel_expr,
      $|\{dest}∀ ntrue : Positive, ∀ nfalse : Positive, \{dst}
      $|\{cond}a, ns, ntrue, nfalse) && \{expr}ifso, ntrue, nd, rd, dst) &&
      $|\{expr}ifnot, nfalse, nd, rd, dst) → \{expr}CminorSel_Econdition(a, ifso, ifnot), ns, nd, rd, dst)
    ),
    (
      $|\{context}∀ b1 : Cminorsel_expr, ∀ b2 : Cminorsel_expr, \{dest}∀ n1 : Positive, ∀ r : Positive, \{dst}
      $|!rtlgen_reg_in_map(map, r) && \{expr}b1, ns, n1, r, NONE) &&
      $|rtlgen_tr_expr(c, rtlgen_add_letvar(map, r), pr, b2, n1, nd, rd, dst) →
      $|\{expr}CminorSel_Elet(b1, b2), ns, nd, rd, dst)
    ),
    (
      $|\{context}∀ n : Num, \{dest}∀ r : Positive, \{dst}
      $|list_nth_z(rtlgen_map_letvars(map), int_of_num(n)) == SOME(r) && \{movement} →
      $|\{expr}CminorSel_Eletvar(n), ns, nd, rd, dst)
    ),
    (
      $|\{context}∀ ef : External_function, ∀ al : Cminorsel_exprlist, \{dest}\{dst}\{after}
      $|\{args}al, ns, n1, rl) &&
      $|ptree_get(n1, c) == SOME(Ibuiltin(ef, MAP(BA, rl), BR(rd), nd)) && \{write} →
      $|\{expr}CminorSel_Ebuiltin(ef, al), ns, nd, rd, dst)
    ),
    (
      $|\{context}∀ id : Positive, ∀ sg : Signature, ∀ al : Cminorsel_exprlist, \{dest}\{dst}\{after}
      $|\{args}al, ns, n1, rl) && ptree_get(n1, c) == SOME(Icall(sg, INR(id), rl, rd, nd)) && \{write} →
      $|\{expr}CminorSel_Eexternal(id, sg, al), ns, nd, rd, dst)
    ),
  ]
  let list_rules = [
    "\{context}∀ n : Positive, \{args}CminorSel_Enil, n, n, NIL)",
    (
      $|\{context}∀ a1 : Cminorsel_expr, ∀ al : Cminorsel_exprlist, ∀ ns : Positive, ∀ nd : Positive,
      $|∀ r1 : Positive, ∀ rl : List[Positive], ∀ n1 : Positive,
      $|\{expr}a1, ns, n1, r1, NONE) && rtlgen_tr_exprlist(c, map, CONS(r1, pr), al, n1, nd, rl) →
      $|\{args}CminorSel_Econs(a1, al), ns, nd, CONS(r1, rl))
    ),
  ]
  let cond_rules = [
    (
      $|\{context}∀ op : Condition, ∀ bl : Cminorsel_exprlist, \{branches}\{after}
      $|\{args}bl, ns, n1, rl) && ptree_get(n1, c) == SOME(Icond(op, rl, ntrue, nfalse)) →
      $|\{cond}CminorSel_CEcond(op, bl), ns, ntrue, nfalse)
    ),
    (
      $|\{context}∀ a1 : Cminorsel_condexpr, ∀ a2 : Cminorsel_condexpr, ∀ a3 : Cminorsel_condexpr,
      $|\{branches}∀ n2 : Positive, ∀ n3 : Positive,
      $|\{cond}a1, ns, n2, n3) && \{cond}a2, n2, ntrue, nfalse) && \{cond}a3, n3, ntrue, nfalse) →
      $|\{cond}CminorSel_CEcondition(a1, a2, a3), ns, ntrue, nfalse)
    ),
    (
      $|\{context}∀ a : Cminorsel_expr, ∀ b : Cminorsel_condexpr, \{branches}∀ r : Positive, ∀ n1 : Positive,
      $|!rtlgen_reg_in_map(map, r) && \{expr}a, ns, n1, r, NONE) &&
      $|rtlgen_tr_condition(c, rtlgen_add_letvar(map, r), pr, b, n1, ntrue, nfalse) →
      $|\{cond}CminorSel_CElet(a, b), ns, ntrue, nfalse)
    ),
  ]
  let clauses = expr_rules + list_rules + cond_rules
  let (rules, induction, cases) = @ind_defs.new_inductive_definition(
    @common.tm("(" + clauses.join(") && (") + ")"),
  )
  record_cminorsel_clauses(rules, [
    ("rtlgen_tr_expr_rules", expr_rules.length()),
    ("rtlgen_tr_exprlist_rules", list_rules.length()),
    ("rtlgen_tr_condition_rules", cond_rules.length()),
  ], "relation")
  record("rtlgen_tr_expr_induct", induction, "relation")
  record("rtlgen_tr_expr_cases", cases, "relation")
}

///|
// Keep the original graph as an induction parameter. Each recursive
// fragment then uses the same extension of the compilation state.
fn prove_rtlgen_expr_incr() -> Unit raise {
  let states = "∀ s1 : Rtlgen_state, ∀ s2 : Rtlgen_state, rtlgen_state_incr(s1, s2) → "
  let src = "rtlgen_st_code(s1)"
  let tgt = "rtlgen_st_code(s2)"
  let relations = [
    ("rtlgen_tr_expr", "Cminorsel_expr", "∀ rd : Positive, ∀ dst : Option[Positive], ", "rd, dst"),
    ("rtlgen_tr_exprlist", "Cminorsel_exprlist", "∀ rl : List[Positive], ", "rl"),
    ("rtlgen_tr_condition", "Cminorsel_condexpr", "∀ nfalse : Positive, ", "nfalse"),
  ]
  let fragments = relations.map(fn(item) {
    let (name, ty, rest, args) = item
    let binders = "\{rtlgen_tr_prefix}∀ a : \{ty}, ∀ ns : Positive, ∀ nd : Positive, \{rest}"
    let at = (c : String) => "\{name}(\{c}, map, pr, a, ns, nd, \{args})"
    let here = at("c")
    let induction = "(∀ c : Ptree_tree[Rtl_instruction], \{binders}\{here} → c == \{src} → \{at(tgt)})"
    let result = "\{states}(\{binders}\{at(src)} → \{at(tgt)})"
    (induction, result)
  })
  let rules = []
  for item in relations {
    rules.append(@bool.conjuncts_rule(thm(item.0 + "_rules")).to_array())
  }
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let step = rules.mapi(fn(i, rule) raise {
    if i == 8 {
      return seq([gens, @tactics.disch_tac, @tactics.match_accept_tac(rule)])
    }
    let keep = match i {
      0 | 5 => [thm("rtlgen_tr_move_incr")]
      1 | 2 | 6 | 7 | 10 => [thm("rtlgen_instr_at_incr")]
      _ => []
    }
    seq([gens, @tactics.disch_tac, @tactics.disch_tac, subst_vars(), op_meson([rule] + keep)])
  })
  let mutual = @tactics.prove(
    @common.tm(states + "(" + fragments.map(item => item.0).join(" && ") + ")"),
    seq([
      gens, @tactics.disch_tac, @tactics.match_mp_tac(thm("rtlgen_tr_expr_induct")),
      @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List(step)),
    ]),
  )
  for i, item in relations {
    lemma(item.0 + "_incr", fragments[i].1, seq([
      gens, @tactics.disch_then(inc => {
        let part = @bool.conjuncts_rule(@drule.match_mp(mutual)(inc)).to_array()[i]
        seq([gens, @tactics.disch_then(h => @tactics.accept_tac(
          @bool.mp(@drule.match_mp(part)(h), @kernel.refl(@common.tm("rtlgen_st_code((s1 : Rtlgen_state))"))),
        ))])
      }),
    ]))
  }
}
