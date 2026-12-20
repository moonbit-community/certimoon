// CompCert's backend/CminorSel.v (v3.18), lifting of let-bound variables.
// See cminorsel.mbt for the license and cminorsel_lift_proof.mbt for preservation.
// HOL's mutual datatype recursion theorem supplies the three lifting
// functions at once and also supplies the exprlist recursions.
// The cutoff comparison uses HOL's natural order.

///|
fn define_cminorsel_lifting() -> Unit raise {
  let expr = (
    #|(cminorsel_lift_expr : (Num, Cminorsel_expr) -> Cminorsel_expr)(p, CminorSel_Evar(id)) == CminorSel_Evar(id) &&
    #|cminorsel_lift_expr(p, CminorSel_Eop(op, al)) == CminorSel_Eop(op, cminorsel_lift_exprlist(p, al)) &&
    #|cminorsel_lift_expr(p, CminorSel_Eload(chunk, addr, al)) == CminorSel_Eload(chunk, addr, cminorsel_lift_exprlist(p, al)) &&
    #|cminorsel_lift_expr(p, CminorSel_Econdition(guard_expr, b, c)) ==
    #|  CminorSel_Econdition(cminorsel_lift_condexpr(p, guard_expr), cminorsel_lift_expr(p, b), cminorsel_lift_expr(p, c)) &&
    #|cminorsel_lift_expr(p, CminorSel_Elet(a, b)) ==
    #|  CminorSel_Elet(cminorsel_lift_expr(p, a), cminorsel_lift_expr(SUC(p), b)) &&
    #|cminorsel_lift_expr(p, CminorSel_Eletvar(n)) == (if p <= n { CminorSel_Eletvar(SUC(n)) } else { CminorSel_Eletvar(n) }) &&
    #|cminorsel_lift_expr(p, CminorSel_Ebuiltin(ef, al)) == CminorSel_Ebuiltin(ef, cminorsel_lift_exprlist(p, al)) &&
    #|cminorsel_lift_expr(p, CminorSel_Eexternal(id, sg, al)) == CminorSel_Eexternal(id, sg, cminorsel_lift_exprlist(p, al))
  )
  let exprlist = (
    #|(cminorsel_lift_exprlist : (Num, Cminorsel_exprlist) -> Cminorsel_exprlist)(p, CminorSel_Enil) == CminorSel_Enil &&
    #|cminorsel_lift_exprlist(p, CminorSel_Econs(a, al)) ==
    #|  CminorSel_Econs(cminorsel_lift_expr(p, a), cminorsel_lift_exprlist(p, al))
  )
  let condexpr = (
    #|(cminorsel_lift_condexpr : (Num, Cminorsel_condexpr) -> Cminorsel_condexpr)(p, CminorSel_CEcond(cond, al)) ==
    #|  CminorSel_CEcond(cond, cminorsel_lift_exprlist(p, al)) &&
    #|cminorsel_lift_condexpr(p, CminorSel_CEcondition(guard_expr, yes, no)) ==
    #|  CminorSel_CEcondition(cminorsel_lift_condexpr(p, guard_expr), cminorsel_lift_condexpr(p, yes), cminorsel_lift_condexpr(p, no)) &&
    #|cminorsel_lift_condexpr(p, CminorSel_CElet(a, body)) ==
    #|  CminorSel_CElet(cminorsel_lift_expr(p, a), cminorsel_lift_condexpr(SUC(p), body))
  )
  let recdef = @recursion.new_recursive_definition(thm("cminorsel_expr_recursion"))
  let equations = recdef(@common.tm(expr + " && " + exprlist + " && " + condexpr)) catch {
    e => raise Failure("compcert/backend: defining CminorSel lifting: " + e.to_string())
  }
  record_cminorsel_clauses(equations, [
    ("cminorsel_lift_expr", 8),
    ("cminorsel_lift_exprlist", 2),
    ("cminorsel_lift_condexpr", 3),
  ], "definition")
  def(
    "cminorsel_lift",
    "∀ a : Cminorsel_expr, cminorsel_lift(a) == cminorsel_lift_expr(0, a)",
  )
  def(
    "cminorsel_lift_list",
    "∀ al : Cminorsel_exprlist, cminorsel_lift_list(al) == cminorsel_lift_exprlist(0, al)",
  )
  relation("cminorsel_insert_lenv", "(Cminorsel_letenv, Num, Val, Cminorsel_letenv) -> Bool", [
    // insert_lenv_0
    "∀ le : Cminorsel_letenv, ∀ v : Val, cminorsel_insert_lenv(le, 0, v, CONS(v, le))",
    // insert_lenv_S
    "∀ le : Cminorsel_letenv, ∀ p : Num, ∀ w : Val, ∀ le' : Cminorsel_letenv, ∀ v : Val, cminorsel_insert_lenv(le, p, w, le') → cminorsel_insert_lenv(CONS(v, le), SUC(p), w, CONS(v, le'))",
  ])
  for (name, statement) in [
    (
      "cminorsel_length_exprlist",
      (
        #|cminorsel_length_exprlist(CminorSel_Enil) == 0 &&
        #|cminorsel_length_exprlist(CminorSel_Econs(a, al)) == SUC(cminorsel_length_exprlist(al))
      ),
    ),
    (
      "cminorsel_app_exprlist",
      (
        #|cminorsel_app_exprlist(CminorSel_Enil, bl) == bl &&
        #|cminorsel_app_exprlist(CminorSel_Econs(a, al), bl) == CminorSel_Econs(a, cminorsel_app_exprlist(al, bl))
      ),
    ),
  ] {
    let th = recdef(@common.tm(statement)) catch {
      e => raise Failure("compcert/backend: defining " + name + ": " + e.to_string())
    }
    record(name, th, "definition")
  }
}
