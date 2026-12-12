// CompCert v3.18, backend/CminorSel.v. See cminorsel.mbt for the license.
// Insert one value at a de Bruijn cutoff. The two cases of lookup tell
// us which variables must be shifted when we move under a binder.

///|
fn prove_cminorsel_insert_lenv() -> Unit raise {
  let tm = @common.tm
  let nth_suc = @tactics.prove(
    tm("∀ a : Val, ∀ le : List[Val], ∀ n : Num, list_nth_z(CONS(a, le), int_of_num(SUC(n))) == list_nth_z(le, int_of_num(n))"),
    seq([
      rw([thm("list_nth_z"), @int.thm("INT_OF_NUM_EQ"), @nums.thm("NOT_SUC")]),
      rw([@equal.gsym(@int.thm("INT_OF_NUM_SUC")), @int.arith_rule(tm("∀ x : Int, ∀ y : Int, x + y - y == x"))]),
    ]),
  )
  let head = "∀ le : List[Val], ∀ p : Num, ∀ w : Val, ∀ le' : List[Val], cminorsel_insert_lenv(le, p, w, le') → " +
    "(∀ n : Num, ∀ v : Val, list_nth_z(le, int_of_num(n)) == SOME(v) → "
  let prove_lookup = seq([
    @tactics.match_mp_tac(thm("cminorsel_insert_lenv_induct")),
    @tactics.conj_tac,
    rw([nth_suc, @arith.thm("LE_0")]),
    @tactics.repeat_tac(@tactics.gen_tac), @tactics.disch_tac,
    @tactics.gen_tac,
    @tactics.struct_cases_tac(@bool.spec(tm("(n : Num)"), @nums.thm("num_CASES"))),
    rw([nth_suc, @arith.thm("LE_SUC"), @int.arith_rule(tm("∀ p : Num, !(SUC(p) <= 0)"))]),
    rw([thm("list_nth_z")]), op_meson([]),
  ])
  lemma(
    "cminorsel_insert_lenv_lookup1",
    head + "!(p <= n) → list_nth_z(le', int_of_num(n)) == SOME(v))",
    prove_lookup,
  )
  lemma(
    "cminorsel_insert_lenv_lookup2",
    head + "p <= n → list_nth_z(le', int_of_num(SUC(n))) == SOME(v))",
    prove_lookup,
  )
}

///|
// The three evaluation relations are mutually inductive. Under Elet or
// CElet the insertion moves past the new head of the let environment.
fn prove_cminorsel_lift() -> Unit raise {
  let ctx = cminorsel_eval_context
  let lifting = (kind : String, ty : String, result : String) => {
    let eval = "cminorsel_eval_\{kind}(ge, sp, e, m, "
    "\{ctx}∀ a : \{ty}, ∀ v : \{result}, \{eval}le, a, v) → " +
      "(∀ p : Num, ∀ w : Val, ∀ le' : List[Val], cminorsel_insert_lenv(le, p, w, le') → " +
      "\{eval}le', cminorsel_lift_\{kind}(p, a), v))"
  }
  let expr = lifting("expr", "Cminorsel_expr", "Val")
  let exprlist = lifting("exprlist", "Cminorsel_exprlist", "List[Val]")
  let condexpr = lifting("condexpr", "Cminorsel_condexpr", "Bool")
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let insert = @bool.conjuncts_rule(thm("cminorsel_insert_lenv_rules")).to_array()
  let rules = (name : String) => @bool.conjuncts_rule(thm("cminorsel_eval_" + name + "_rules")).to_array()
  let ev = rules("expr")
  let args = rules("exprlist")
  let cond = rules("condexpr")
  let regular = (rule : @kernel.Thm) => seq([strip, op_meson([rule])])
  let binder = (rule : @kernel.Thm) => seq([strip, op_meson([rule, insert[1]])])
  let choice = (rule : @kernel.Thm) => seq([rw([@class.thm("COND_RAND")]), strip, op_meson([rule])])
  let variable = seq([
    strip, @class.cond_cases_tac, rw([]),
    @tactics.match_mp_tac(ev[5]),
    op_meson([thm("cminorsel_insert_lenv_lookup1"), thm("cminorsel_insert_lenv_lookup2")]),
  ])
  lemma(
    "cminorsel_eval_lift_mutual",
    "(\{expr}) && (\{exprlist}) && (\{condexpr})",
    seq([
      @tactics.match_mp_tac(thm("cminorsel_eval_expr_induct")),
      rw([thm("cminorsel_lift_expr"), thm("cminorsel_lift_exprlist"), thm("cminorsel_lift_condexpr")]),
      @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
        regular(ev[0]), regular(ev[1]), regular(ev[2]), choice(ev[3]), binder(ev[4]), variable,
        regular(ev[6]), regular(ev[7]), regular(args[0]), regular(args[1]),
        regular(cond[0]), choice(cond[1]), binder(cond[2]),
      ])),
    ]),
  )
  let mutual = @bool.conjuncts_rule(thm("cminorsel_eval_lift_mutual")).to_array()
  lemma("cminorsel_eval_lift_expr", expr, @tactics.accept_tac(mutual[0]))
  lemma(
    "cminorsel_eval_lift",
    "\{ctx}∀ a : Cminorsel_expr, ∀ v : Val, ∀ w : Val, cminorsel_eval_expr(ge, sp, e, m, le, a, v) → " +
    "cminorsel_eval_expr(ge, sp, e, m, CONS(w, le), cminorsel_lift(a), v)",
    seq([rw([thm("cminorsel_lift")]), op_meson([mutual[0], insert[0]])]),
  )
  lemma(
    "cminorsel_eval_lift_list",
    "\{ctx}∀ w : Val, ∀ al : Cminorsel_exprlist, ∀ vl : List[Val], cminorsel_eval_exprlist(ge, sp, e, m, le, al, vl) → " +
    "cminorsel_eval_exprlist(ge, sp, e, m, CONS(w, le), cminorsel_lift_list(al), vl)",
    seq([rw([thm("cminorsel_lift_list")]), op_meson([mutual[1], insert[0]])]),
  )
}
