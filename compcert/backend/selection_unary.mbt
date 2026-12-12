// Selection.v, sel_unop, and Selectionproof.v, eval_sel_unop and
// eval_unop_lessdef. See selection.mbt for the license.

///|
/// The order follows Cminor.unary_operation. The same order selects the
/// individual evaluation theorem for each case of the preservation proof.
let selection_unops : Array[String] = [
  "cast8unsigned", "cast8signed", "cast16unsigned", "cast16signed", "negint", "notint",
  "negf", "absf", "negfs", "absfs", "singleoffloat", "floatofsingle",
  "intoffloat", "intuoffloat", "floatofint", "floatofintu", "intofsingle", "intuofsingle",
  "singleofint", "singleofintu", "negl", "notl", "intoflong", "longofint", "longofintu",
  "longoffloat", "longuoffloat", "floatoflong", "floatoflongu",
  "longofsingle", "longuofsingle", "singleoflong", "singleoflongu",
]

///|
fn selection_unop_prefix(name : String) -> String {
  if name == "notl" || selectlong_conversions.contains(name) { "selectlong_" } else { selectop_prefix(name) }
}

///|
fn define_selection_unary() -> Unit raise {
  let equations = selection_unops.map(name =>
    "selection_sel_unop(Cminor_O\{name}, a) == \{selection_unop_prefix(name)}\{name}(a)")
  def("selection_sel_unop", equations.join(" && "))
}

///|
fn prove_selection_unary() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ops = cases_on("op", "Cminor_unary_operation", "cminor_unary_operation")
  let some = @ind_types.injectivity("option")
  let eval = thm("cminor_eval_unop")
  let expand = @simp.rewrite_rule(@list.List([thm("selectop_unary_constructor_sound")]))
  let proofs = selection_unops.map(name => {
    let rule = expand(thm(selection_unop_prefix(name) + "eval_" + name))
    seq([
      rw([eval, thm("selection_sel_unop"), thm("selectop_negint_sub"), some]),
      @tactics.disch_tac, @tactics.disch_tac, subst_vars(), op_meson([rule]),
    ])
  })
  lemma("selection_eval_sel_unop", cminorsel_eval_context + (
    #|∀ op : Cminor_unary_operation, ∀ a : Cminorsel_expr, ∀ x : Val, ∀ v : Val,
    #|cminorsel_eval_expr(ge, sp, e, m, le, a, x) → cminor_eval_unop(op, x) == SOME(v) →
    #|  (∃ v' : Val, cminorsel_eval_expr(ge, sp, e, m, le, selection_sel_unop(op, a), v') && val_lessdef(v, v'))
  ), seq([gens, @tactics.thenl(ops, @list.List(proofs))]))
  let values = selection_unops.map(name => thm(match name {
    "cast8unsigned" | "cast16unsigned" => "val_zero_ext"
    "cast8signed" | "cast16signed" => "val_sign_ext"
    "intoflong" => "val_loword"
    _ => "val_" + name
  }))
  let less = thm("val_lessdef_iff")
  lemma("selection_eval_unop_lessdef", (
    #|∀ op : Cminor_unary_operation, ∀ x : Val, ∀ y : Val, ∀ v : Val,
    #|cminor_eval_unop(op, x) == SOME(v) → val_lessdef(x, y) →
    #|  (∃ w : Val, cminor_eval_unop(op, y) == SOME(w) && val_lessdef(v, w))
  ), seq([
    gens, @tactics.disch_tac, rw([less]),
    @tactics.disch_then(@tactics.disj_cases_then2(
      h => seq([@tactics.subst1_tac(@equal.sym(h)), @tactics.exists_tac(@common.tm("(v : Val)")),
        @simp.asm_rewrite_tac(@list.List([]))]),
      h => seq([
        @tactics.subst_all_tac(h), @tactics.pop_assum(p => @tactics.mp_tac(p)), ops,
        rw([eval, some, @ind_types.distinctness("option")] + values),
        @tactics.disch_tac, subst_vars(), op_meson([]),
      ]),
    )),
  ]))
}
