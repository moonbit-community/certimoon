// CompCert v3.18, Selection.v and Selectionproof.v, sel_binop and
// eval_sel_binop. See selection.mbt for the license. Pass the setting
// of optim_for_size explicitly to the integer division selectors.

///|
/// The cases follow Cminor.binary_operation, as in selection_unary.mbt.
let selection_binops : Array[String] = [
  "add", "sub", "mul", "div", "divu", "mod", "modu", "and", "or", "xor", "shl", "shr", "shru",
  "addf", "subf", "mulf", "divf", "addfs", "subfs", "mulfs", "divfs",
  "addl", "subl", "mull", "divl", "divlu", "modl", "modlu", "andl", "orl", "xorl", "shll", "shrl", "shrlu",
  "cmp", "cmpu", "cmpf", "cmpfs", "cmpl", "cmplu",
]

///|
/// Return the module, smart constructor and whether it takes the size flag.
fn selection_binop(op : String) -> (String, String, Bool) {
  match op {
    "div" | "mod" | "divl" | "modl" => ("selectdiv_", op + "s", true)
    "divu" | "modu" | "divlu" | "modlu" => ("selectdiv_", op, true)
    "divf" | "divfs" => ("selectdiv_", op, false)
    "cmp" | "cmpu" | "cmpf" | "cmpfs" => ("selectop_", op.replace(old="cmp", new="comp"), false)
    "cmpl" | "cmplu" => ("selectlong_", op, false)
    "addl" | "subl" | "mull" | "andl" | "orl" | "xorl" | "shll" | "shrl" | "shrlu" => ("selectlong_", op, false)
    _ => ("selectop_", op, false)
  }
}

///|
fn define_selection_binary() -> Unit raise {
  let equations = selection_binops.map(op => {
    let (prefix, name, use_size) = selection_binop(op)
    let cmp = op.has_prefix("cmp")
    let src = if cmp { op + "(c)" } else { op }
    let arg = if use_size { "size, " } else if cmp { "c, " } else { "" }
    "selection_sel_binop(size, Cminor_O\{src}, a, b) == \{prefix}\{name}(\{arg}a, b)"
  })
  def("selection_sel_binop", equations.join(" && "))
}

///|
fn prove_selection_binary() -> Unit raise {
  let ops = cases_on("op", "Cminor_binary_operation", "cminor_binary_operation")
  let expand = @simp.rewrite_rule(@list.List([thm("selectop_binary_constructor_sound")]))
  let unfold = rw([thm("cminor_eval_binop"), thm("selection_sel_binop"), @ind_types.injectivity("option")])
  let proofs = selection_binops.map(op => {
    let (prefix, name, use_size) = selection_binop(op)
    let rule = thm(prefix + "eval_" + name)
    if use_size {
      seq([unfold, @tactics.match_accept_tac(rule)])
    } else {
      let run = if op == "cmpl" || op == "cmplu" {
        seq([selectop_exact(), op_meson([rule])])
      } else { op_meson([expand(rule)]) }
      seq([unfold, @tactics.disch_tac, @tactics.disch_tac, @tactics.disch_tac, subst_vars(), run])
    }
  })
  lemma("selection_eval_sel_binop", cminorsel_eval_context + (
    #|∀ size : Bool, ∀ op : Cminor_binary_operation, ∀ a : Cminorsel_expr, ∀ b : Cminorsel_expr,
    #|∀ x : Val, ∀ y : Val, ∀ v : Val,
    #|cminorsel_eval_expr(ge, sp, e, m, le, a, x) → cminorsel_eval_expr(ge, sp, e, m, le, b, y) →
    #|cminor_eval_binop(op, x, y, m) == SOME(v) →
    #|  (∃ v' : Val, cminorsel_eval_expr(ge, sp, e, m, le, selection_sel_binop(size, op, a, b), v') && val_lessdef(v, v'))
  ), seq([@tactics.repeat_tac(@tactics.gen_tac), @tactics.thenl(ops, @list.List(proofs))]))
}
