// SelectLong.vp and SelectLongproof.v. See selectlong.mbt for the license.
// The native RV64 operations do not call SplitLong helpers.

///|
let selectlong_conversions : Array[String] = [
  "longoffloat", "longuoffloat", "floatoflong", "floatoflongu",
  "longofsingle", "longuofsingle", "singleoflong", "singleoflongu",
]

///|
let selectlong_division : Array[(String, String)] = [
  ("divls", "Odivl"), ("modls", "Omodl"), ("divlu", "Odivlu"), ("modlu", "Omodlu"),
]

///|
fn define_selectlong_direct() -> Unit raise {
  for name in selectlong_conversions {
    def("selectlong_" + name, (
      $|∀ a : Cminorsel_expr, selectlong_\{name}(a) == CminorSel_Eop(O\{name}, CminorSel_Econs(a, CminorSel_Enil))
    ))
  }
  for (name, op) in selectlong_division {
    def("selectlong_" + name + "_base", (
      $|∀ a : Cminorsel_expr, ∀ b : Cminorsel_expr, selectlong_\{name}_base(a, b) ==
      $|  CminorSel_Eop(\{op}, CminorSel_Econs(a, CminorSel_Econs(b, CminorSel_Enil)))
    ))
  }
  for name in ["mullhs", "mullhu"] {
    def("selectlong_" + name, (
      $|∀ a : Cminorsel_expr, ∀ n : Word[64], selectlong_\{name}(a, n) ==
      $|  CminorSel_Eop(O\{name}, CminorSel_Econs(a, CminorSel_Econs(selectlong_longconst(n), CminorSel_Enil)))
    ))
  }
}

///|
fn prove_selectlong_direct() -> Unit raise {
  let ctx = cminorsel_eval_context
  let eval = selectop_eval
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  for name in selectlong_conversions {
    let op = "selectlong_" + name
    lemma("selectlong_eval_" + name, ctx + (
      $|∀ a : Cminorsel_expr, ∀ x : Val, ∀ y : Val, \{eval}a, x) → val_\{name}(x) == SOME(y) →
      $|  (∃ v : Val, \{eval}\{op}(a), v) && val_lessdef(y, v))
    ), seq([rw([thm(op)]), strip, selectop_eop("(y : Val)", "[(x : Val)]", [])]))
  }
  for (name, _) in selectlong_division {
    let op = "selectlong_" + name + "_base"
    lemma("selectlong_eval_" + name + "_base", ctx + (
      #|∀ a : Cminorsel_expr, ∀ b : Cminorsel_expr, ∀ x : Val, ∀ y : Val, ∀ z : Val,
      $|\{eval}a, x) → \{eval}b, y) → val_\{name}(x, y) == SOME(z) →
      $|  (∃ v : Val, \{eval}\{op}(a, b), v) && val_lessdef(z, v))
    ), seq([rw([thm(op)]), strip, selectop_eop("(z : Val)", "[(x : Val), (y : Val)]", [])]))
  }
  for name in ["mullhs", "mullhu"] {
    lemma("selectlong_eval_" + name, selectop_ctx + (
      $|∀ n : Word[64], selectop_unary_constructor_sound(ge, sp, e, m,
      $|  (a : Cminorsel_expr) => selectlong_\{name}(a, n), (x : Val) => val_\{name}(x, Vlong(n)))
    ), seq([
      rw([thm("selectop_unary_constructor_sound"), thm("selectlong_" + name)]),
      strip, selectop_exact(), rw([thm("selectlong_longconst")] + selectop_eval_rules()), op_meson([]),
    ]))
  }
}
