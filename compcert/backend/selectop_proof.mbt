// SelectOpproof.v, direct constructors and conditional selection.
// See selectop.mbt for the license.

///|
let selectop_ctx : String = "∀ ge : Cminorsel_genv, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, "

///|
let selectop_eval : String = "cminorsel_eval_expr(ge, sp, e, m, le, "

///|
fn define_selectop_sound() -> Unit raise {
  let eval = selectop_eval
  def("selectop_unary_constructor_sound", selectop_ctx + (
    #|∀ cstr : (Cminorsel_expr) -> Cminorsel_expr, ∀ sem : (Val) -> Val,
    #|selectop_unary_constructor_sound(ge, sp, e, m, cstr, sem) ==
    $|  (∀ le : Cminorsel_letenv, ∀ a : Cminorsel_expr, ∀ x : Val, \{eval}a, x) →
    $|    (∃ v : Val, \{eval}cstr(a), v) && val_lessdef(sem(x), v)))
  ))
  def("selectop_binary_constructor_sound", selectop_ctx + (
    #|∀ cstr : (Cminorsel_expr, Cminorsel_expr) -> Cminorsel_expr, ∀ sem : (Val, Val) -> Val,
    #|selectop_binary_constructor_sound(ge, sp, e, m, cstr, sem) ==
    #|  (∀ le : Cminorsel_letenv, ∀ a : Cminorsel_expr, ∀ x : Val, ∀ b : Cminorsel_expr, ∀ y : Val,
    $|    \{eval}a, x) → \{eval}b, y) →
    $|    (∃ v : Val, \{eval}cstr(a, b), v) && val_lessdef(sem(x, y), v)))
  ))
}

///|
/// Give the exact result as the lessdef witness. The expression-list
/// rule checks the order of the supplied operand evaluations.
fn selectop_eop(result : String, args : String, extra : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  let operation = @bool.conjuncts_rule(thm("cminorsel_eval_expr_rules")).to_array()[1]
  let (nil, cons) = @bool.conj_pair(thm("cminorsel_eval_exprlist_rules"))
  seq([
    @tactics.exists_tac(@common.tm(result)), rw([thm("val_lessdef_iff")]),
    @tactics.match_mp_tac(operation), @tactics.exists_tac(@common.tm(args)),
    @simp.asm_rewrite_tac(@list.List([thm("eval_operation"), thm("eval_operation_with_symbols")] + extra)),
    op_meson([nil, cons]),
  ])
}

///|
fn prove_selectop_direct() -> Unit raise {
  let eval = selectop_eval
  let ctx = cminorsel_eval_context
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let nil = "(NIL : List[Val])"
  let x = "(x : Val)"
  let y = "(y : Val)"
  let unary = "[\{x}]"
  let binary = "[\{x}, \{y}]"
  let sym = "genv_symbol_address((ge : Cminorsel_genv), id, ofs)"
  let stack = "val_offset_ptr((sp : Val), ofs)"
  lemma("selectop_eval_addrsymbol", ctx + (
    #|∀ id : Positive, ∀ ofs : Word[64],
    $|∃ v : Val, \{eval}selectop_addrsymbol(id, ofs), v) && val_lessdef(\{sym}, v)
  ), seq([rw([thm("selectop_addrsymbol")]), strip, selectop_eop(sym, nil, [])]))
  lemma("selectop_eval_addrstack", ctx + (
    $|∀ ofs : Word[64], ∃ v : Val, \{eval}selectop_addrstack(ofs), v) && val_lessdef(\{stack}, v)
  ), seq([rw([thm("selectop_addrstack")]), strip, selectop_eop(stack, nil, [])]))
  for (kind, names, inputs, values) in [
    ("unary", selectop_unary, x, unary), ("binary", selectop_binary, x + ", " + y, binary),
  ] {
    let predicate = "selectop_\{kind}_constructor_sound"
    for name in names {
      let op = "selectop_" + name
      lemma("selectop_eval_" + name, selectop_ctx + "\{predicate}(ge, sp, e, m, \{op}, val_\{name})",
        seq([rw([thm(predicate), thm(op)]), strip, selectop_eop("val_\{name}(\{inputs})", values, [])]))
    }
  }
  for (name, sem) in [("compf", "val_cmpf"), ("compfs", "val_cmpfs")] {
    let op = "selectop_" + name
    lemma("selectop_eval_" + name, selectop_ctx +
      "∀ c : Comparison, selectop_binary_constructor_sound(ge, sp, e, m, \{op}(c), \{sem}(c))",
      seq([rw([thm("selectop_binary_constructor_sound"), thm(op)]), strip,
        selectop_eop("\{sem}(c, \{x}, \{y})", binary, [thm(sem), thm("eval_condition")])]))
  }
  for name in selectop_conversions {
    let op = "selectop_" + name
    lemma("selectop_eval_" + name, ctx + (
      $|∀ a : Cminorsel_expr, ∀ x : Val, ∀ y : Val, \{eval}a, x) → val_\{name}(x) == SOME(y) →
      $|  (∃ v : Val, \{eval}\{op}(a), v) && val_lessdef(y, v))
    ), seq([rw([thm(op)]), strip, selectop_eop(y, unary, [])]))
  }
  for (name, _) in selectop_division {
    let op = "selectop_\{name}_base"
    lemma("selectop_eval_\{name}_base", ctx + (
      #|∀ a : Cminorsel_expr, ∀ b : Cminorsel_expr, ∀ x : Val, ∀ y : Val, ∀ z : Val,
      $|\{eval}a, x) → \{eval}b, y) → val_\{name}(x, y) == SOME(z) →
      $|  (∃ v : Val, \{eval}\{op}(a, b), v) && val_lessdef(z, v))
    ), seq([rw([thm(op)]), strip, selectop_eop("(z : Val)", binary, [])]))
  }
}

///|
fn prove_selectop_select() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let swap = @tactics.prove(@common.tm((
    #|∀ ob : Option[Bool], ∀ x : Val, ∀ y : Val, ∀ ty : Typ,
    #|val_select(option_map((b : Bool) => !b, ob), y, x, ty) == val_select(ob, x, y, ty)
  )), seq([
    gens, cases_on("ob", "Option[Bool]", "option"), rw([thm("val_select"), thm("option_map")]),
    @class.cond_cases_tac, @simp.asm_rewrite_tac(@list.List([])),
  ]))
  let eval = selectop_eval
  let value = "val_select(eval_condition(cond, vl, m), v1, v2, ty)"
  let ordered = selectop_eop(value, "CONS((v1 : Val), CONS(v2, vl))", [])
  let swapped = selectop_eop(value, "CONS((v2 : Val), CONS(v1, vl))", [thm("eval_negate_condition"), swap])
  lemma("selectop_eval_select", cminorsel_eval_context + (
    #|∀ ty : Typ, ∀ cond : Condition, ∀ al : Cminorsel_exprlist, ∀ vl : List[Val],
    #|∀ a1 : Cminorsel_expr, ∀ v1 : Val, ∀ a2 : Cminorsel_expr, ∀ v2 : Val,
    #|selectop_select_supported(ty) → cminorsel_eval_exprlist(ge, sp, e, m, le, al, vl) →
    $|\{eval}a1, v1) → \{eval}a2, v2) →
    $|  (∃ v : Val, \{eval}selectop_select(ty, cond, al, a1, a2), v) && val_lessdef(\{value}, v))
  ), seq([
    @tactics.repeat_tac(@tactics.strip_tac), rw([thm("selectop_select")]),
    @tactics.thenl(@class.cond_cases_tac, @list.List([swapped, ordered])),
  ]))
}
