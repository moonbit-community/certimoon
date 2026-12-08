// CompCert's cfrontend/Clight.v (v3.18), expression evaluation.
// See clight.mbt for the license and porting notes. HOL's joint
// induction theorem is eval_expr_lvalue_ind. Its separate conclusions
// also give the two Coq minimality schemes eval_expr_ind2 and
// eval_lvalue_ind2.

///|
fn define_clight_eval() -> Unit raise {
  let env = "Clight_genv, Clight_env, Clight_temp_env, Mem"
  let args = "∀ ge : Clight_genv, ∀ e : Clight_env, ∀ le : Clight_temp_env, ∀ m : Mem"
  let eval_type = "(\{env}, Clight_expr, Val) -> Bool"
  let lvalue_type = "(\{env}, Clight_expr, Positive, Word[64], Ctypes_bitfield) -> Bool"
  let cenv = "clight_genv_cenv(ge)"
  // eval_Econst_int, eval_Econst_float, eval_Econst_single, eval_Econst_long
  let eval_rules = [
    ("int", "Word[32]", "Vint"), ("float", "Word[64]", "Vfloat"),
    ("single", "Word[32]", "Vsingle"), ("long", "Word[64]", "Vlong"),
  ].map(row =>
    "\{args}, ∀ n : \{row.1}, ∀ ty : Ctypes_type, clight_eval_expr(ge, e, le, m, Clight_Econst_\{row.0}(n, ty), \{row.2}(n))"
  ) + [
    // eval_Etempvar
    (
      $|\{args}, ∀ id : Positive, ∀ ty : Ctypes_type, ∀ v : Val,
      $|ptree_get(id, le) == SOME(v) →
      $|clight_eval_expr(ge, e, le, m, Clight_Etempvar(id, ty), v)
    ),
    // eval_Eaddrof
    (
      $|\{args}, ∀ a : Clight_expr, ∀ ty : Ctypes_type, ∀ loc : Positive, ∀ ofs : Word[64],
      $|clight_eval_lvalue(ge, e, le, m, a, loc, ofs, Ctypes_Full) →
      $|clight_eval_expr(ge, e, le, m, Clight_Eaddrof(a, ty), Vptr(loc, ofs))
    ),
    // eval_Eunop
    (
      $|\{args}, ∀ op : Cop_unary_operation, ∀ a : Clight_expr, ∀ ty : Ctypes_type, ∀ v1 : Val, ∀ v : Val,
      $|clight_eval_expr(ge, e, le, m, a, v1) &&
      $|cop_sem_unary_operation(op, v1, clight_typeof(a), m) == SOME(v) →
      $|clight_eval_expr(ge, e, le, m, Clight_Eunop(op, a, ty), v)
    ),
    // eval_Ebinop
    (
      $|\{args}, ∀ op : Cop_binary_operation, ∀ a1 : Clight_expr, ∀ a2 : Clight_expr,
      $|∀ ty : Ctypes_type, ∀ v1 : Val, ∀ v2 : Val, ∀ v : Val,
      $|clight_eval_expr(ge, e, le, m, a1, v1) && clight_eval_expr(ge, e, le, m, a2, v2) &&
      $|cop_sem_binary_operation(\{cenv}, op, v1, clight_typeof(a1), v2, clight_typeof(a2), m) == SOME(v) →
      $|clight_eval_expr(ge, e, le, m, Clight_Ebinop(op, a1, a2, ty), v)
    ),
    // eval_Ecast
    (
      $|\{args}, ∀ a : Clight_expr, ∀ ty : Ctypes_type, ∀ v1 : Val, ∀ v : Val,
      $|clight_eval_expr(ge, e, le, m, a, v1) && cop_sem_cast(v1, clight_typeof(a), ty, m) == SOME(v) →
      $|clight_eval_expr(ge, e, le, m, Clight_Ecast(a, ty), v)
    ),
  ] + [
    // eval_Esizeof, eval_Ealignof
    "sizeof", "alignof",
  ].map(op =>
    "\{args}, ∀ ty1 : Ctypes_type, ∀ ty : Ctypes_type, clight_eval_expr(ge, e, le, m, Clight_E\{op}(ty1, ty), vptrofs(integers_repr(ctypes_\{op}(\{cenv}, ty1))))"
  ) + [
    // eval_Elvalue
    (
      $|\{args}, ∀ a : Clight_expr, ∀ loc : Positive, ∀ ofs : Word[64], ∀ bf : Ctypes_bitfield, ∀ v : Val,
      $|clight_eval_lvalue(ge, e, le, m, a, loc, ofs, bf) && clight_deref_loc(clight_typeof(a), m, loc, ofs, bf, v) →
      $|clight_eval_expr(ge, e, le, m, a, v)
    ),
  ]
  let lvalue_rules = [
    // eval_Evar_local
    (
      $|\{args}, ∀ id : Positive, ∀ l : Positive, ∀ ty : Ctypes_type,
      $|ptree_get(id, e) == SOME((l, ty)) →
      $|clight_eval_lvalue(ge, e, le, m, Clight_Evar(id, ty), l, integers_zero, Ctypes_Full)
    ),
    // eval_Evar_global
    (
      $|\{args}, ∀ id : Positive, ∀ l : Positive, ∀ ty : Ctypes_type,
      $|ptree_get(id, e) == NONE && genv_find_symbol(clight_genv_genv(ge), id) == SOME(l) →
      $|clight_eval_lvalue(ge, e, le, m, Clight_Evar(id, ty), l, integers_zero, Ctypes_Full)
    ),
    // eval_Ederef
    (
      $|\{args}, ∀ a : Clight_expr, ∀ ty : Ctypes_type, ∀ l : Positive, ∀ ofs : Word[64],
      $|clight_eval_expr(ge, e, le, m, a, Vptr(l, ofs)) →
      $|clight_eval_lvalue(ge, e, le, m, Clight_Ederef(a, ty), l, ofs, Ctypes_Full)
    ),
    // eval_Efield_struct, eval_Efield_union
  ] + [("Tstruct", "field_offset"), ("Tunion", "union_field_offset")].map(field => (
    $|\{args}, ∀ a : Clight_expr, ∀ i : Positive, ∀ ty : Ctypes_type, ∀ l : Positive, ∀ ofs : Word[64],
    $|∀ id : Positive, ∀ co : Ctypes_composite, ∀ att : Ctypes_attr, ∀ delta : Int, ∀ bf : Ctypes_bitfield,
    $|clight_eval_expr(ge, e, le, m, a, Vptr(l, ofs)) && clight_typeof(a) == Ctypes_\{field.0}(id, att) &&
    $|ptree_get(id, \{cenv}) == SOME(co) && ctypes_\{field.1}(\{cenv}, i, ctypes_co_members(co)) == OK((delta, bf)) →
    $|clight_eval_lvalue(ge, e, le, m, Clight_Efield(a, i, ty), l, integers_add(ofs, integers_repr(delta)), bf)
  ))
  let (rules, induct, cases) = @ind_defs.new_inductive_definition(
    csem_relation_spec([("clight_eval_expr", eval_type), ("clight_eval_lvalue", lvalue_type)], eval_rules + lvalue_rules),
  )
  let clauses = @bool.conjuncts_rule(rules).to_array()
  record("clight_eval_expr_rules", csem_conjoin(clauses[:eval_rules.length()]), "relation")
  record("clight_eval_lvalue_rules", csem_conjoin(clauses[eval_rules.length():]), "relation")
  record("clight_eval_expr_lvalue_ind", induct, "relation", listed=false)
  let induction_body = @bool.spec_all(induct)
  let (expr_ind, lvalue_ind) = @bool.conj_pair(@bool.undisch(induction_body))
  record("clight_eval_expr_ind2", @bool.gen_all(@bool.disch_all(expr_ind)), "relation", listed=false)
  record("clight_eval_lvalue_ind2", @bool.gen_all(@bool.disch_all(lvalue_ind)), "relation", listed=false)
  let (expr_cases, lvalue_cases) = @bool.conj_pair(cases)
  record("clight_eval_expr_cases", expr_cases, "relation", listed=false)
  record("clight_eval_lvalue_cases", lvalue_cases, "relation", listed=false)

  csem_relation("clight_eval_exprlist", "(\{env}, List[Clight_expr], List[Ctypes_type], List[Val]) -> Bool", [
    // eval_Enil
    "\{args}, clight_eval_exprlist(ge, e, le, m, NIL, NIL, NIL)",
    // eval_Econs
    (
      $|\{args}, ∀ a : Clight_expr, ∀ bl : List[Clight_expr], ∀ ty : Ctypes_type, ∀ tyl : List[Ctypes_type],
      $|∀ v1 : Val, ∀ v2 : Val, ∀ vl : List[Val],
      $|clight_eval_expr(ge, e, le, m, a, v1) && cop_sem_cast(v1, clight_typeof(a), ty, m) == SOME(v2) &&
      $|clight_eval_exprlist(ge, e, le, m, bl, tyl, vl) →
      $|clight_eval_exprlist(ge, e, le, m, CONS(a, bl), CONS(ty, tyl), CONS(v2, vl))
    ),
  ])
}
