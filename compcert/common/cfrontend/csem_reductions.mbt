// CompCert's cfrontend/Csem.v (v3.18), head reductions and evaluation
// contexts. See csem.mbt for the license and porting notes.

///|
fn define_csem_lred() -> Unit raise {
  let args = "∀ ge : Csem_genv, ∀ e : Csem_env"
  csem_relation("csem_lred", "(Csem_genv, Csem_env, Csyntax_expr, Mem, Csyntax_expr, Mem) -> Bool", [
    // red_var_local
    (
      $|\{args}, ∀ x : Positive, ∀ ty : Ctypes_type, ∀ m : Mem, ∀ b : Positive,
      $|ptree_get(x, e) == SOME((b, ty)) →
      $|csem_lred(ge, e, Csyntax_Evar(x, ty), m, Csyntax_Eloc(b, integers_zero, Ctypes_Full, ty), m)
    ),
    // red_var_global
    (
      $|\{args}, ∀ x : Positive, ∀ ty : Ctypes_type, ∀ m : Mem, ∀ b : Positive,
      $|ptree_get(x, e) == NONE && genv_find_symbol(csem_genv_genv(ge), x) == SOME(b) →
      $|csem_lred(ge, e, Csyntax_Evar(x, ty), m, Csyntax_Eloc(b, integers_zero, Ctypes_Full, ty), m)
    ),
    // red_deref
    (
      $|\{args}, ∀ b : Positive, ∀ ofs : Word[64], ∀ ty1 : Ctypes_type, ∀ ty : Ctypes_type, ∀ m : Mem,
      $|csem_lred(ge, e, Csyntax_Ederef(Csyntax_Eval(Vptr(b, ofs), ty1), ty), m,
      $|  Csyntax_Eloc(b, ofs, Ctypes_Full, ty), m)
    ),
    // red_field_struct, red_field_union
  ] + [("Tstruct", "field_offset"), ("Tunion", "union_field_offset")].map(field => (
    $|\{args}, ∀ b : Positive, ∀ ofs : Word[64], ∀ id : Positive, ∀ co : Ctypes_composite,
    $|∀ a : Ctypes_attr, ∀ f : Positive, ∀ ty : Ctypes_type, ∀ m : Mem, ∀ delta : Int, ∀ bf : Ctypes_bitfield,
    $|ptree_get(id, csem_genv_cenv(ge)) == SOME(co) &&
    $|ctypes_\{field.1}(csem_genv_cenv(ge), f, ctypes_co_members(co)) == OK((delta, bf)) →
    $|csem_lred(ge, e, Csyntax_Efield(Csyntax_Eval(Vptr(b, ofs), Ctypes_\{field.0}(id, a)), f, ty), m,
    $|  Csyntax_Eloc(b, integers_add(ofs, integers_repr(delta)), bf, ty), m)
  )))
}

///|
fn define_csem_rred() -> Unit raise {
  let cenv = "csem_genv_cenv(ge)"
  csem_relation("csem_rred", "(Csem_genv, Csyntax_expr, Mem, List[Event], Csyntax_expr, Mem) -> Bool", [
    // red_rvalof
    (
      #|∀ ge : Csem_genv, ∀ b : Positive, ∀ ofs : Word[64], ∀ bf : Ctypes_bitfield, ∀ ty : Ctypes_type,
      #|∀ m : Mem, ∀ t : List[Event], ∀ v : Val,
      #|csem_deref_loc(ge, ty, m, b, ofs, bf, t, v) →
      #|csem_rred(ge, Csyntax_Evalof(Csyntax_Eloc(b, ofs, bf, ty), ty), m, t, Csyntax_Eval(v, ty), m)
    ),
    // red_addrof
    (
      #|∀ ge : Csem_genv, ∀ b : Positive, ∀ ofs : Word[64], ∀ ty1 : Ctypes_type, ∀ ty : Ctypes_type, ∀ m : Mem,
      #|csem_rred(ge, Csyntax_Eaddrof(Csyntax_Eloc(b, ofs, Ctypes_Full, ty1), ty), m,
      #|  NIL, Csyntax_Eval(Vptr(b, ofs), ty), m)
    ),
    // red_unop
    (
      #|∀ ge : Csem_genv, ∀ op : Cop_unary_operation, ∀ v1 : Val, ∀ ty1 : Ctypes_type, ∀ ty : Ctypes_type,
      #|∀ m : Mem, ∀ v : Val, cop_sem_unary_operation(op, v1, ty1, m) == SOME(v) →
      #|csem_rred(ge, Csyntax_Eunop(op, Csyntax_Eval(v1, ty1), ty), m, NIL, Csyntax_Eval(v, ty), m)
    ),
    // red_binop
    (
      $|∀ ge : Csem_genv, ∀ op : Cop_binary_operation, ∀ v1 : Val, ∀ ty1 : Ctypes_type,
      $|∀ v2 : Val, ∀ ty2 : Ctypes_type, ∀ ty : Ctypes_type, ∀ m : Mem, ∀ v : Val,
      $|cop_sem_binary_operation(\{cenv}, op, v1, ty1, v2, ty2, m) == SOME(v) →
      $|csem_rred(ge, Csyntax_Ebinop(op, Csyntax_Eval(v1, ty1), Csyntax_Eval(v2, ty2), ty), m,
      $|  NIL, Csyntax_Eval(v, ty), m)
    ),
    // red_cast
    (
      #|∀ ge : Csem_genv, ∀ ty : Ctypes_type, ∀ v1 : Val, ∀ ty1 : Ctypes_type, ∀ m : Mem, ∀ v : Val,
      #|cop_sem_cast(v1, ty1, ty, m) == SOME(v) →
      #|csem_rred(ge, Csyntax_Ecast(Csyntax_Eval(v1, ty1), ty), m, NIL, Csyntax_Eval(v, ty), m)
    ),
  ] + [
    // red_seqand_true, red_seqand_false, red_seqor_true, red_seqor_false
    ("Eseqand", "T", "Csyntax_Eparen(r2, ctypes_type_bool, ty)"),
    ("Eseqand", "F", "Csyntax_Eval(Vint(integers_zero), ty)"),
    ("Eseqor", "T", "Csyntax_Eval(Vint(integers_one), ty)"),
    ("Eseqor", "F", "Csyntax_Eparen(r2, ctypes_type_bool, ty)"),
  ].map(rule => (
    $|∀ ge : Csem_genv, ∀ v1 : Val, ∀ ty1 : Ctypes_type, ∀ r2 : Csyntax_expr,
    $|∀ ty : Ctypes_type, ∀ m : Mem, cop_bool_val(v1, ty1, m) == SOME(\{rule.1}) →
    $|csem_rred(ge, Csyntax_\{rule.0}(Csyntax_Eval(v1, ty1), r2, ty), m, NIL, \{rule.2}, m)
  )) + [
    // red_condition
    (
      #|∀ ge : Csem_genv, ∀ v1 : Val, ∀ ty1 : Ctypes_type, ∀ r1 : Csyntax_expr, ∀ r2 : Csyntax_expr,
      #|∀ ty : Ctypes_type, ∀ b : Bool, ∀ m : Mem, cop_bool_val(v1, ty1, m) == SOME(b) →
      #|csem_rred(ge, Csyntax_Econdition(Csyntax_Eval(v1, ty1), r1, r2, ty), m,
      #|  NIL, Csyntax_Eparen(if b { r1 } else { r2 }, ty, ty), m)
    ),
    // red_sizeof
    (
      $|∀ ge : Csem_genv, ∀ ty1 : Ctypes_type, ∀ ty : Ctypes_type, ∀ m : Mem,
      $|csem_rred(ge, Csyntax_Esizeof(ty1, ty), m,
      $|  NIL, Csyntax_Eval(vptrofs(integers_repr(ctypes_sizeof(\{cenv}, ty1))), ty), m)
    ),
    // red_alignof
    (
      $|∀ ge : Csem_genv, ∀ ty1 : Ctypes_type, ∀ ty : Ctypes_type, ∀ m : Mem,
      $|csem_rred(ge, Csyntax_Ealignof(ty1, ty), m,
      $|  NIL, Csyntax_Eval(vptrofs(integers_repr(ctypes_alignof(\{cenv}, ty1))), ty), m)
    ),
    // red_assign
    (
      #|∀ ge : Csem_genv, ∀ b : Positive, ∀ ofs : Word[64], ∀ ty1 : Ctypes_type, ∀ bf : Ctypes_bitfield,
      #|∀ v2 : Val, ∀ ty2 : Ctypes_type, ∀ m : Mem, ∀ v : Val, ∀ t : List[Event], ∀ m' : Mem, ∀ v' : Val,
      #|cop_sem_cast(v2, ty2, ty1, m) == SOME(v) && csem_assign_loc(ge, ty1, m, b, ofs, bf, v, t, m', v') →
      #|csem_rred(ge, Csyntax_Eassign(Csyntax_Eloc(b, ofs, bf, ty1), Csyntax_Eval(v2, ty2), ty1), m,
      #|  t, Csyntax_Eval(v', ty1), m')
    ),
    // red_assignop
    (
      #|∀ ge : Csem_genv, ∀ op : Cop_binary_operation, ∀ b : Positive, ∀ ofs : Word[64],
      #|∀ ty1 : Ctypes_type, ∀ bf : Ctypes_bitfield, ∀ v2 : Val, ∀ ty2 : Ctypes_type, ∀ tyres : Ctypes_type,
      #|∀ m : Mem, ∀ t : List[Event], ∀ v1 : Val, csem_deref_loc(ge, ty1, m, b, ofs, bf, t, v1) →
      #|csem_rred(ge, Csyntax_Eassignop(op, Csyntax_Eloc(b, ofs, bf, ty1), Csyntax_Eval(v2, ty2), tyres, ty1), m,
      #|  t, Csyntax_Eassign(Csyntax_Eloc(b, ofs, bf, ty1),
      #|    Csyntax_Ebinop(op, Csyntax_Eval(v1, ty1), Csyntax_Eval(v2, ty2), tyres), ty1), m)
    ),
    // red_postincr
    (
      #|∀ ge : Csem_genv, ∀ id : Cop_incr_or_decr, ∀ b : Positive, ∀ ofs : Word[64], ∀ ty : Ctypes_type,
      #|∀ bf : Ctypes_bitfield, ∀ m : Mem, ∀ t : List[Event], ∀ v1 : Val, ∀ op : Cop_binary_operation,
      #|csem_deref_loc(ge, ty, m, b, ofs, bf, t, v1) && op == (match id { Cop_Incr => Cop_Oadd; Cop_Decr => Cop_Osub }) →
      #|csem_rred(ge, Csyntax_Epostincr(id, Csyntax_Eloc(b, ofs, bf, ty), ty), m,
      #|  t, Csyntax_Ecomma(Csyntax_Eassign(Csyntax_Eloc(b, ofs, bf, ty),
      #|    Csyntax_Ebinop(op, Csyntax_Eval(v1, ty), Csyntax_Eval(Vint(integers_one), ctypes_type_int32s),
      #|      cop_incrdecr_type(ty)), ty), Csyntax_Eval(v1, ty), ty), m)
    ),
    // red_comma
    (
      #|∀ ge : Csem_genv, ∀ v : Val, ∀ ty1 : Ctypes_type, ∀ r2 : Csyntax_expr, ∀ ty : Ctypes_type, ∀ m : Mem,
      #|csyntax_typeof(r2) == ty →
      #|csem_rred(ge, Csyntax_Ecomma(Csyntax_Eval(v, ty1), r2, ty), m, NIL, r2, m)
    ),
    // red_paren
    (
      #|∀ ge : Csem_genv, ∀ v1 : Val, ∀ ty1 : Ctypes_type, ∀ ty2 : Ctypes_type, ∀ ty : Ctypes_type,
      #|∀ m : Mem, ∀ v : Val, cop_sem_cast(v1, ty1, ty2, m) == SOME(v) →
      #|csem_rred(ge, Csyntax_Eparen(Csyntax_Eval(v1, ty1), ty2, ty), m, NIL, Csyntax_Eval(v, ty), m)
    ),
    // red_builtin
    (
      #|∀ ge : Csem_genv, ∀ ef : External_function, ∀ tyargs : List[Ctypes_type], ∀ el : Csyntax_exprlist,
      #|∀ ty : Ctypes_type, ∀ m : Mem, ∀ vargs : List[Val], ∀ t : List[Event], ∀ vres : Val, ∀ m' : Mem,
      #|csem_cast_arguments(m, el, tyargs, vargs) &&
      #|external_call(ef, genv_to_senv(csem_genv_genv(ge)), vargs, m, t, vres, m') →
      #|csem_rred(ge, Csyntax_Ebuiltin(ef, tyargs, el, ty), m, t, Csyntax_Eval(vres, ty), m')
    ),
  ])
}

///|
fn define_csem_callred() -> Unit raise {
  csem_relation("csem_callred", "(Csem_genv, Csyntax_expr, Mem, Csyntax_fundef, List[Val], Ctypes_type) -> Bool", [
    // red_call
    (
      #|∀ ge : Csem_genv, ∀ vf : Val, ∀ tyf : Ctypes_type, ∀ m : Mem, ∀ tyargs : List[Ctypes_type],
      #|∀ tyres : Ctypes_type, ∀ cconv : Calling_convention, ∀ el : Csyntax_exprlist, ∀ ty : Ctypes_type,
      #|∀ fd : Csyntax_fundef, ∀ vargs : List[Val],
      #|genv_find_funct(csem_genv_genv(ge), vf) == SOME(fd) && csem_cast_arguments(m, el, tyargs, vargs) &&
      #|csyntax_type_of_fundef(fd) == Ctypes_Tfunction(tyargs, tyres, cconv) &&
      #|cop_classify_fun(tyf) == Cop_fun_case_f(tyargs, tyres, cconv) →
      #|csem_callred(ge, Csyntax_Ecall(Csyntax_Eval(vf, tyf), el, ty), m, fd, vargs, ty)
    ),
  ])
}

///|
fn define_csem_contexts() -> Unit raise {
  datatype("csem_kind", "enum Csem_kind { Csem_LV; Csem_RV }")
  let context_type = "(Csem_kind, Csem_kind, (Csyntax_expr) -> Csyntax_expr) -> Bool"
  let list_type = "(Csem_kind, (Csyntax_expr) -> Csyntax_exprlist) -> Bool"
  let expr_context = "∀ k : Csem_kind, ∀ C : (Csyntax_expr) -> Csyntax_expr"
  let list_context = "∀ k : Csem_kind, ∀ C : (Csyntax_expr) -> Csyntax_exprlist"
  let ordinary = [
    // Constructor, remaining quantifiers, hole kind, result kind, arguments
    // ctx_deref
    ("Ederef", "∀ ty : Ctypes_type", "RV", "LV", "C(x), ty"),
    // ctx_field
    ("Efield", "∀ f : Positive, ∀ ty : Ctypes_type", "RV", "LV", "C(x), f, ty"),
    // ctx_rvalof
    ("Evalof", "∀ ty : Ctypes_type", "LV", "RV", "C(x), ty"),
    // ctx_addrof
    ("Eaddrof", "∀ ty : Ctypes_type", "LV", "RV", "C(x), ty"),
    // ctx_unop
    ("Eunop", "∀ op : Cop_unary_operation, ∀ ty : Ctypes_type", "RV", "RV", "op, C(x), ty"),
    // ctx_binop_left
    ("Ebinop", "∀ op : Cop_binary_operation, ∀ e2 : Csyntax_expr, ∀ ty : Ctypes_type", "RV", "RV", "op, C(x), e2, ty"),
    // ctx_binop_right
    ("Ebinop", "∀ op : Cop_binary_operation, ∀ e1 : Csyntax_expr, ∀ ty : Ctypes_type", "RV", "RV", "op, e1, C(x), ty"),
    // ctx_cast
    ("Ecast", "∀ ty : Ctypes_type", "RV", "RV", "C(x), ty"),
    // ctx_seqand
    ("Eseqand", "∀ r2 : Csyntax_expr, ∀ ty : Ctypes_type", "RV", "RV", "C(x), r2, ty"),
    // ctx_seqor
    ("Eseqor", "∀ r2 : Csyntax_expr, ∀ ty : Ctypes_type", "RV", "RV", "C(x), r2, ty"),
    // ctx_condition
    ("Econdition", "∀ r2 : Csyntax_expr, ∀ r3 : Csyntax_expr, ∀ ty : Ctypes_type", "RV", "RV", "C(x), r2, r3, ty"),
    // ctx_assign_left
    ("Eassign", "∀ e2 : Csyntax_expr, ∀ ty : Ctypes_type", "LV", "RV", "C(x), e2, ty"),
    // ctx_assign_right
    ("Eassign", "∀ e1 : Csyntax_expr, ∀ ty : Ctypes_type", "RV", "RV", "e1, C(x), ty"),
    // ctx_assignop_left
    ("Eassignop", "∀ op : Cop_binary_operation, ∀ e2 : Csyntax_expr, ∀ tyres : Ctypes_type, ∀ ty : Ctypes_type", "LV", "RV", "op, C(x), e2, tyres, ty"),
    // ctx_assignop_right
    ("Eassignop", "∀ op : Cop_binary_operation, ∀ e1 : Csyntax_expr, ∀ tyres : Ctypes_type, ∀ ty : Ctypes_type", "RV", "RV", "op, e1, C(x), tyres, ty"),
    // ctx_postincr
    ("Epostincr", "∀ id : Cop_incr_or_decr, ∀ ty : Ctypes_type", "LV", "RV", "id, C(x), ty"),
    // ctx_call_left
    ("Ecall", "∀ el : Csyntax_exprlist, ∀ ty : Ctypes_type", "RV", "RV", "C(x), el, ty"),
    // ctx_comma
    ("Ecomma", "∀ e2 : Csyntax_expr, ∀ ty : Ctypes_type", "RV", "RV", "C(x), e2, ty"),
    // ctx_paren
    ("Eparen", "∀ tycast : Ctypes_type, ∀ ty : Ctypes_type", "RV", "RV", "C(x), tycast, ty"),
  ].map(rule => (
    $|\{expr_context}, \{rule.1}, csem_context(k, Csem_\{rule.2}, C) →
    $|csem_context(k, Csem_\{rule.3}, x => Csyntax_\{rule.0}(\{rule.4}))
  ))
  let contexts = [
    // ctx_top, followed by ctx_deref through ctx_call_left
    "∀ k : Csem_kind, csem_context(k, k, x => x)",
  ] + ordinary[:17].to_owned() + [
    // ctx_call_right
    (
      $|\{list_context}, ∀ e1 : Csyntax_expr, ∀ ty : Ctypes_type,
      $|csem_contextlist(k, C) → csem_context(k, Csem_RV, x => Csyntax_Ecall(e1, C(x), ty))
    ),
    // ctx_builtin
    (
      $|\{list_context}, ∀ ef : External_function, ∀ tyargs : List[Ctypes_type], ∀ ty : Ctypes_type,
      $|csem_contextlist(k, C) → csem_context(k, Csem_RV, x => Csyntax_Ebuiltin(ef, tyargs, C(x), ty))
    ),
    // ctx_comma, ctx_paren
  ] + ordinary[17:].to_owned()
  let lists = [
    // ctx_list_head
    (
      $|\{expr_context}, ∀ el : Csyntax_exprlist,
      $|csem_context(k, Csem_RV, C) → csem_contextlist(k, x => Csyntax_Econs(C(x), el))
    ),
    // ctx_list_tail
    (
      $|\{list_context}, ∀ e1 : Csyntax_expr,
      $|csem_contextlist(k, C) → csem_contextlist(k, x => Csyntax_Econs(e1, C(x)))
    ),
  ]
  let (rules, induct, cases) = @ind_defs.new_inductive_definition(
    csem_relation_spec([("csem_context", context_type), ("csem_contextlist", list_type)], contexts + lists),
  )
  let clauses = @bool.conjuncts_rule(rules).to_array()
  record("csem_context_rules", csem_conjoin(clauses[:contexts.length()]), "relation")
  record("csem_contextlist_rules", csem_conjoin(clauses[contexts.length():]), "relation")
  record("csem_context_induct", induct, "relation", listed=false)
  record("csem_context_cases", cases, "relation", listed=false)
}

///|
fn define_csem_safety() -> Unit raise {
  let env = "∀ ge : Csem_genv, ∀ e : Csem_env"
  let ctx = "\{env}, ∀ to : Csem_kind, ∀ C : (Csyntax_expr) -> Csyntax_expr, ∀ a : Csyntax_expr, ∀ m : Mem"
  csem_relation("csem_imm_safe", "(Csem_genv, Csem_env, Csem_kind, Csyntax_expr, Mem) -> Bool", [
    // imm_safe_val
    "\{env}, ∀ v : Val, ∀ ty : Ctypes_type, ∀ m : Mem, csem_imm_safe(ge, e, Csem_RV, Csyntax_Eval(v, ty), m)",
    // imm_safe_loc
    (
      $|\{env}, ∀ b : Positive, ∀ ofs : Word[64], ∀ bf : Ctypes_bitfield, ∀ ty : Ctypes_type, ∀ m : Mem,
      $|csem_imm_safe(ge, e, Csem_LV, Csyntax_Eloc(b, ofs, bf, ty), m)
    ),
    // imm_safe_lred
    (
      $|\{ctx}, ∀ a' : Csyntax_expr, ∀ m' : Mem,
      $|csem_lred(ge, e, a, m, a', m') && csem_context(Csem_LV, to, C) →
      $|csem_imm_safe(ge, e, to, C(a), m)
    ),
    // imm_safe_rred
    (
      $|\{ctx}, ∀ t : List[Event], ∀ a' : Csyntax_expr, ∀ m' : Mem,
      $|csem_rred(ge, a, m, t, a', m') && csem_context(Csem_RV, to, C) →
      $|csem_imm_safe(ge, e, to, C(a), m)
    ),
    // imm_safe_callred
    (
      $|\{ctx}, ∀ fd : Csyntax_fundef, ∀ args : List[Val], ∀ ty : Ctypes_type,
      $|csem_callred(ge, a, m, fd, args, ty) && csem_context(Csem_RV, to, C) →
      $|csem_imm_safe(ge, e, to, C(a), m)
    ),
  ])
  def(
    "csem_not_stuck",
    (
      $|\{env}, ∀ a : Csyntax_expr, ∀ m : Mem, csem_not_stuck(ge, e, a, m) ==
      $|  (∀ k : Csem_kind, ∀ C : (Csyntax_expr) -> Csyntax_expr, ∀ a' : Csyntax_expr,
      $|    csem_context(k, Csem_RV, C) → a == C(a') → csem_imm_safe(ge, e, k, a', m))
    ),
  )
}

///|
fn prove_csem_selection_contexts() -> Unit raise {
  let expr_rules = @bool.conjuncts_rule(thm("csem_context_rules")).to_array()
  let list_rules = @bool.conjuncts_rule(thm("csem_contextlist_rules")).to_array()
  for i in 0..<3 {
    let quantifiers = ["∀ k : Csem_kind"] + Array::makei(3, j =>
      if i == j { "∀ C : (Csyntax_expr) -> Csyntax_expr" } else { "∀ r\{j + 1} : Csyntax_expr" })
    let arms = Array::makei(3, j => if i == j { "C(x)" } else { "r\{j + 1}" })
    lemma(
      "csem_ctx_selection_\{i + 1}",
      quantifiers.join(", ") + ", ∀ ty : Ctypes_type, csem_context(k, Csem_RV, C) → " +
      "csem_context(k, Csem_RV, x => csyntax_eselection(" + arms.join(", ") + ", ty))",
      seq([
        strip(),
        rw([thm("csyntax_eselection")]),
        @tactics.match_mp_tac(expr_rules[19]),
        @tactics.repeat_tac(@tactics.match_mp_tac(list_rules[1])),
        @tactics.match_mp_tac(list_rules[0]),
        @tactics.first_assum(th => @tactics.accept_tac(th)),
      ]),
    )
  }
}
