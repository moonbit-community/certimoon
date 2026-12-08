// CompCert's cfrontend/Cstrategy.v (v3.18), by Xavier Leroy, INRIA
// Paris-Rocquencourt. Copyright INRIA. Distributed under the LGPL
// version 2.1 or later and the INRIA Non-Commercial License Agreement.
//
// Ports STRATEGY through INVERSION_LEMMAS (lines 1–687) and semantics.
// SIMPLE_EVAL, DECOMPOSITION, estep_simulation, can_estep, step_simulation,
// progress, receptiveness and strategy_simulation wait for the strategy
// correctness port and Smallstep's backward simulations. BIGSTEP is deferred
// with the coinductive semantics.
//
// Section variables are explicit leading arguments. Csem supplies the
// syntax, states, contexts, locations, and statement transitions. The two
// Scheme commands for simple evaluation use HOL's mutual induction theorem,
// ordered with the rvalue predicate first as in the Coq Combined Scheme.
// The context schemes in INVERSION_LEMMAS use csem_context_induct.
// HOL proves the paired context lemmas as conjunctions, then projects
// their components. cstrategy_stuckstate_terminal factors out the
// two Csem inversions at the end of safe_imm_safe.
// invert_expr_prop uses the Coq match directly, including nested
// patterns and the final default arm.

///|
fn cstrategy_define_simple() -> Unit raise {
  let expr = "Csyntax_expr"
  let equations = (
    $|(cstrategy_simple : (\{expr}) -> Bool)(Csyntax_Eloc(b, ofs, bf, ty)) == T &&
    $|cstrategy_simple(Csyntax_Evar(id, ty)) == T &&
    $|cstrategy_simple(Csyntax_Ederef(r, ty)) == cstrategy_simple(r) &&
    $|cstrategy_simple(Csyntax_Efield(r, f, ty)) == cstrategy_simple(r) &&
    $|cstrategy_simple(Csyntax_Eval(v, ty)) == T &&
    $|cstrategy_simple(Csyntax_Evalof(l, ty)) ==
    $|  (cstrategy_simple(l) && !ctypes_type_is_volatile(csyntax_typeof(l))) &&
    $|cstrategy_simple(Csyntax_Eaddrof(l, ty)) == cstrategy_simple(l) &&
    $|cstrategy_simple(Csyntax_Eunop(uop, r, ty)) == cstrategy_simple(r) &&
    $|cstrategy_simple(Csyntax_Ebinop(op, r1, r2, ty)) == (cstrategy_simple(r1) && cstrategy_simple(r2)) &&
    $|cstrategy_simple(Csyntax_Ecast(r, ty)) == cstrategy_simple(r) &&
    $|cstrategy_simple(Csyntax_Eseqand(r1, r2, ty)) == F &&
    $|cstrategy_simple(Csyntax_Eseqor(r1, r2, ty)) == F &&
    $|cstrategy_simple(Csyntax_Econdition(r1, r2, r3, ty)) == F &&
    $|cstrategy_simple(Csyntax_Esizeof(ty1, ty)) == T &&
    $|cstrategy_simple(Csyntax_Ealignof(ty1, ty)) == T &&
    $|cstrategy_simple(Csyntax_Eassign(l, r, ty)) == F &&
    $|cstrategy_simple(Csyntax_Eassignop(op, l, r, tyres, ty)) == F &&
    $|cstrategy_simple(Csyntax_Epostincr(incr, l, ty)) == F &&
    $|cstrategy_simple(Csyntax_Ecomma(r1, r2, ty)) == F &&
    $|cstrategy_simple(Csyntax_Ecall(rf, rl, ty)) == F &&
    $|cstrategy_simple(Csyntax_Ebuiltin(ef, tys, rl, ty)) == F &&
    $|cstrategy_simple(Csyntax_Eparen(r, tycast, ty)) == F
  )
  let recursion = thm("csyntax_expr_recursion")
  rec_def("cstrategy_simple", recursion, equations)
  rec_def(
    "cstrategy_simplelist", recursion,
    (
      #|cstrategy_simplelist(Csyntax_Enil) == T &&
      #|cstrategy_simplelist(Csyntax_Econs(r, rl)) == (cstrategy_simple(r) && cstrategy_simplelist(rl))
    ),
  )
}

///|
fn cstrategy_define_simple_eval() -> Unit raise {
  let args = "∀ ge : Csem_genv, ∀ e : Csem_env, ∀ m : Mem"
  let common = "Csem_genv, Csem_env, Mem"
  let cenv = "csem_genv_cenv(ge)"
  let lval = "cstrategy_eval_simple_lvalue(ge, e, m, "
  let rval = "cstrategy_eval_simple_rvalue(ge, e, m, "
  let list = "cstrategy_eval_simple_list(ge, e, m, "
  let lrules = [
    // esl_loc
    (
      $|∀ b : Positive, ∀ ofs : Word[64], ∀ ty : Ctypes_type, ∀ bf : Ctypes_bitfield,
      $|\{lval}Csyntax_Eloc(b, ofs, bf, ty), b, ofs, bf)
    ),
    // esl_var_local
    (
      $|∀ x : Positive, ∀ ty : Ctypes_type, ∀ b : Positive,
      $|ptree_get(x, e) == SOME((b, ty)) →
      $|\{lval}Csyntax_Evar(x, ty), b, integers_zero, Ctypes_Full)
    ),
    // esl_var_global
    (
      $|∀ x : Positive, ∀ ty : Ctypes_type, ∀ b : Positive,
      $|ptree_get(x, e) == NONE && genv_find_symbol(csem_genv_genv(ge), x) == SOME(b) →
      $|\{lval}Csyntax_Evar(x, ty), b, integers_zero, Ctypes_Full)
    ),
    // esl_deref
    (
      $|∀ r : Csyntax_expr, ∀ ty : Ctypes_type, ∀ b : Positive, ∀ ofs : Word[64],
      $|\{rval}r, Vptr(b, ofs)) → \{lval}Csyntax_Ederef(r, ty), b, ofs, Ctypes_Full)
    ),
    // esl_field_struct, esl_field_union
  ] + [("Tstruct", "field_offset"), ("Tunion", "union_field_offset")].map(field => (
    $|∀ r : Csyntax_expr, ∀ f : Positive, ∀ ty : Ctypes_type, ∀ b : Positive, ∀ ofs : Word[64],
    $|∀ id : Positive, ∀ co : Ctypes_composite, ∀ a : Ctypes_attr, ∀ delta : Int, ∀ bf : Ctypes_bitfield,
    $|\{rval}r, Vptr(b, ofs)) && csyntax_typeof(r) == Ctypes_\{field.0}(id, a) &&
    $|ptree_get(id, \{cenv}) == SOME(co) &&
    $|ctypes_\{field.1}(\{cenv}, f, ctypes_co_members(co)) == OK((delta, bf)) →
    $|\{lval}Csyntax_Efield(r, f, ty), b, integers_add(ofs, integers_repr(delta)), bf)
  ))
  let rrules = [
    // esr_val
    "∀ v : Val, ∀ ty : Ctypes_type, \{rval}Csyntax_Eval(v, ty), v)",
    // esr_rvalof
    (
      $|∀ b : Positive, ∀ ofs : Word[64], ∀ bf : Ctypes_bitfield, ∀ l : Csyntax_expr,
      $|∀ ty : Ctypes_type, ∀ v : Val,
      $|\{lval}l, b, ofs, bf) && ty == csyntax_typeof(l) && !ctypes_type_is_volatile(ty) &&
      $|csem_deref_loc(ge, ty, m, b, ofs, bf, NIL, v) →
      $|\{rval}Csyntax_Evalof(l, ty), v)
    ),
    // esr_addrof
    (
      $|∀ b : Positive, ∀ ofs : Word[64], ∀ l : Csyntax_expr, ∀ ty : Ctypes_type,
      $|\{lval}l, b, ofs, Ctypes_Full) → \{rval}Csyntax_Eaddrof(l, ty), Vptr(b, ofs))
    ),
    // esr_unop
    (
      $|∀ op : Cop_unary_operation, ∀ r1 : Csyntax_expr, ∀ ty : Ctypes_type, ∀ v1 : Val, ∀ v : Val,
      $|\{rval}r1, v1) && cop_sem_unary_operation(op, v1, csyntax_typeof(r1), m) == SOME(v) →
      $|\{rval}Csyntax_Eunop(op, r1, ty), v)
    ),
    // esr_binop
    (
      $|∀ op : Cop_binary_operation, ∀ r1 : Csyntax_expr, ∀ r2 : Csyntax_expr,
      $|∀ ty : Ctypes_type, ∀ v1 : Val, ∀ v2 : Val, ∀ v : Val,
      $|\{rval}r1, v1) && \{rval}r2, v2) &&
      $|cop_sem_binary_operation(\{cenv}, op, v1, csyntax_typeof(r1), v2, csyntax_typeof(r2), m) == SOME(v) →
      $|\{rval}Csyntax_Ebinop(op, r1, r2, ty), v)
    ),
    // esr_cast
    (
      $|∀ ty : Ctypes_type, ∀ r1 : Csyntax_expr, ∀ v1 : Val, ∀ v : Val,
      $|\{rval}r1, v1) && cop_sem_cast(v1, csyntax_typeof(r1), ty, m) == SOME(v) →
      $|\{rval}Csyntax_Ecast(r1, ty), v)
    ),
    // esr_sizeof, esr_alignof
  ] + [("Esizeof", "sizeof"), ("Ealignof", "alignof")].map(op => (
    $|∀ ty1 : Ctypes_type, ∀ ty : Ctypes_type,
    $|\{rval}Csyntax_\{op.0}(ty1, ty), vptrofs(integers_repr(ctypes_\{op.1}(\{cenv}, ty1))))
  ))
  let (rules, induct, cases) = @ind_defs.new_inductive_definition(
    csem_relation_spec([
      ("cstrategy_eval_simple_rvalue", "(\{common}, Csyntax_expr, Val) -> Bool"),
      ("cstrategy_eval_simple_lvalue", "(\{common}, Csyntax_expr, Positive, Word[64], Ctypes_bitfield) -> Bool"),
    ], rrules + lrules),
  )
  // Keep ge, e and m schematic in the induction, and expose each rule
  // with those parameters leading its own quantifiers.
  let params = @list.List([tm("(ge : Csem_genv)"), tm("(e : Csem_env)"), tm("(m : Mem)")])
  let clauses = @bool.conjuncts_rule(@bool.specl(params, rules)).to_array().map(rule =>
    @bool.genl(params, rule)
  )
  record("cstrategy_eval_simple_rvalue_rules", csem_conjoin(clauses[:rrules.length()]), "relation")
  record("cstrategy_eval_simple_lvalue_rules", csem_conjoin(clauses[rrules.length():]), "relation")
  record("cstrategy_eval_simple_rvalue_lvalue_ind", induct, "relation")
  record("cstrategy_eval_simple_rvalue_lvalue_cases", cases, "relation", listed=false)
  csem_relation("cstrategy_eval_simple_list", "(\{common}, Csyntax_exprlist, List[Ctypes_type], List[Val]) -> Bool", [
    // esrl_nil
    "\{args}, \{list}Csyntax_Enil, NIL, NIL)",
    // esrl_cons
    (
      $|\{args}, ∀ r : Csyntax_expr, ∀ rl : Csyntax_exprlist, ∀ ty : Ctypes_type, ∀ tyl : List[Ctypes_type],
      $|∀ v : Val, ∀ vl : List[Val], ∀ v' : Val,
      $|\{rval}r, v') && cop_sem_cast(v', csyntax_typeof(r), ty, m) == SOME(v) && \{list}rl, tyl, vl) →
      $|\{list}Csyntax_Econs(r, rl), CONS(ty, tyl), CONS(v, vl))
    ),
  ])
}
