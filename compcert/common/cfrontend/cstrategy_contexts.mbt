// CompCert Cstrategy left contexts. See cstrategy.mbt for license and scope.

///|
fn cstrategy_define_leftcontexts() -> Unit raise {
  let context_type = "(Csem_kind, Csem_kind, (Csyntax_expr) -> Csyntax_expr) -> Bool"
  let list_type = "(Csem_kind, (Csyntax_expr) -> Csyntax_exprlist) -> Bool"
  let expr_context = "∀ k : Csem_kind, ∀ C : (Csyntax_expr) -> Csyntax_expr"
  let list_context = "∀ k : Csem_kind, ∀ C : (Csyntax_expr) -> Csyntax_exprlist"
  let ordinary = [
    // Constructor, remaining quantifiers, hole kind, result kind, arguments, simplicity premise
    // lctx_deref
    ("Ederef", "∀ ty : Ctypes_type", "RV", "LV", "C(x), ty", ""),
    // lctx_field
    ("Efield", "∀ f : Positive, ∀ ty : Ctypes_type", "RV", "LV", "C(x), f, ty", ""),
    // lctx_rvalof
    ("Evalof", "∀ ty : Ctypes_type", "LV", "RV", "C(x), ty", ""),
    // lctx_addrof
    ("Eaddrof", "∀ ty : Ctypes_type", "LV", "RV", "C(x), ty", ""),
    // lctx_unop
    ("Eunop", "∀ op : Cop_unary_operation, ∀ ty : Ctypes_type", "RV", "RV", "op, C(x), ty", ""),
    // lctx_binop_left
    ("Ebinop", "∀ op : Cop_binary_operation, ∀ e2 : Csyntax_expr, ∀ ty : Ctypes_type", "RV", "RV", "op, C(x), e2, ty", ""),
    // lctx_binop_right
    ("Ebinop", "∀ op : Cop_binary_operation, ∀ e1 : Csyntax_expr, ∀ ty : Ctypes_type", "RV", "RV", "op, e1, C(x), ty", "cstrategy_simple(e1) && "),
    // lctx_cast
    ("Ecast", "∀ ty : Ctypes_type", "RV", "RV", "C(x), ty", ""),
    // lctx_seqand
    ("Eseqand", "∀ r2 : Csyntax_expr, ∀ ty : Ctypes_type", "RV", "RV", "C(x), r2, ty", ""),
    // lctx_seqor
    ("Eseqor", "∀ r2 : Csyntax_expr, ∀ ty : Ctypes_type", "RV", "RV", "C(x), r2, ty", ""),
    // lctx_condition
    ("Econdition", "∀ r2 : Csyntax_expr, ∀ r3 : Csyntax_expr, ∀ ty : Ctypes_type", "RV", "RV", "C(x), r2, r3, ty", ""),
    // lctx_assign_left
    ("Eassign", "∀ e2 : Csyntax_expr, ∀ ty : Ctypes_type", "LV", "RV", "C(x), e2, ty", ""),
    // lctx_assign_right
    ("Eassign", "∀ e1 : Csyntax_expr, ∀ ty : Ctypes_type", "RV", "RV", "e1, C(x), ty", "cstrategy_simple(e1) && "),
    // lctx_assignop_left
    ("Eassignop", "∀ op : Cop_binary_operation, ∀ e2 : Csyntax_expr, ∀ tyres : Ctypes_type, ∀ ty : Ctypes_type", "LV", "RV", "op, C(x), e2, tyres, ty", ""),
    // lctx_assignop_right
    ("Eassignop", "∀ op : Cop_binary_operation, ∀ e1 : Csyntax_expr, ∀ tyres : Ctypes_type, ∀ ty : Ctypes_type", "RV", "RV", "op, e1, C(x), tyres, ty", "cstrategy_simple(e1) && "),
    // lctx_postincr
    ("Epostincr", "∀ id : Cop_incr_or_decr, ∀ ty : Ctypes_type", "LV", "RV", "id, C(x), ty", ""),
    // lctx_call_left
    ("Ecall", "∀ el : Csyntax_exprlist, ∀ ty : Ctypes_type", "RV", "RV", "C(x), el, ty", ""),
    // lctx_comma
    ("Ecomma", "∀ e2 : Csyntax_expr, ∀ ty : Ctypes_type", "RV", "RV", "C(x), e2, ty", ""),
    // lctx_paren
    ("Eparen", "∀ tycast : Ctypes_type, ∀ ty : Ctypes_type", "RV", "RV", "C(x), tycast, ty", ""),
  ].map(rule => (
    $|\{expr_context}, \{rule.1}, \{rule.5}cstrategy_leftcontext(k, Csem_\{rule.2}, C) →
    $|cstrategy_leftcontext(k, Csem_\{rule.3}, x => Csyntax_\{rule.0}(\{rule.4}))
  ))
  let contexts = [
    // lctx_top, followed by lctx_deref through lctx_call_left
    "∀ k : Csem_kind, cstrategy_leftcontext(k, k, x => x)",
  ] + ordinary[:17].to_owned() + [
    // lctx_call_right
    (
      $|\{list_context}, ∀ e1 : Csyntax_expr, ∀ ty : Ctypes_type,
      $|cstrategy_simple(e1) && cstrategy_leftcontextlist(k, C) → cstrategy_leftcontext(k, Csem_RV, x => Csyntax_Ecall(e1, C(x), ty))
    ),
    // lctx_builtin
    (
      $|\{list_context}, ∀ ef : External_function, ∀ tyargs : List[Ctypes_type], ∀ ty : Ctypes_type,
      $|cstrategy_leftcontextlist(k, C) → cstrategy_leftcontext(k, Csem_RV, x => Csyntax_Ebuiltin(ef, tyargs, C(x), ty))
    ),
    // lctx_comma, lctx_paren
  ] + ordinary[17:].to_owned()
  let lists = [
    // lctx_list_head
    (
      $|\{expr_context}, ∀ el : Csyntax_exprlist,
      $|cstrategy_leftcontext(k, Csem_RV, C) → cstrategy_leftcontextlist(k, x => Csyntax_Econs(C(x), el))
    ),
    // lctx_list_tail
    (
      $|\{list_context}, ∀ e1 : Csyntax_expr,
      $|cstrategy_simple(e1) && cstrategy_leftcontextlist(k, C) → cstrategy_leftcontextlist(k, x => Csyntax_Econs(e1, C(x)))
    ),
  ]
  let (rules, induct, cases) = @ind_defs.new_inductive_definition(
    csem_relation_spec([("cstrategy_leftcontext", context_type), ("cstrategy_leftcontextlist", list_type)], contexts + lists),
  )
  let clauses = @bool.conjuncts_rule(rules).to_array()
  record("cstrategy_leftcontext_rules", csem_conjoin(clauses[:contexts.length()]), "relation")
  record("cstrategy_leftcontextlist_rules", csem_conjoin(clauses[contexts.length():]), "relation")
  record("cstrategy_leftcontext_induct", induct, "relation", listed=false)
  record("cstrategy_leftcontext_cases", cases, "relation", listed=false)
}

///|
// Apply the mutual induction theorem to its two predicates and prove
// the conjunction of constructor cases in rule order.
fn cstrategy_context_induct(
  name : String,
  predicates : Array[String],
  branches : Array[@tactics.Tactic],
) -> @tactics.Tactic raise {
  let induction = @equal.beta_rule(specialize(thm(name), predicates))
  let cases = branches.mapi((index, branch) => {
    let checked : @tactics.Tactic = goal => branch(goal) catch {
      e => raise Failure("context case " + (index + 1).to_string() + " (" +
        @common.show(goal.1) + "): " + e.to_string())
    }
    checked
  })
  seq([
    @tactics.match_mp_tac(induction),
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List(cases)),
  ])
}

///|
fn cstrategy_context_rules() -> Array[@kernel.Thm] raise {
  @bool.conjuncts_rule(thm("csem_context_rules")).to_array() +
  @bool.conjuncts_rule(thm("csem_contextlist_rules")).to_array()
}

///|
fn cstrategy_prove_contexts() -> Unit raise {
  let args = "∀ k1 : Csem_kind, ∀ k2 : Csem_kind, ∀ C : (Csyntax_expr) -> Csyntax_expr"
  let list_args = "∀ k : Csem_kind, ∀ C : (Csyntax_expr) -> Csyntax_exprlist"
  let left = "\{args}, cstrategy_leftcontext(k1, k2, C) → csem_context(k1, k2, C)"
  let left_list = "\{list_args}, cstrategy_leftcontextlist(k, C) → csem_contextlist(k, C)"
  let left_predicates = [
    "(k1 : Csem_kind) => (k2 : Csem_kind) => (C : (Csyntax_expr) -> Csyntax_expr) => csem_context(k1, k2, C)",
    "(k : Csem_kind) => (C : (Csyntax_expr) -> Csyntax_exprlist) => csem_contextlist(k, C)",
  ]
  let rules = cstrategy_context_rules()
  let accept = @tactics.first_assum(h => @tactics.accept_tac(h))
  let introduce = (rule : @kernel.Thm) => seq([
    strip(),
    @tactics.match_mp_tac(rule),
    accept,
  ])
  let left_cases = [@tactics.accept_tac(rules[0])] + rules[1:].to_owned().map(introduce)
  lemma(
    "cstrategy_leftcontext_context_mutual", "(\{left}) && (\{left_list})",
    cstrategy_context_induct("cstrategy_leftcontext_induct", left_predicates, left_cases),
  )
  let left_mutual = thm("cstrategy_leftcontext_context_mutual")
  lemma("cstrategy_leftcontext_context", left, @tactics.accept_tac(@bool.conjunct1(left_mutual)))
  lemma("cstrategy_leftcontextlist_contextlist", left_list, @tactics.accept_tac(@bool.conjunct2(left_mutual)))

  let inner = "∀ k1 : Csem_kind, ∀ C1 : (Csyntax_expr) -> Csyntax_expr, csem_context(k1, k2, C1) → "
  let expr_result = inner + "csem_context(k1, k3, x => C2(C1(x)))"
  let list_result = inner + "csem_contextlist(k1, x => C2(C1(x)))"
  let outer_expr = "∀ k2 : Csem_kind, ∀ k3 : Csem_kind, ∀ C2 : (Csyntax_expr) -> Csyntax_expr"
  let outer_list = "∀ k2 : Csem_kind, ∀ C2 : (Csyntax_expr) -> Csyntax_exprlist"
  let compose = "\{outer_expr}, csem_context(k2, k3, C2) → (\{expr_result})"
  let compose_list = "\{outer_list}, csem_contextlist(k2, C2) → (\{list_result})"
  let compose_predicates = [
    "(k2 : Csem_kind) => (k3 : Csem_kind) => (C2 : (Csyntax_expr) -> Csyntax_expr) => \{expr_result}",
    "(k2 : Csem_kind) => (C2 : (Csyntax_expr) -> Csyntax_exprlist) => \{list_result}",
  ]
  let compose_top = seq([
    strip(),
    @tactics.conv_tac(@equal.depth_conv(@class.eta_conv)),
    accept,
  ])
  let compose_cases = [compose_top] + rules[1:].to_owned().map(rule => seq([
    strip(),
    @tactics.match_mp_tac(rule),
    @tactics.first_assum(h => seq([@tactics.match_mp_tac(h), accept])),
  ]))
  lemma(
    "cstrategy_context_compose_mutual", "(\{compose}) && (\{compose_list})",
    cstrategy_context_induct("csem_context_induct", compose_predicates, compose_cases),
  )
  let compose_mutual = thm("cstrategy_context_compose_mutual")
  lemma("cstrategy_context_compose", compose, @tactics.accept_tac(@bool.conjunct1(compose_mutual)))
  lemma("cstrategy_contextlist_compose", compose_list, @tactics.accept_tac(@bool.conjunct2(compose_mutual)))
}
