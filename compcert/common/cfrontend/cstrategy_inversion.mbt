// CompCert Cstrategy's INVERSION_LEMMAS section.
// See cstrategy.mbt for the license and scope.

///|
fn cstrategy_define_inversion() -> Unit raise {
  rec_def(
    "cstrategy_exprlist_all_values", thm("csyntax_expr_recursion"),
    (
      #|cstrategy_exprlist_all_values(Csyntax_Enil) == T &&
      #|cstrategy_exprlist_all_values(Csyntax_Econs(r, rl)) == (match r {
      #|  Csyntax_Eval(v, ty) => cstrategy_exprlist_all_values(rl); other => F
      #|})
    ),
  )
  def(
    "cstrategy_invert_expr_prop",
    (
      #|∀ ge : Csem_genv, ∀ e : Csem_env, ∀ a : Csyntax_expr, ∀ m : Mem,
      #|cstrategy_invert_expr_prop(ge, e, a, m) == match a {
      #|  Csyntax_Eloc(b, ofs, bf, ty) => F;
      #|  Csyntax_Evar(x, ty) =>
      #|    ∃ b : Positive, ptree_get(x, e) == SOME((b, ty)) ||
      #|      (ptree_get(x, e) == NONE && genv_find_symbol(csem_genv_genv(ge), x) == SOME(b));
      #|  Csyntax_Ederef(Csyntax_Eval(v, ty1), ty) =>
      #|    ∃ b : Positive, ∃ ofs : Word[64], v == Vptr(b, ofs);
      #|  Csyntax_Eaddrof(Csyntax_Eloc(b, ofs, bf, ty), ty') => bf == Ctypes_Full;
      #|  Csyntax_Efield(Csyntax_Eval(v, ty1), f, ty) =>
      #|    ∃ b : Positive, ∃ ofs : Word[64], v == Vptr(b, ofs) && (match ty1 {
      #|      Ctypes_Tstruct(id, attr) =>
      #|        ∃ co : Ctypes_composite, ∃ delta : Int, ∃ bf : Ctypes_bitfield,
      #|          ptree_get(id, csem_genv_cenv(ge)) == SOME(co) &&
      #|          ctypes_field_offset(csem_genv_cenv(ge), f, ctypes_co_members(co)) == OK((delta, bf));
      #|      Ctypes_Tunion(id, attr) =>
      #|        ∃ co : Ctypes_composite, ∃ delta : Int, ∃ bf : Ctypes_bitfield,
      #|          ptree_get(id, csem_genv_cenv(ge)) == SOME(co) &&
      #|          ctypes_union_field_offset(csem_genv_cenv(ge), f, ctypes_co_members(co)) == OK((delta, bf));
      #|      other => F
      #|    });
      #|  Csyntax_Eval(v, ty) => F;
      #|  Csyntax_Evalof(Csyntax_Eloc(b, ofs, bf, ty'), ty) =>
      #|    ty' == ty && (∃ t : List[Event], ∃ v : Val, csem_deref_loc(ge, ty, m, b, ofs, bf, t, v));
      #|  Csyntax_Eunop(op, Csyntax_Eval(v1, ty1), ty) =>
      #|    ∃ v : Val, cop_sem_unary_operation(op, v1, ty1, m) == SOME(v);
      #|  Csyntax_Ebinop(op, Csyntax_Eval(v1, ty1), Csyntax_Eval(v2, ty2), ty) =>
      #|    ∃ v : Val, cop_sem_binary_operation(csem_genv_cenv(ge), op, v1, ty1, v2, ty2, m) == SOME(v);
      #|  Csyntax_Ecast(Csyntax_Eval(v1, ty1), ty) =>
      #|    ∃ v : Val, cop_sem_cast(v1, ty1, ty, m) == SOME(v);
      #|  Csyntax_Eseqand(Csyntax_Eval(v1, ty1), r2, ty) =>
      #|    ∃ b : Bool, cop_bool_val(v1, ty1, m) == SOME(b);
      #|  Csyntax_Eseqor(Csyntax_Eval(v1, ty1), r2, ty) =>
      #|    ∃ b : Bool, cop_bool_val(v1, ty1, m) == SOME(b);
      #|  Csyntax_Econdition(Csyntax_Eval(v1, ty1), r1, r2, ty) =>
      #|    ∃ b : Bool, cop_bool_val(v1, ty1, m) == SOME(b);
      #|  Csyntax_Eassign(Csyntax_Eloc(b, ofs, bf, ty1), Csyntax_Eval(v2, ty2), ty) =>
      #|    ∃ v : Val, ∃ m' : Mem, ∃ v' : Val, ∃ t : List[Event],
      #|      ty == ty1 && cop_sem_cast(v2, ty2, ty1, m) == SOME(v) &&
      #|      csem_assign_loc(ge, ty1, m, b, ofs, bf, v, t, m', v');
      #|  Csyntax_Eassignop(op, Csyntax_Eloc(b, ofs, bf, ty1), Csyntax_Eval(v2, ty2), tyres, ty) =>
      #|    ∃ t : List[Event], ∃ v1 : Val, ty == ty1 && csem_deref_loc(ge, ty1, m, b, ofs, bf, t, v1);
      #|  Csyntax_Epostincr(id, Csyntax_Eloc(b, ofs, bf, ty1), ty) =>
      #|    ∃ t : List[Event], ∃ v1 : Val, ty == ty1 && csem_deref_loc(ge, ty, m, b, ofs, bf, t, v1);
      #|  Csyntax_Ecomma(Csyntax_Eval(v, ty1), r2, ty) => csyntax_typeof(r2) == ty;
      #|  Csyntax_Eparen(Csyntax_Eval(v1, ty1), ty2, ty) =>
      #|    ∃ v : Val, cop_sem_cast(v1, ty1, ty2, m) == SOME(v);
      #|  Csyntax_Ecall(Csyntax_Eval(vf, tyf), rargs, ty) =>
      #|    cstrategy_exprlist_all_values(rargs) →
      #|    (∃ tyargs : List[Ctypes_type], ∃ tyres : Ctypes_type, ∃ cconv : Calling_convention,
      #|      ∃ fd : Csyntax_fundef, ∃ vl : List[Val],
      #|      cop_classify_fun(tyf) == Cop_fun_case_f(tyargs, tyres, cconv) &&
      #|      genv_find_funct(csem_genv_genv(ge), vf) == SOME(fd) &&
      #|      csem_cast_arguments(m, rargs, tyargs, vl) &&
      #|      csyntax_type_of_fundef(fd) == Ctypes_Tfunction(tyargs, tyres, cconv));
      #|  Csyntax_Ebuiltin(ef, tyargs, rargs, ty) =>
      #|    cstrategy_exprlist_all_values(rargs) →
      #|    (∃ vargs : List[Val], ∃ t : List[Event], ∃ vres : Val, ∃ m' : Mem,
      #|      csem_cast_arguments(m, rargs, tyargs, vargs) &&
      #|      external_call(ef, genv_to_senv(csem_genv_genv(ge)), vargs, m, t, vres, m'));
      #|  other => T
      #|}
    ),
  )
}

///|
fn cstrategy_prove_red_inversion() -> Unit raise {
  let ge = "∀ ge : Csem_genv"
  let env = "∀ e : Csem_env"
  let expr = "∀ a : Csyntax_expr"
  let memory = "∀ m : Mem"
  let out = "∀ a' : Csyntax_expr, ∀ m' : Mem"
  let trace = "∀ t : List[Event]"
  let call = "∀ fd : Csyntax_fundef, ∀ args : List[Val], ∀ ty : Ctypes_type"
  let inv = "cstrategy_invert_expr_prop(ge, e, a, m)"
  let invert = (name : String) => seq([
    @tactics.match_mp_tac(thm("csem_\{name}_induct")),
    strip(),
    rw([thm("cstrategy_invert_expr_prop")]),
    cstrategy_reduce_matches(),
    rw([]),
    meson([]),
  ])
  lemma(
    "cstrategy_lred_invert",
    "\{ge}, \{env}, \{expr}, \{memory}, \{out}, csem_lred(ge, e, a, m, a', m') → \{inv}",
    invert("lred"),
  )
  // Rvalue and call reductions do not depend on e. Introduce it in
  // their induction conclusions, then move it to the section-parameter
  // position in the public statements.
  for (name, binders, original, red) in [
    ("rred", "\{expr}, \{memory}, \{trace}, \{out}", "\{expr}, \{memory}, \{trace}, \{out}",
      "csem_rred(ge, a, m, t, a', m')"),
    ("callred", "\{expr}, \{memory}, \{call}", "\{expr}, \{call}, \{memory}", "csem_callred(ge, a, m, fd, args, ty)"),
  ] {
    lemma(
      "cstrategy_\{name}_invert",
      "\{ge}, \{env}, \{original}, \{red} → \{inv}",
      seq([have("\{ge}, \{binders}, \{red} → (\{env}, \{inv})", invert(name)), meson([])]),
    )
  }
}

///|
// Csyntax's datatype is mutual. Take the expression half of its cases
// theorem and substitute the constructor into the assumptions as well.
fn cstrategy_expr_cases(expr : String) -> @tactics.Tactic raise {
  let cases = @bool.conjunct1(@ind_types.cases("csyntax_expr"))
  @tactics.struct_cases_then(h => @tactics.subst_all_tac(h))(@bool.ispec(tm(expr), cases))
}

///|
fn cstrategy_prove_context_inversion() -> Unit raise {
  let ge = "(ge : Csem_genv)"
  let env = "(e : Csem_env)"
  let args = "∀ a : Csyntax_expr, ∀ m : Mem"
  let inv = (a : String) => "cstrategy_invert_expr_prop(\{ge}, \{env}, \{a}, m)"
  let expr_body = "\{args}, \{inv("a")} → \{inv("C(a)")}"
  let list_body = "\{args}, \{inv("a")} → !cstrategy_exprlist_all_values(C(a))"
  let expr = "(from : Csem_kind) => (to : Csem_kind) => (C : (Csyntax_expr) -> Csyntax_expr)"
  let list = "(from : Csem_kind) => (C : (Csyntax_expr) -> Csyntax_exprlist)"
  let defs = [thm("cstrategy_invert_expr_prop"), thm("cstrategy_exprlist_all_values")]
  let reduce = seq([rw(defs), cstrategy_reduce_matches(), rw([])])
  let accept = @tactics.first_assum(h => @tactics.accept_tac(h))
  let use_ih = (body : String) => @tactics.subgoal_tac("hole", tm(body), @list.List([
    @tactics.first_assum(h => {
      let at_hole = specialize(h, ["(a : Csyntax_expr)", "(m : Mem)"])
      @tactics.first_assum(premise => @tactics.accept_tac(@bool.mp(at_hole, premise)))
    }),
  ]))
  let impossible_expr = @tactics.use_then("hole", h => {
    let unfold = @simp.rewrite_rule(@list.List(defs))(h)
    let reduce = @equal.conv_rule(@equal.top_depth_conv(@ind_types.match_conv), unfold)
    @tactics.contr_tac(@simp.rewrite_rule(@list.List([]))(reduce))
  })
  let solved : @tactics.Tactic = g => raise Failure("unreduced context case: " + @common.show(g.1))
  // Introduce the induction hypothesis and the hole's inversion fact.
  // In the list cases the resulting negation is still the goal.
  let intro = seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.strip_tac,
    @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.strip_tac,
  ])
  let expr_hole = seq([
    intro,
    use_ih(inv("(C : (Csyntax_expr) -> Csyntax_expr)(a)")),
    cstrategy_expr_cases("(C : (Csyntax_expr) -> Csyntax_expr)(a)"),
    @tactics.orelse_tac(impossible_expr, seq([reduce, solved])),
  ])
  let list_arg = "(C : (Csyntax_expr) -> Csyntax_exprlist)(a)"
  let impossible_list = @tactics.use_then("hole", absent => @tactics.disch_then(present =>
    @tactics.contr_tac(@bool.mp(@bool.not_elim(absent), present))
  ))
  let call_hole = seq([
    intro,
    use_ih("!cstrategy_exprlist_all_values(\{list_arg})"),
    cstrategy_expr_cases("(e1 : Csyntax_expr)"),
    reduce,
    impossible_list,
  ])
  let list_hole = seq([
    intro,
    use_ih("!cstrategy_exprlist_all_values(\{list_arg})"),
    reduce,
    impossible_list,
  ])
  let list_tail = seq([
    intro,
    use_ih("!cstrategy_exprlist_all_values(\{list_arg})"),
    cstrategy_expr_cases("(e1 : Csyntax_expr)"),
    reduce,
    @tactics.use_then("hole", h => @tactics.accept_tac(h)),
  ])
  let branches = [
    seq([strip(), accept]), // identity
    expr_hole, expr_hole, expr_hole, expr_hole, // deref, field, rvalof, addrof
    expr_hole, expr_hole, expr_hole, expr_hole, // unop, binop left/right, cast
    expr_hole, expr_hole, expr_hole, // seqand, seqor, condition
    expr_hole, expr_hole, expr_hole, expr_hole, expr_hole, // assignments and postincr
    expr_hole, call_hole, list_hole, // call left/right and builtin
    expr_hole, expr_hole, // comma and paren
    expr_hole, list_tail, // argument list head/tail
  ]
  lemma(
    "cstrategy_invert_expr_context",
    (
      $|∀ ge : Csem_genv, ∀ e : Csem_env,
      $|  (∀ from : Csem_kind, ∀ to : Csem_kind, ∀ C : (Csyntax_expr) -> Csyntax_expr,
      $|    csem_context(from, to, C) → (\{expr_body})) &&
      $|  (∀ from : Csem_kind, ∀ C : (Csyntax_expr) -> Csyntax_exprlist,
      $|    csem_contextlist(from, C) → (\{list_body}))
    ),
    seq([
      @tactics.gen_tac,
      @tactics.gen_tac,
      cstrategy_context_induct("csem_context_induct", [
        "\{expr} => \{expr_body}", "\{list} => \{list_body}",
      ], branches),
    ]),
  )
}

///|
fn cstrategy_prove_safe_inversion() -> Unit raise {
  let env = "∀ ge : Csem_genv, ∀ e : Csem_env"
  let shape = (
    #|match a {
    #|  Csyntax_Eloc(b, ofs, bf, ty) => T;
    #|  Csyntax_Eval(v, ty) => T;
    #|  other => cstrategy_invert_expr_prop(ge, e, other, m)
    #|}
  )
  let invert_context = @bool.conjunct1(specialize(
    thm("cstrategy_invert_expr_context"), ["(ge : Csem_genv)", "(e : Csem_env)"],
  ))
  let reduce = seq([cstrategy_reduce_matches(), rw([])])
  let branch = (red : String) => seq([
    strip(),
    have(
      "cstrategy_invert_expr_prop((ge : Csem_genv), (e : Csem_env), (C : (Csyntax_expr) -> Csyntax_expr)(a), (m : Mem))",
      meson([invert_context, thm("cstrategy_\{red}_invert")]),
    ),
    cstrategy_expr_cases("(C : (Csyntax_expr) -> Csyntax_expr)(a)"),
    reduce,
    @tactics.first_assum(h => @tactics.accept_tac(h)),
  ])
  lemma(
    "cstrategy_imm_safe_inv",
    "\{env}, ∀ k : Csem_kind, ∀ a : Csyntax_expr, ∀ m : Mem, csem_imm_safe(ge, e, k, a, m) → (\{shape})",
    seq([
      @tactics.match_mp_tac(thm("csem_imm_safe_induct")),
      @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
        seq([strip(), reduce]), seq([strip(), reduce]),
        branch("lred"), branch("rred"), branch("callred"),
      ])),
    ]),
  )
  lemma(
    "cstrategy_safe_inv",
    (
      $|\{env}, ∀ k : Csem_kind, ∀ C : (Csyntax_expr) -> Csyntax_expr, ∀ f : Csyntax_function,
      $|∀ a : Csyntax_expr, ∀ K : Csem_cont, ∀ m : Mem,
      $|cstrategy_safe(ge, Csem_ExprState(f, C(a), K, e, m)) → csem_context(k, Csem_RV, C) → (\{shape})
    ),
    seq([strip(), @tactics.match_mp_tac(thm("cstrategy_imm_safe_inv")), meson([thm("cstrategy_safe_imm_safe")])]),
  )
}
