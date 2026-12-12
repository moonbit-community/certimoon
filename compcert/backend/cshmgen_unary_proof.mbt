// Cshmgenproof.v, unary operators and their dispatch. See cshmgenproof.mbt for the license.

///|
fn prove_cshmgen_unary() -> Unit raise {
  let tm = @common.tm
  let env = "∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem, "
  let args = "∀ a : Csharpminor_expr, ∀ tya : Ctypes_type, ∀ c : Csharpminor_expr, ∀ va : Val, ∀ v : Val, "
  let eval = "csharpminor_eval_expr(ge, e, le, m, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let match_cases = @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv))
  let inversions = [
    @ind_types.injectivity("option"), @ind_types.distinctness("option"),
    @ind_types.injectivity("res"), @ind_types.distinctness("res"),
  ]
  let unary_rules = [
    "cminor_eval_unop", "val_negint", "val_negf", "val_negfs", "val_negl",
    "val_absf", "val_notint", "val_notl", "val_floatofint", "val_floatofintu",
    "val_floatoflong", "val_floatoflongu", "val_floatofsingle",
    "cshmgen_make_floatofint", "cshmgen_make_floatoflong", "cshmgen_make_floatofsingle",
    "cop_cast_int_float", "cop_cast_long_float",
  ].map(thm)
  let sign = @term_syntax.parse_type("Ctypes_signedness")
  let signs = @ind_types.cases("ctypes_signedness")
  let split_sign : @tactics.Tactic = g => {
    for v in @kernel.frees(g.1) {
      if @kernel.type_of(v) == sign {
        return @tactics.struct_cases_tac(@bool.ispec(v, signs))(g)
      }
    }
    @tactics.all_tac(g)
  }
  for (name, cls) in [("neg", "neg"), ("absfloat", "neg"), ("notint", "notint")] {
    let make = "cshmgen_make_" + name
    let sem = "cop_sem_" + name
    let classifier = tm("cop_classify_\{cls}((tya : Ctypes_type))")
    lemma(
      make + "_correct",
      "∀ ge : Csharpminor_genv, \{args}\{env}\{sem}(va, tya) == SOME(v) → " +
      "\{make}(a, tya) == OK(c) → \{eval}a, va) → \{eval}c, v)",
      seq([
        gens, rw([thm(make), thm(sem)]),
        @tactics.struct_cases_tac(@bool.ispec(classifier, @ind_types.cases("cop_classify_\{cls}_cases"))),
        cases_on("va", "Val", "val"), split_sign, match_cases, rw(inversions),
        strip, subst_vars(), cshmgen_eval_constructed(unary_rules),
      ]),
    )
  }
  let weak_valid = cshmgen_weak_valid_pointer()
  let neq_one = @drule.match_mp(thm("integers_eq_false"))(thm("integers_one_not_zero"))
  let bool_rules = [
    "archi_ptr64", "vtrue", "vfalse", "vone", "val_of_bool", "option_map",
    "integers_eq_true", "integers_cmpu", "val_cmp_different_blocks",
    "float_cmp_ne_eq", "float32_cmp_ne_eq", "cminor_eval_binop",
    "csharpminor_eval_constant", "cshmgen_make_intconst", "cshmgen_make_longconst",
    "cshmgen_make_floatconst", "cshmgen_make_singleconst",
    "val_cmpu", "val_cmpu_bool", "val_of_optbool",
    "val_cmplu", "val_cmplu_bool", "val_cmpf", "val_cmpf_bool", "val_cmpfs", "val_cmpfs_bool",
  ].map(thm) + [weak_valid, neq_one]
  let bool_rw = @simp.rewrite_conv(@list.List(bool_rules + inversions))
  let reduce = @tactics.conv_tac(@equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(bool_rw),
    @equal.changed_conv(@ind_types.unwind_conv),
    @ind_types.match_conv,
    @equal.beta_conv,
  ]))))
  let split_bool_case = @tactics.struct_cases_tac(@bool.ispec(
    tm("cop_classify_bool((tya : Ctypes_type))"), @ind_types.cases("cop_classify_bool_cases"),
  ))
  let constructed_bool = cshmgen_eval_constructed(bool_rules)
  let asm_rw = (rules : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(rules))
  lemma(
    "cshmgen_make_notbool_correct",
    "∀ ge : Csharpminor_genv, \{args}\{env}cop_sem_notbool(va, tya, m) == SOME(v) → " +
    "cshmgen_make_notbool(a, tya) == OK(c) → \{eval}a, va) → \{eval}c, v)",
    seq([
      gens, rw([thm("cshmgen_make_notbool"), thm("cop_sem_notbool"), thm("cop_bool_val")]),
      split_bool_case, cases_on("va", "Val", "val"),
      reduce, rw(inversions), @tactics.repeat_tac(@class.cond_cases_tac), asm_rw(bool_rules + inversions),
      strip, subst_vars(), constructed_bool,
    ]),
  )
  let bool_of_int = thm("val_bool_of_val_rules")
  let refl = [
    @bool.spec(tm("(integers_zero : Word[32])"), bool_of_int),
    @bool.spec(tm("(integers_one : Word[32])"), bool_of_int),
  ].map(h => @simp.rewrite_rule(@list.List(bool_rules))(h))
  let use_cmp : @tactics.Tactic = goal => {
    let simplify = @simp.rewrite_rule(goal.0.map(pair => pair.1).concat(@list.List(bool_rules)))
    @tactics.first_assum(h =>
      @tactics.match_accept_tac(simplify(@drule.match_mp(thm("cshmgen_make_cmpu_ne_zero_correct"))(h))),
    )(goal)
  }

  lemma(
    "cshmgen_make_boolean_correct",
    "∀ ge : Csharpminor_genv, \{env}∀ a : Csharpminor_expr, ∀ va : Val, ∀ tya : Ctypes_type, ∀ b : Bool, " +
    "\{eval}a, va) → cop_bool_val(va, tya, m) == SOME(b) → " +
    "(∃ vb : Val, \{eval}cshmgen_make_boolean(a, tya), vb) && val_bool_of_val(vb, b))",
    seq([
      gens, rw([thm("cshmgen_make_boolean"), thm("cop_bool_val")]),
      split_bool_case, cases_on("va", "Val", "val"), reduce,
      rw(inversions), @tactics.try_tac(@class.cond_cases_tac), asm_rw(inversions),
      strip, subst_vars(),
      g => {
        let (_, both) = @basics.dest_exists(g.1)
        let truth = @kernel.rand(@basics.dest_conj(both).1)
        let witness = @kernel.mk_comb(tm("val_of_bool"), truth)
        @tactics.exists_tac(witness)(g)
      },
      reduce, asm_rw(bool_rules), @tactics.try_tac(@class.cond_cases_tac), asm_rw(bool_rules),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        @tactics.orelse_tac(use_cmp, constructed_bool),
        rw(refl),
      ])),
    ]),
  )
  let dispatch = (
    $|∀ ge : Csharpminor_genv, ∀ op : Cop_unary_operation, \{args}\{env}
    $|cshmgen_transl_unop(op, a, tya) == OK(c) →
    $|cop_sem_unary_operation(op, va, tya, m) == SOME(v) → \{eval}a, va) → \{eval}c, v)
  )
  let branches = ["notbool", "notint", "neg", "absfloat"].map(name => seq([
    rw([thm("cshmgen_transl_unop"), thm("cop_sem_unary_operation")]), match_cases,
    @tactics.disch_then(make => @tactics.disch_then(sem => @tactics.disch_then(eval => {
      let rule = thm("cshmgen_make_\{name}_correct")
      let evaluated = @drule.match_mp(@drule.match_mp(@drule.match_mp(rule)(sem))(make))(eval)
      @tactics.accept_tac(evaluated)
    }))),
  ]))
  lemma("cshmgen_transl_unop_correct", dispatch, seq([
    gens,
    @tactics.thenl(cases_on("op", "Cop_unary_operation", "cop_unary_operation"), @list.List(branches)),
  ]))
}
