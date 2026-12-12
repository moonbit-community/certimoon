// CompCert's cfrontend/Cshmgenproof.v (v3.18), by Xavier Leroy, INRIA
// Paris-Rocquencourt. Copyright INRIA. Distributed under the INRIA
// Non-Commercial License Agreement. See LICENSE.
//
// The compilation unit and combined program are ordinary arguments.
// Global environments and the Ctypes-to-AST coercion are explicit.
// The fundef and function signature helpers name facts Coq obtains
// with monadInv. The default comparison helper is the DEFAULT fact in
// make_cmpu_ne_zero_correct. The proof covers program matching,
// signatures, layout, casts, unary and binary operations, memory accesses,
// call-result normalization, environment matching, expression preservation,
// switch selection, continuation and state matching, label resolution,
// and the forward simulation from Clight semantics2 to Csharpminor.
// Commutation with linking is omitted.
//
// The field-offset proofs need only the completeness of composite members.
// ctypes_build_composite_env_members_complete supplies that part of Coq's
// build_composite_env_consistent. For match_env_same_blocks, match_env_map
// identifies the target environment by PTree extensionality. Then
// ptree_elements_map1 preserves traversal order when replacing types by sizes.
//
// On RISC-V, return_value_needs_normalization is always false. The helper
// make_funcall_call reduces a translated call to Scall for label lookup
// and the step proof. The return proof still covers both call continuations.
// transf_program_correct combines transf_program_match with Coq's
// transl_program_correct so callers can use a successful translation directly.

///|
fn define_cshmgen_proof() -> Unit raise {
  relation("cshmgen_match_fundef", "(Clight_program, Clight_fundef, Csharpminor_fundef) -> Bool", [
    (
      #|∀ p : Clight_program, ∀ f : Clight_function, ∀ tf : Csharpminor_function,
      #|cshmgen_transl_function(ctypes_prog_comp_env(p), f) == OK(tf) →
      #|cshmgen_match_fundef(p, Ctypes_Internal(f), Internal(tf))
    ),
    (
      #|∀ p : Clight_program, ∀ ef : External_function, ∀ args : List[Ctypes_type],
      #|∀ res : Ctypes_type, ∀ cc : Calling_convention,
      #|ef_sig(ef) == ctypes_signature_of_type(args, res, cc) →
      #|cshmgen_match_fundef(p, Ctypes_External(ef, args, res, cc), External(ef))
    ),
  ])
  def("cshmgen_match_varinfo",
    "∀ v : Ctypes_type, ∀ tv : Unit, cshmgen_match_varinfo(v, tv) == T")
  def("cshmgen_match_prog",
    (
      #|∀ p : Clight_program, ∀ tp : Csharpminor_program, cshmgen_match_prog(p, tp) ==
      #|  match_program_gen(ctypes_linkorder_program, cshmgen_match_fundef, cshmgen_match_varinfo,
      #|    p, ctypes_program_of_program(p), tp)
    ))
}

///|
fn prove_cshmgen_program_match() -> Unit raise {
  let tm = @common.tm
  let rdis = @ind_types.distinctness("res")
  let rinj = @ind_types.injectivity("res")
  let rules = thm("cshmgen_match_fundef_rules")
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let match_cases = @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv))
  let fundef_match = "cshmgen_transl_fundef_match"
  lemma(fundef_match,
    (
      #|∀ p : Clight_program, ∀ id : Positive, ∀ f : Clight_fundef, ∀ tf : Csharpminor_fundef,
      #|cshmgen_transl_fundef(ctypes_prog_comp_env(p), id, f) == OK(tf) → cshmgen_match_fundef(p, f, tf)
    ),
    seq([
      gens,
      @tactics.thenl(
        @tactics.struct_cases_tac(@bool.ispec(tm("(f : Clight_fundef)"), @ind_types.cases("ctypes_fundef"))),
        @list.List([
          seq([
            rw([thm("cshmgen_transl_fundef")]), match_cases,
            @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(thm("bind_inversion"))(h))),
            rw([rinj]), strip, subst_vars(), @tactics.match_mp_tac(@bool.conjunct1(rules)), asm_rw([]),
          ]),
          seq([
            rw([thm("cshmgen_transl_fundef")]), match_cases,
            @class.cond_cases_tac, asm_rw([rdis, rinj]), strip, subst_vars(),
            @tactics.match_mp_tac(@bool.conjunct2(rules)), asm_rw([]),
          ]),
        ]),
      ),
    ]))
  lemma("cshmgen_transf_program_match",
    "∀ p : Clight_program, ∀ tp : Csharpminor_program, cshmgen_transl_program(p) == OK(tp) → cshmgen_match_prog(p, tp)",
    seq([
      gens,
      rw([thm("cshmgen_transl_program"), thm("cshmgen_match_prog")]),
      @tactics.disch_then(h => {
        let partial = @bool.ispecl(@list.List([
          tm("(ctypes_linkorder_program : (Clight_program, Clight_program) -> Bool)"),
          tm("cshmgen_match_fundef"), tm("cshmgen_match_varinfo"),
          tm("cshmgen_transl_fundef(ctypes_prog_comp_env((p : Clight_program)))"),
          tm("cshmgen_transl_globvar"), tm("(p : Clight_program)"),
          tm("ctypes_program_of_program((p : Clight_program))"), tm("(tp : Csharpminor_program)"),
        ]), thm("match_transform_partial_program2"))
        let refl = @bool.ispec(tm("(p : Clight_program)"), thm("ctypes_linkorder_program_refl"))
        let matched = @bool.mp(@bool.mp(partial, refl), h)
        let vars = @tactics.prove(
          tm("∀ i : Positive, ∀ v : Ctypes_type, ∀ w : Unit, cshmgen_transl_globvar(i, v) == OK(w) → cshmgen_match_varinfo(v, w)"),
          rw([thm("cshmgen_match_varinfo")]),
        )
        let functions = @bool.spec(tm("(p : Clight_program)"), thm(fundef_match))
        @tactics.accept_tac(@bool.mp(@bool.mp(matched, functions), vars))
      }),
    ]))
}

///|
fn prove_cshmgen_constants() -> Unit raise {
  let ge = "∀ ge : Csharpminor_genv, "
  let env = "∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem, "
  let eval = "csharpminor_eval_expr(ge, e, le, m, "
  let rules = @bool.conjuncts_rule(thm("csharpminor_eval_expr_rules")).to_array()
  let eval_const = @tactics.match_mp_tac(rules[2])
  let match_cases = @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv))
  for (name, ty, value) in [
    ("int", "Word[32]", "Vint"), ("float", "Word[64]", "Vfloat"),
    ("single", "Word[32]", "Vsingle"), ("long", "Word[64]", "Vlong"),
  ] {
    let make = "cshmgen_make_\{name}const"
    lemma(make + "_correct",
      "\{ge}∀ n : \{ty}, \{env}\{eval}\{make}(n), \{value}(n))",
      seq([rw([thm(make)]), @tactics.repeat_tac(@tactics.gen_tac), eval_const,
        rw([thm("csharpminor_eval_constant")]), match_cases, rw([])]))
  }
  lemma("cshmgen_make_ptrofsconst_correct",
    "\{ge}∀ n : Int, \{env}\{eval}cshmgen_make_ptrofsconst(n), vptrofs(integers_repr(n)))",
    rw([
      thm("cshmgen_make_ptrofsconst"), thm("vptrofs"), thm("archi_ptr64"),
      thm("ptrofs_to_int64"), thm("integers_repr_unsigned"), thm("cshmgen_make_longconst_correct"),
    ]))
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  for (name, ty, source, result) in [
    ("singleoffloat", "Word[64]", "Vfloat(n)", "Vsingle(float_to_single(n))"),
    ("floatofsingle", "Word[32]", "Vsingle(n)", "Vfloat(float_of_single(n))"),
    ("floatofint", "Word[32]", "Vint(n)", "Vfloat(cop_cast_int_float(sg, n))"),
    ("longofint", "Word[32]", "Vint(n)", "Vlong(cop_cast_int_long(sg, n))"),
  ] {
    let make = "cshmgen_make_" + name
    let sign = if name.has_suffix("ofint") { "∀ sg : Ctypes_signedness, " } else { "" }
    let args = if sign == "" { "a" } else { "a, sg" }
    let split_sign = if sign == "" { @tactics.all_tac } else {
      @tactics.struct_cases_tac(@bool.ispec(@common.tm("(sg : Ctypes_signedness)"), @ind_types.cases("ctypes_signedness")))
    }
    let cast = match name {
      "floatofint" => ["cop_cast_int_float", "val_floatofint", "val_floatofintu"]
      "longofint" => ["cop_cast_int_long", "val_longofint", "val_longofintu"]
      other => ["val_" + other]
    }
    let cast = cast.map(thm)
    let vars = if name == "longofint" { env + "∀ a : Csharpminor_expr, ∀ n : \{ty}, " + sign }
      else { "∀ a : Csharpminor_expr, ∀ n : \{ty}, " + sign + env }
    lemma(make + "_correct",
      "\{ge}\{vars}\{eval}a, \{source}) → \{eval}\{make}(\{args}), \{result})",
      seq([
        gens, split_sign, rw([thm(make)] + cast), match_cases, @tactics.disch_tac,
        @tactics.match_mp_tac(rules[3]), @tactics.exists_tac(@common.tm(source)),
        asm_rw([thm("cminor_eval_unop")] + cast), match_cases, rw(cast),
      ]))
  }
}

///|
fn prove_cshmgen_signatures() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (rules : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(rules))
  let bind_ok = thm("bind_inversion")
  let rinj = @ind_types.injectivity("res")
  let fn_sig = "cshmgen_transl_function_sig"
  lemma(fn_sig,
    (
      #|∀ ce : Ctypes_composite_env, ∀ f : Clight_function, ∀ tf : Csharpminor_function,
      #|cshmgen_transl_function(ce, f) == OK(tf) →
      #|csharpminor_fn_sig(tf) == cshmgen_signature_of_function(f)
    ),
    seq([
      gens, rw([thm("cshmgen_transl_function")]),
      @tactics.disch_then(h =>
        @tactics.choose_then(body =>
          @tactics.choose_then(locals =>
            seq([
              @tactics.mp_tac(@bool.conjunct2(locals)),
              rw([rinj]), strip, subst_vars(), rw([thm("csharpminor_fn_sig")]),
            ]),
          )(@drule.match_mp(bind_ok)(@simp.rewrite_rule(@list.List([]))(@bool.conjunct2(body)))),
        )(@drule.match_mp(bind_ok)(h)),
      ),
    ]))
  let fundef_args = "∀ ce : Clight_program, ∀ f : Clight_fundef, ∀ tf : Csharpminor_fundef, ∀ args : List[Ctypes_type], ∀ res : Ctypes_type, ∀ cc : Calling_convention, "
  let match_fn = "cshmgen_match_fundef(ce, f, tf) → "
  let funsig = "csharpminor_funsig(tf) == ctypes_signature_of_type(args, res, cc)"
  let sig_definitions = [
    "clight_type_of_fundef", "clight_type_of_function", "ctypes_type_of_params",
    "csharpminor_funsig", "cop_classify_fun", "ctypes_signature_of_type",
    "cshmgen_signature_of_function",
  ].map(thm)
  let match_red = @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv))
  lemma("cshmgen_transl_fundef_sig1",
    fundef_args + match_fn + "cop_classify_fun(clight_type_of_fundef(f)) == Cop_fun_case_f(args, res, cc) → " + funsig,
    seq([
      gens,
      @tactics.disch_then(h => @tactics.strip_assume_tac(
        @simp.once_rewrite_rule(@list.List([thm("cshmgen_match_fundef_cases")]))(h),
      )),
      subst_vars(), rw(sig_definitions), match_red,
      rw([@ind_types.injectivity("cop_classify_fun_cases")]),
      strip, subst_vars(),
      @tactics.try_tac(@tactics.first_assum(h => @tactics.assume_tac(@drule.match_mp(thm(fn_sig))(h)))),
      asm_rw(sig_definitions),
    ]))
  lemma("cshmgen_transl_fundef_sig2",
    fundef_args + match_fn + "clight_type_of_fundef(f) == Ctypes_Tfunction(args, res, cc) → " + funsig,
    seq([
      gens, @tactics.disch_then(h => {
        let facts = @drule.match_mp(thm("cshmgen_transl_fundef_sig1"))(h)
        @tactics.disch_then(ty => {
          let exact = @bool.specl(@list.List([
            @common.tm("(args : List[Ctypes_type])"),
            @common.tm("(res : Ctypes_type)"),
            @common.tm("(cc : Calling_convention)"),
          ]), facts)
          seq([
            @tactics.mp_tac(exact),
            rw([ty, thm("cop_classify_fun")]), match_red, rw([]),
          ])
        })
      }),
    ]))
}

///|
fn prove_cshmgen_cmpu_ne_zero() -> Unit raise {
  let tm = @common.tm
  let vars =
    "∀ ge : Csharpminor_genv, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem, "
  let eval = "csharpminor_eval_expr(ge, e, le, m, "
  let subject = "∀ a : Csharpminor_expr, ∀ n : Word[32], "
  let given = "\{eval}a, Vint(n))"
  let word = "(if integers_eq(n, integers_zero) { integers_zero } else { integers_one })"
  let default_exp = "Csharpminor_Ebinop(Cminor_Ocmpu(Cne), a, cshmgen_make_intconst(integers_zero))"
  let default_goal = "\{eval}\{default_exp}, Vint(\{word}))"
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (rules : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(rules))
  let eval_rules = @bool.conjuncts_rule(thm("csharpminor_eval_expr_rules")).to_array()
  let reduce_match = @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv))
  let reflect_zero = [
    thm("integers_eq_true"),
    @drule.match_mp(thm("integers_eq_false"))(thm("integers_one_not_zero")),
  ]
  let default_name = "cshmgen_make_cmpu_ne_zero_default"
  let default_simp = [
    thm("val_cmpu"), thm("val_cmpu_bool"), thm("val_of_optbool"),
    thm("integers_cmpu"), thm("vtrue"), thm("vfalse"),
  ]
  lemma(default_name, vars + subject + given + " → " + default_goal, seq([
    gens, @tactics.disch_tac,
    @tactics.match_mp_tac(eval_rules[4]),
    @tactics.exists_tac(tm("Vint((n : Word[32]))")),
    @tactics.exists_tac(tm("Vint(integers_zero)")),
    asm_rw([thm("cshmgen_make_intconst_correct"), thm("cminor_eval_binop")]),
    reduce_match, rw(default_simp),
    reduce_match, rw(default_simp),
    @class.asm_cases_tac(tm("integers_eq((n : Word[32]), integers_zero)")),
    asm_rw([]),
  ]))
  let option_rules = [@ind_types.injectivity("option"), @ind_types.distinctness("option")]
  let val_rules = [@ind_types.injectivity("val"), @ind_types.distinctness("val")]
  let result_lemmas = [
    ("val_of_optbool(ob) == Vint(n)", [thm("val_of_optbool")]),
    ("option_map(val_of_bool, ob) == SOME(Vint(n))", [thm("option_map"), thm("val_of_bool")]),
  ].map(row => {
    let (result, rules) = row
    let rules = rules + [thm("vtrue"), thm("vfalse")]
    @tactics.prove(tm("∀ ob : Option[Bool], ∀ n : Word[32], \{result} → \{word} == n"), seq([
      gens, cases_on("ob", "Option[Bool]", "option"),
      rw(rules), reduce_match, rw(rules + option_rules + val_rules),
      @tactics.try_tac(@class.cond_cases_tac),
      rw(option_rules + val_rules),
      strip, subst_vars(),
      asm_rw(reflect_zero),
    ]))
  })
  let cmp_ops = ["val_cmp", "val_cmpu", "val_cmpf", "val_cmpfs", "val_cmpl", "val_cmplu"].map(thm)
  let binop_type = @term_syntax.parse_type("Cminor_binary_operation")
  let binop_cases = @ind_types.cases("cminor_binary_operation")
  let split_operator : @tactics.Tactic = goal => {
    for v in @kernel.frees(goal.1) {
      if @kernel.type_of(v) == binop_type {
        return @tactics.struct_cases_tac(@bool.ispec(v, binop_cases))(goal)
      }
    }
    @tactics.all_tac(goal)
  }
  let binop_result = seq([
    @tactics.disch_then(input => seq([
      @tactics.assume_tac(input),
      @tactics.mp_tac(@simp.once_rewrite_rule(
        @list.List([thm("csharpminor_eval_expr_cases")]),
      )(input)),
    ])),
    rw([@ind_types.injectivity("csharpminor_expr"), @ind_types.distinctness("csharpminor_expr")]),
    strip, subst_vars(),
    @tactics.first_assum(h => {
      let unfold = @simp.rewrite_rule(@list.List([thm("cminor_eval_binop")]))
      let h = @equal.conv_rule(@equal.depth_conv(@ind_types.match_conv), unfold(h))
      let h = @simp.rewrite_rule(@list.List(cmp_ops + option_rules))(h)
      @tactics.first(@list.List(result_lemmas.map(lemma => g => {
        let normalized = @drule.match_mp(lemma)(h)
        @simp.rewrite_tac(@list.List([normalized]))(g)
      })))
    }),
    asm_rw([]),
  ])
  lemma("cshmgen_make_cmpu_ne_zero_correct", vars + subject + given + " → " +
    "\{eval}cshmgen_make_cmpu_ne_zero(a), Vint(\{word}))", seq([
      gens,
      cases_on("a", "Csharpminor_expr", "csharpminor_expr"),
      split_operator,
      rw([thm("cshmgen_make_cmpu_ne_zero")]), reduce_match,
      @tactics.first(@list.List([
        @tactics.match_accept_tac(thm(default_name)),
        binop_result,
      ])),
    ]))
  lemma("cshmgen_make_cmpu_ne_zero_correct_ptr",
    (
      $|\{vars}∀ a : Csharpminor_expr, ∀ b : Positive, ∀ i : Word[64],
      $|\{eval}a, Vptr(b, i)) → !archi_ptr64 → mem_weak_valid_pointer(m, b, integers_unsigned(i)) →
      $|\{eval}cshmgen_make_cmpu_ne_zero(a), vone)
    ), rw([thm("archi_ptr64")]))
  lemma("cshmgen_make_cast_int_correct",
    vars + subject + "∀ sz : Ctypes_intsize, ∀ si : Ctypes_signedness, " +
      given + " → \{eval}cshmgen_make_cast_int(a, sz, si), Vint(cop_cast_int_int(sz, si, n)))",
    seq([
      gens, cases_on("sz", "Ctypes_intsize", "ctypes_intsize"),
      cases_on("si", "Ctypes_signedness", "ctypes_signedness"),
      rw([thm("cshmgen_make_cast_int"), thm("cop_cast_int_int")]), reduce_match, rw([]),
      @tactics.first(@list.List([
        @tactics.match_accept_tac(thm("cshmgen_make_cmpu_ne_zero_correct")),
        seq([
          @tactics.disch_tac,
          @tactics.match_mp_tac(eval_rules[3]),
          @tactics.exists_tac(tm("Vint((n : Word[32]))")),
          asm_rw([thm("cminor_eval_unop")]), reduce_match,
          rw([thm("val_zero_ext"), thm("val_sign_ext")]), reduce_match, rw([]),
        ]),
      ])),
    ]))
}
