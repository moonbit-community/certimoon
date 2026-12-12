// Cshmgenproof.v, evaluation of casts. See cshmgenproof.mbt for the license.

///|
fn cshmgen_eval_constructed(rewrites : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  let tm = @common.tm
  let eval_rules = @bool.conjuncts_rule(thm("csharpminor_eval_expr_rules")).to_array()
  let application = (name : String, args : Array[@kernel.Term]) =>
    @basics.list_mk_comb(tm(name), @list.List(args))
  fn(goal : @tactics.Goal) raise {
    let (assumptions, target) = goal
    let (_, parameters) = @basics.strip_comb(target)
    let parameters = parameters.to_array()
    let env = parameters[:4].to_owned()
    let expression = parameters[4]
    let rewrite = @simp.rewrite_conv(@list.List(assumptions.map(pair => pair.1).to_array() + rewrites))
    let reduce = @equal.top_depth_conv(@equal.first_conv(@list.List([
      @equal.changed_conv(rewrite),
      @equal.changed_conv(@ind_types.unwind_conv),
      @ind_types.match_conv,
      @equal.beta_conv,
    ])))
    let unfold = reduce(expression)
    let expression = @equal.rhs(@kernel.concl(unfold))
    // The two operand evaluations supply the values used to instantiate
    // the constructor rule. In particular, no search invents an operand.
    fn eval(e : @kernel.Term) -> (@kernel.Thm, @kernel.Term) raise {
      for pair in assumptions {
        let h = pair.1
        let (head, args) = @basics.strip_comb(@kernel.concl(h))
        if head is Const("csharpminor_eval_expr", _) {
          let args = args.to_array()
          if @basics.aconv(args[4], e) {
            return (h, args[5])
          }
        }
      }
      let (head, args) = @basics.strip_comb(e)
      let args = args.to_array()
      let (rule, fields, premises, sem) = match head {
        Const("Csharpminor_Econst", _) =>
          (2, args, [], application("csharpminor_eval_constant", args))
        Const("Csharpminor_Eunop", _) => {
          let (operand, value) = eval(args[1])
          (3, args + [value], [operand], application("cminor_eval_unop", [args[0], value]))
        }
        Const("Csharpminor_Ebinop", _) => {
          let (left, lv) = eval(args[1])
          let (right, rv) = eval(args[2])
          (4, args + [lv, rv], [left, right], application("cminor_eval_binop", [args[0], lv, rv, env[3]]))
        }
        Const("Csharpminor_Eload", _) => {
          let (address, value) = eval(args[1])
          (5, args + [value], [address], application("mem_loadv", [args[0], env[3], value]))
        }
        _ => raise Failure("no operand evaluation for " + @common.show(e))
      }
      let result = reduce(sem)
      let value = match @equal.rhs(@kernel.concl(result)) {
        Comb(Const("SOME", _), v) => v
        t => raise Failure("semantic result still needs inversion: " + @common.show(t))
      }
      let intro = @bool.specl(@list.List(env + fields + [value]), eval_rules[rule])
      (@bool.mp(intro, unusedglob_conjoin(premises + [result])), value)
    }
    let (evaluates, _) = eval(expression)
    let value_eq = reduce(parameters[5])
    seq([rw([unfold, value_eq]), @tactics.accept_tac(evaluates)])(goal)
  }
}

///|
fn cshmgen_weak_valid_pointer() -> @kernel.Thm raise {
  @tactics.prove(
    @common.tm("∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, val_weak_valid_ptr(mem_valid_pointer(m), b, ofs) == mem_weak_valid_pointer(m, b, ofs)"),
    rw([thm("val_weak_valid_ptr"), thm("mem_weak_valid_pointer_spec")]),
  )
}

///|
fn prove_cshmgen_cast() -> Unit raise {
  let tm = @common.tm
  let vars = "∀ ge : Csharpminor_genv, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem, "
  let eval = "csharpminor_eval_expr(ge, e, le, m, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let options = @ind_types.cases("option")
  let conversions = [
    "float_to_int", "float_to_intu", "float32_to_int", "float32_to_intu",
    "float_to_long", "float_to_longu", "float32_to_long", "float32_to_longu",
  ]
  fn conversion(t : @kernel.Term) -> @kernel.Term? {
    match t {
      Comb(Const(name, _), _) if conversions.contains(name) => Some(t)
      Comb(f, x) => match conversion(f) { Some(t) => Some(t); None => conversion(x) }
      Abs(_, body) => conversion(body)
      _ => None
    }
  }
  let invert_conversion : @tactics.Tactic = goal => {
    guard conversion(goal.1) is Some(scrutinee) else {
      raise Failure("no partial conversion to invert")
    }
    @tactics.strip_assume_tac(@bool.ispec(scrutinee, options))(goal)
  }
  let sign = @term_syntax.parse_type("Ctypes_signedness")
  let signs = @ind_types.cases("ctypes_signedness")
  let split_sign : @tactics.Tactic = goal => {
    for v in @kernel.frees(goal.1) {
      if @kernel.type_of(v) == sign {
        return @tactics.struct_cases_tac(@bool.ispec(v, signs))(goal)
      }
    }
    @tactics.all_tac(goal)
  }
  let classify = "cop_classify_cast((ty1 : Ctypes_type), (ty2 : Ctypes_type))"
  let casts = [
    "floatofint", "singleofint", "intoffloat", "intofsingle", "longofint",
    "floatoflong", "singleoflong", "longoffloat", "longofsingle",
    "singleoffloat", "floatofsingle",
  ]
  let casts_def = [
    "cop_cast_int_float", "cop_cast_int_single", "cop_cast_float_int",
    "cop_cast_single_int", "cop_cast_long_float", "cop_cast_long_single",
    "cop_cast_float_long", "cop_cast_single_long", "cop_cast_int_long", "archi_ptr64", "vone",
  ].map(thm)
  let weak_valid = cshmgen_weak_valid_pointer()
  let eval_ops = [
    "cminor_eval_unop", "cminor_eval_binop", "csharpminor_eval_constant",
    "cshmgen_make_floatconst", "cshmgen_make_singleconst", "cshmgen_make_longconst",
    "val_intuoffloat", "val_intuofsingle", "val_longofintu", "val_floatoflongu",
    "val_singleoflongu", "val_longuoffloat", "val_longuofsingle",
    "val_floatofintu", "val_singleofintu", "option_map",
    "val_cmplu", "val_cmplu_bool", "val_of_bool", "val_of_optbool", "val_cmpf",
    "val_cmpfs", "val_cmpf_bool", "val_cmpfs_bool", "vtrue", "vfalse",
    "integers_cmpu", "integers_eq_true", "val_cmp_different_blocks", "float_cmp_ne_eq",
    "float32_cmp_ne_eq", "val_loword", "int64_loword",
  ].map(thm) + casts.map(name => thm("val_" + name)) +
    casts.map(name => thm("cshmgen_make_" + name)) + casts_def + [weak_valid]
  let discr = [@ind_types.distinctness("option"), @ind_types.injectivity("option"),
    @ind_types.distinctness("res"), @ind_types.injectivity("res")]
  let match_rewrite = @simp.rewrite_conv(@list.List(
    discr + casts_def + [@theorems.thm("EXISTS_UNIQUE_REFL"), @class.thm("SELECT_REFL"),
      @ind_types.distinctness("val"), @ind_types.injectivity("val")],
  ))
  let reduce_match = @tactics.conv_tac(@equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(match_rewrite),
    @equal.changed_conv(@ind_types.unwind_conv),
    @ind_types.match_conv,
  ]))))
  let except_cmp : @tactics.Tactic = goal => {
    let simplify = @simp.rewrite_rule(goal.0.map(pair => pair.1))
    @tactics.first_assum(h =>
      @tactics.accept_tac(simplify(@drule.match_mp(thm("cshmgen_make_cmpu_ne_zero_correct"))(h))),
    )(goal)
  }
  let constructed = cshmgen_eval_constructed(eval_ops)
  let finish = @tactics.first(@list.List([
    @tactics.first_assum(h => @tactics.accept_tac(h)),
    except_cmp,
    seq([@tactics.match_mp_tac(thm("cshmgen_make_cast_int_correct")), constructed]),
    constructed,
  ]))
  lemma(
    "cshmgen_make_cast_correct",
    (
      $|\{vars}∀ a : Csharpminor_expr, ∀ b : Csharpminor_expr, ∀ v : Val,
      $|∀ ty1 : Ctypes_type, ∀ ty2 : Ctypes_type, ∀ v' : Val,
      $|cshmgen_make_cast(ty1, ty2, a) == OK(b) → \{eval}a, v) →
      $|cop_sem_cast(v, ty1, ty2, m) == SOME(v') → \{eval}b, v')
    ),
    seq([
      gens, rw([thm("cshmgen_make_cast"), thm("cop_sem_cast")]),
      @tactics.struct_cases_tac(@bool.ispec(tm(classify), @ind_types.cases("cop_classify_cast_cases"))),
      split_sign, cases_on("v", "Val", "val"), reduce_match, rw(discr),
      @tactics.try_tac(seq([invert_conversion, asm_rw([]), reduce_match, rw(discr)])),
      @tactics.repeat_tac(@class.cond_cases_tac),
      asm_rw(discr), strip, subst_vars(),
      finish,
    ]),
  )
}
