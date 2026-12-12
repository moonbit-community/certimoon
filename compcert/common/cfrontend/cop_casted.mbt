// Cop.v, VAL_CASTED and val_casted_has_argtype. See cop.mbt for the license.

///|
fn define_cop_val_casted() -> Unit raise {
  csem_relation("cop_val_casted", "(Val, Ctypes_type) -> Bool", [
    "∀ sz : Ctypes_intsize, ∀ si : Ctypes_signedness, ∀ a : Ctypes_attr, ∀ n : Word[32], cop_cast_int_int(sz, si, n) == n → cop_val_casted(Vint(n), Ctypes_Tint(sz, si, a))",
    "∀ a : Ctypes_attr, ∀ n : Word[64], cop_val_casted(Vfloat(n), Ctypes_Tfloat(Ctypes_F64, a))",
    "∀ a : Ctypes_attr, ∀ n : Word[32], cop_val_casted(Vsingle(n), Ctypes_Tfloat(Ctypes_F32, a))",
    "∀ si : Ctypes_signedness, ∀ a : Ctypes_attr, ∀ n : Word[64], cop_val_casted(Vlong(n), Ctypes_Tlong(si, a))",
    "∀ b : Positive, ∀ ofs : Word[64], ∀ ty : Ctypes_type, ∀ a : Ctypes_attr, cop_val_casted(Vptr(b, ofs), Ctypes_Tpointer(ty, a))",
    "∀ n : Word[32], ∀ ty : Ctypes_type, ∀ a : Ctypes_attr, !archi_ptr64 → cop_val_casted(Vint(n), Ctypes_Tpointer(ty, a))",
    "∀ b : Positive, ∀ ofs : Word[64], ∀ si : Ctypes_signedness, ∀ a : Ctypes_attr, !archi_ptr64 → cop_val_casted(Vptr(b, ofs), Ctypes_Tint(Ctypes_I32, si, a))",
    "∀ n : Word[64], ∀ ty : Ctypes_type, ∀ a : Ctypes_attr, archi_ptr64 → cop_val_casted(Vlong(n), Ctypes_Tpointer(ty, a))",
    "∀ b : Positive, ∀ ofs : Word[64], ∀ si : Ctypes_signedness, ∀ a : Ctypes_attr, archi_ptr64 → cop_val_casted(Vptr(b, ofs), Ctypes_Tlong(si, a))",
    "∀ id : Positive, ∀ a : Ctypes_attr, ∀ b : Positive, ∀ ofs : Word[64], cop_val_casted(Vptr(b, ofs), Ctypes_Tstruct(id, a))",
    "∀ id : Positive, ∀ a : Ctypes_attr, ∀ b : Positive, ∀ ofs : Word[64], cop_val_casted(Vptr(b, ofs), Ctypes_Tunion(id, a))",
    "∀ v : Val, cop_val_casted(v, Ctypes_Tvoid)",
  ])
}

///|
fn cop_cases_on_type(term : String) -> @tactics.Tactic raise {
  // The nested datatype's other cases are those of the argument list.
  @tactics.struct_cases_tac(@bool.ispec(tm(term), @bool.conjunct1(@ind_types.cases("ctypes_type"))))
}

///|
// The scalar constructor fields left by a case split on Ctypes_type.
fn cop_split_scalar_fields() -> @tactics.Tactic raise {
  let fields = ["Ctypes_intsize", "Ctypes_signedness", "Ctypes_floatsize"]
  let split = fields.map(name => {
    let cases = @ind_types.cases(name.to_lower())
    let ty = @term_syntax.parse_type(name)
    fn(goal : @tactics.Goal) raise {
      for v in @kernel.frees(goal.1) {
        if @kernel.type_of(v) == ty {
          return @tactics.struct_cases_tac(@bool.ispec(v, cases))(goal)
        }
      }
      raise Failure("no scalar field of type " + name)
    }
  })
  @tactics.repeat_tac(@tactics.first(@list.List(split)))
}

///|
fn cop_finish_int_extensions() -> @tactics.Tactic raise {
  let sign_idem = thm("integers_sign_ext_idem")
  let zero_idem = thm("integers_zero_ext_idem")
  let rewrite = [8, 16].fold(init=[], (rules, bits) => {
    let n = tm("int_of_num(\{bits})")
    let pos = @int.int_arith(tm("int_of_num(0) < int_of_num(\{bits})"))
    let nonneg = @int.int_arith(tm("int_of_num(0) <= int_of_num(\{bits})"))
    let x = tm("(x : Word[N])")
    rules + [
      @bool.gen(x, @bool.mp(@bool.spec(x, @bool.spec(n, sign_idem)), pos)),
      @bool.gen(x, @bool.mp(@bool.spec(x, @bool.spec(n, zero_idem)), nonneg)),
    ]
  })
  rw(rewrite)
}

///|
fn prove_cop_casted() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let match_cases = @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv))
  let cast = thm("cop_cast_int_int")
  let arch = thm("archi_ptr64")
  let zero_one = [
    thm("integers_eq_true"),
    @drule.match_mp(thm("integers_eq_false"))(thm("integers_one_not_zero")),
  ]
  lemma(
    "cop_cast_int_int_idem",
    "∀ sz : Ctypes_intsize, ∀ sg : Ctypes_signedness, ∀ i : Word[32], cop_cast_int_int(sz, sg, cop_cast_int_int(sz, sg, i)) == cop_cast_int_int(sz, sg, i)",
    seq([
      gens,
      cop_split_scalar_fields(),
      rw([cast]),
      match_cases,
      cop_finish_int_extensions(),
      @class.asm_cases_tac(tm("integers_eq((i : Word[32]), integers_zero)")),
      asm_rw(zero_one),
    ]),
  )
  lemma(
    "cop_val_casted_has_argtype",
    "∀ v : Val, ∀ ty : Ctypes_type, cop_val_casted(v, ty) → val_has_argtype(v, ctypes_argtype_of_type(ty))",
    seq([
      @tactics.match_mp_tac(thm("cop_val_casted_induct")),
      @tactics.repeat_tac(@tactics.conj_tac),
      gens,
      cop_split_scalar_fields(),
      rw([thm("ctypes_argtype_of_type"), thm("val_has_argtype"), cast, arch]),
      match_cases,
      rw([]),
      @tactics.try_tac(@class.cond_cases_tac),
      @tactics.try_tac(@tactics.disch_tac),
      asm_rw([]),
      @tactics.first_assum(h => @tactics.accept_tac(@equal.gsym(h))),
    ]),
  )
}

///|
// The partial float conversions are the option-valued scrutinees remaining
// after the source type, destination type and value have been exposed.
fn cop_split_float_conversion() -> @tactics.Tactic {
  let conversions = [
    "cop_cast_float_int", "cop_cast_single_int",
    "cop_cast_float_long", "cop_cast_single_long",
  ]
  fn find(t : @kernel.Term) -> @kernel.Term? {
    match t {
      Comb(Comb(Const(name, _), _), _) if conversions.contains(name) => Some(t)
      Comb(f, x) => match find(f) {
        Some(t) => Some(t)
        None => find(x)
      }
      Abs(_, body) => find(body)
      _ => None
    }
  }
  fn(goal : @tactics.Goal) raise {
    guard find(goal.1) is Some(t) else {
      raise Failure("no partial float conversion to split")
    }
    @tactics.struct_cases_tac(@bool.ispec(t, @ind_types.cases("option")))(goal)
  }
}

///|
fn prove_cop_cast_val_is_casted() -> Unit raise {
  // Some compiled match arms expose a unique-result guard. Discharge
  // that guard and unwind the constructor equations before inverting SOME.
  let unique = @tactics.prove(
    tm("∀ a : A, existsunique((x : A) => x == a)"),
    seq([rw([@bool.thm("EXISTS_UNIQUE_DEF")]), meson([])]),
  )
  let reductions = [
    thm("archi_ptr64"), thm("vone"), unique, @class.thm("SELECT_REFL"),
  ]
  for ty in ["ctypes_type", "ctypes_intsize", "ctypes_floatsize", "val", "option"] {
    reductions.push(@ind_types.distinctness(ty))
  }
  reductions.push(@ind_types.injectivity("val"))
  reductions.push(@ind_types.injectivity("option"))
  let rewrite = @simp.rewrite_conv(@list.List(reductions))
  let match_cases = @tactics.conv_tac(@equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(rewrite),
    @equal.changed_conv(@ind_types.unwind_conv),
    @ind_types.match_conv,
  ]))))
  let rules = @bool.conjuncts_rule(thm("cop_val_casted_rules")).to_array()
  let arch = thm("archi_ptr64")
  let introduce = @tactics.first(@list.List(rules.mapi((i, rule) =>
    if [0, 5, 6, 7, 8].contains(i) {
      @tactics.match_mp_tac(rule)
    } else {
      @tactics.match_accept_tac(rule)
    }
  )))
  let invert_result = seq([
    rw([@ind_types.injectivity("option"), @ind_types.distinctness("option")]),
    @tactics.disch_then(h => @tactics.subst1_tac(@equal.gsym(h))),
  ])
  lemma(
    "cop_cast_val_is_casted",
    "∀ v : Val, ∀ ty : Ctypes_type, ∀ ty' : Ctypes_type, ∀ v' : Val, ∀ m : Mem, cop_sem_cast(v, ty, ty', m) == SOME(v') → cop_val_casted(v', ty')",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      cop_cases_on_type("(ty' : Ctypes_type)"),
      cop_cases_on_type("(ty : Ctypes_type)"),
      cop_split_scalar_fields(),
      cases_on("(v : Val)", "val"),
      rw([thm("cop_sem_cast"), thm("cop_classify_cast")]),
      match_cases,
      @tactics.try_tac(seq([cop_split_float_conversion(), match_cases])),
      @tactics.try_tac(@class.cond_cases_tac),
      invert_result,
      introduce,
      rw([thm("cop_cast_int_int_idem"), arch]),
      rw([thm("cop_cast_int_int")]),
      match_cases,
      rw([
        thm("integers_eq_true"),
        @drule.match_mp(thm("integers_eq_false"))(thm("integers_one_not_zero")),
      ]),
    ]),
  )
}
