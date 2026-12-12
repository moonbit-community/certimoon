// Cshmgenproof.v, pointer addition and subtraction.
// See cshmgenproof.mbt for the license.
// The two pointer-addition lemmas are the local assertions A and B in Coq.
// The pointer-difference lemma evaluates the division after the range check.

///|
fn prove_cshmgen_pointer_add() -> Unit raise {
  let small = "ctypes_prog_comp_env((cunit : Clight_program))"
  let large = "ctypes_prog_comp_env((prog : Clight_program))"
  let context = "∀ cunit : Clight_program, ∀ prog : Clight_program, ∀ ge : Csharpminor_genv, "
  let link = "ctypes_linkorder_program(cunit, prog)"
  let typ = "∀ ty : Ctypes_type, "
  let eval = "csharpminor_eval_expr(ge, e, le, m, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let reductions = [
    "archi_ptr64", "cop_ptrofs_of_int", "cop_cast_int_long",
    "ptrofs_of_ints", "ptrofs_of_intu", "ptrofs_of_int", "ptrofs_of_int64", "integers_repr_unsigned",
    "cminor_eval_binop", "cminor_eval_unop", "csharpminor_eval_constant",
    "val_addl", "val_mull", "val_longofint", "val_longofintu",
    "cshmgen_make_longconst", "cshmgen_make_longofint",
  ].map(thm)
  let inject = [@ind_types.distinctness("res"), @ind_types.injectivity("res"),
    @ind_types.distinctness("option"), @ind_types.injectivity("option")]
  let normalize = @simp.rewrite_conv(@list.List(reductions + inject + [
    @ind_types.distinctness("val"), @ind_types.injectivity("val"),
    @theorems.thm("EXISTS_UNIQUE_REFL"), @class.thm("SELECT_REFL"),
  ]))
  let reduce = @tactics.conv_tac(@equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(normalize),
    @equal.changed_conv(@ind_types.unwind_conv),
    @ind_types.match_conv,
    @equal.beta_conv,
  ]))))
  let transport_size = @tactics.first_assum(h => {
    let loc = @drule.match_mp(thm("cshmgen_transl_sizeof"))(h)
    @tactics.first_assum(h => @tactics.assume_tac(@drule.match_mp(loc)(h)))
  })
  let common = (
    #|∀ a : Csharpminor_expr, ∀ b : Csharpminor_expr, ∀ c : Csharpminor_expr,
    #|∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem,
    #|∀ va : Val, ∀ vb : Val, ∀ v : Val,
  )
  for scalar in ["int", "long"] {
    let name = "cshmgen_make_add_ptr_" + scalar
    let sem = "cop_sem_add_ptr_" + scalar
    let signed = if scalar == "int" { "∀ si : Ctypes_signedness, " } else { "" }
    let args = if scalar == "int" { "ty, si" } else { "ty" }
    let sign_cases = if scalar == "int" {
      cases_on("si", "Ctypes_signedness", "ctypes_signedness")
    } else { @tactics.all_tac }
    lemma(
      name + "_correct",
      (
        $|\{context} \{link} → (\{typ}\{signed}\{common}
        $|\{name}(\{small}, \{args}, a, b) == OK(c) →
        $|\{eval}a, va) → \{eval}b, vb) →
        $|\{sem}(\{large}, \{args}, va, vb) == SOME(v) → \{eval}c, v))
      ),
      seq([
        gens, @tactics.disch_tac, gens, sign_cases,
        cases_on("va", "Val", "val"), cases_on("vb", "Val", "val"),
        rw([thm(name), thm(sem)]), reduce, rw(inject),
        @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(thm("bind_inversion"))(h))),
        rw([thm("archi_ptr64")] + inject), strip,
        transport_size, subst_vars(), asm_rw([]),
        cshmgen_eval_constructed(reductions),
      ]),
    )
  }
}

///|
fn prove_cshmgen_add() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ctx = "∀ cunit : Clight_program, ∀ prog : Clight_program, ∀ ge : Csharpminor_genv, "
  let small = "ctypes_prog_comp_env((cunit : Clight_program))"
  let large = "ctypes_prog_comp_env((prog : Clight_program))"
  let bin = thm("cshmgen_binary_constructor_correct")
  let add = thm("cshmgen_make_add")
  let sem = thm("cop_sem_add")
  let arithmetic = @bool.ispecl(@list.List([
    tm("(ge : Csharpminor_genv)"),
    tm("(sg : Ctypes_signedness) => (x : Word[32]) => (y : Word[32]) => SOME(Vint(integers_add(x, y)))"),
    tm("(sg : Ctypes_signedness) => (x : Word[64]) => (y : Word[64]) => SOME(Vlong(integers_add(x, y)))"),
    tm("(x : Word[64]) => (y : Word[64]) => SOME(Vfloat(float_add(x, y)))"),
    tm("(x : Word[32]) => (y : Word[32]) => SOME(Vsingle(float32_add(x, y)))"),
    tm("Cminor_Oadd"), tm("Cminor_Oadd"), tm("Cminor_Oaddf"),
    tm("Cminor_Oaddfs"), tm("Cminor_Oaddl"), tm("Cminor_Oaddl"),
  ]), thm("cshmgen_make_binarith_correct"))
  let arith = @simp.rewrite_rule(@list.List([
    bin, thm("cminor_eval_binop"), thm("val_add"), thm("val_addl"),
    thm("val_addf"), thm("val_addfs"),
  ]))(arithmetic)
  let matches = @equal.depth_conv(@ind_types.match_conv)
  let arith = @equal.conv_rule(matches, arith)
  let arith = @simp.rewrite_rule(@list.List([thm("cminor_eval_binop"), thm("val_add"), thm("val_addl"), thm("val_addf"), thm("val_addfs")]))(arith)
  let arith = @equal.conv_rule(matches, arith)
  let arith = @simp.rewrite_rule(@list.List([]))(arith)
  let apply_arithmetic = @tactics.first_assum(sem => {
    let rule = @drule.match_mp(arith)(sem)
    @tactics.first_assum(make => {
      let rule = @drule.match_mp(rule)(make)
      @tactics.first_assum(left => {
        let rule = @drule.match_mp(rule)(left)
        @tactics.first_assum(right => @tactics.accept_tac(@drule.match_mp(rule)(right)))
      })
    })
  })
  let apply_pointer = (kind : String) => @tactics.first_assum(link => {
    let rule = @bool.specl(@list.List([
      tm("(cunit : Clight_program)"), tm("(prog : Clight_program)"), tm("(ge : Csharpminor_genv)"),
    ]), thm("cshmgen_make_add_ptr_" + kind + "_correct"))
    let rule = @bool.mp(rule, link)
    @tactics.first_assum(make => {
      let rule = @drule.match_mp(rule)(make)
      @tactics.first_assum(left => {
        let rule = @drule.match_mp(rule)(left)
        @tactics.first_assum(right => {
          let rule = @drule.match_mp(rule)(right)
          @tactics.first_assum(sem => @tactics.accept_tac(@drule.match_mp(rule)(sem)))
        })
      })
    })
  })
  let complete = (t : @tactics.Tactic) => (goal : @tactics.Goal) => {
    let result = t(goal)
    guard result.1.is_empty() else { raise Failure("premises remain") }
    result
  }
  lemma("cshmgen_make_add_correct",
    "\{ctx} ctypes_linkorder_program(cunit, prog) → cshmgen_binary_constructor_correct(ge, cshmgen_make_add(\{small}), cop_sem_add(\{large}))",
    seq([
      rw([bin]), gens, @tactics.disch_tac, gens, rw([add, sem]),
      @tactics.struct_cases_tac(@bool.ispec(
        tm("cop_classify_add((tya : Ctypes_type), (tyb : Ctypes_type))"),
        @ind_types.cases("cop_classify_add_cases"),
      )),
      @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv)),
      rw([]), @tactics.repeat_tac(@tactics.disch_tac),
      @tactics.first(@list.List([
        complete(apply_pointer("int")), complete(apply_pointer("long")), complete(apply_arithmetic),
      ])),
    ]))
}

///|
fn prove_cshmgen_pointer_difference() -> Unit raise {
  let tm = @common.tm
  let max = "zdiv(two_power_nat(64), int_of_num(2)) - int_of_num(1)"
  let sz = "(sz : Int)"
  let z = "(integers_repr(sz) : Word[64])"
  let sign = "integers_signed(\{z})"
  let quant = "∀ ge : Csharpminor_genv, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem, "
  let eval = "csharpminor_eval_expr(ge, e, le, m, "
  let left = "∀ a : Csharpminor_expr, ∀ b : Csharpminor_expr, ∀ block : Positive, ∀ x : Word[64], ∀ y : Word[64], ∀ sz : Int,"
  let expr = "Csharpminor_Ebinop(Cminor_Odivl, Csharpminor_Ebinop(Cminor_Osubl, a, b), cshmgen_make_longconst(\{z}))"
  let value = "Vlong(integers_divs(integers_sub(x, y), \{z}))"
  let sign_range = "int_of_num(0) < \{sz} && \{sz} <= \{max}"
  let signed = thm("integers_signed_repr")
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let norm = seq([
    rw([@words.thm("DIMINDEX_64"), thm("two_power_nat_two_p"), thm("two_p_num")]),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    @tactics.conv_tac(@int.int_reduce_conv),
  ])
  let arith = seq([
    @tactics.repeat_tac(@tactics.pop_assum(h => @tactics.mp_tac(h))),
    norm, @int.int_arith_tac,
  ])
  let have = (s : String, t : @tactics.Tactic) =>
    @tactics.thenl(@tactics.subgoal_then(tm(s), h => @tactics.assume_tac(h)), @list.List([t, @tactics.all_tac]))
  let is_pos = have("\{sign} == \{sz}", seq([@tactics.match_mp_tac(signed), arith]))
  let no_guard = (constant : String, fact : String) =>
    have("!integers_eq(\{z}, (integers_\{constant} : Word[64]))", seq([
      rw([thm("integers_eq_signed")]),
      asm_rw([thm(fact)]), arith,
    ]))
  let semantics = [
    "cminor_eval_binop", "csharpminor_eval_constant",
    "cshmgen_make_longconst", "val_subl", "val_divls", "archi_ptr64",
    "ptrofs_to_int64", "integers_repr_unsigned",
  ].map(thm)
  lemma("cshmgen_eval_pointer_difference",
    (
      $|\{quant} \{left} \{sign_range} →
      $|\{eval} a, Vptr(block, x)) → \{eval} b, Vptr(block, y)) →
      $|\{eval} \{expr}, \{value})
    ),
    seq([
      gens, strip, is_pos, no_guard("zero", "integers_signed_zero"),
      no_guard("mone", "integers_signed_mone"),
      cshmgen_eval_constructed(semantics),
    ]))
}

///|
fn prove_cshmgen_sub() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let ctx = "∀ cunit : Clight_program, ∀ prog : Clight_program, ∀ ge : Csharpminor_genv, "
  let small = "ctypes_prog_comp_env((cunit : Clight_program))"
  let large = "ctypes_prog_comp_env((prog : Clight_program))"
  let bin = thm("cshmgen_binary_constructor_correct")
  let arithmetic = @bool.ispecl(@list.List([
    tm("(ge : Csharpminor_genv)"),
    tm("(sg : Ctypes_signedness) => (x : Word[32]) => (y : Word[32]) => SOME(Vint(integers_sub(x, y)))"),
    tm("(sg : Ctypes_signedness) => (x : Word[64]) => (y : Word[64]) => SOME(Vlong(integers_sub(x, y)))"),
    tm("(x : Word[64]) => (y : Word[64]) => SOME(Vfloat(float_sub(x, y)))"),
    tm("(x : Word[32]) => (y : Word[32]) => SOME(Vsingle(float32_sub(x, y)))"),
    tm("Cminor_Osub"), tm("Cminor_Osub"), tm("Cminor_Osubf"),
    tm("Cminor_Osubfs"), tm("Cminor_Osubl"), tm("Cminor_Osubl"),
  ]), thm("cshmgen_make_binarith_correct"))
  let arith = @simp.rewrite_rule(@list.List([
    bin, thm("cminor_eval_binop"), thm("val_sub"), thm("val_subl"),
    thm("val_subf"), thm("val_subfs"),
  ]))(arithmetic)
  let matches = @equal.depth_conv(@ind_types.match_conv)
  let arith = @equal.conv_rule(matches, arith)
  let arith = @simp.rewrite_rule(@list.List([thm("cminor_eval_binop"), thm("val_sub"), thm("val_subl"), thm("val_subf"), thm("val_subfs")]))(arith)
  let arith = @equal.conv_rule(matches, arith)
  let arith = @simp.rewrite_rule(@list.List([]))(arith)
  let apply_arithmetic = @tactics.first_assum(sem => {
    let rule = @drule.match_mp(arith)(sem)
    @tactics.first_assum(make => {
      let rule = @drule.match_mp(rule)(make)
      @tactics.first_assum(left => {
        let rule = @drule.match_mp(rule)(left)
        @tactics.first_assum(right => @tactics.accept_tac(@drule.match_mp(rule)(right)))
      })
    })
  })
  let options = [@ind_types.distinctness("option"), @ind_types.injectivity("option")]
  let res = [@ind_types.distinctness("res"), @ind_types.injectivity("res")]
  let eval = [
    "archi_ptr64", "cop_ptrofs_of_int", "cop_cast_int_long",
    "ptrofs_of_ints", "ptrofs_of_intu", "ptrofs_of_int", "ptrofs_of_int64", "integers_repr_unsigned",
    "cminor_eval_binop", "cminor_eval_unop", "csharpminor_eval_constant",
    "val_subl", "val_mull", "val_longofint", "val_longofintu",
    "cshmgen_make_longconst", "cshmgen_make_longofint", "vptrofs", "ptrofs_to_int64",
  ].map(thm)
  let normal_rules = eval + res + options + [
    @ind_types.distinctness("val"), @ind_types.injectivity("val"),
    @theorems.thm("EXISTS_UNIQUE_REFL"), @class.thm("SELECT_REFL"),
  ]
  let normal = @simp.rewrite_conv(@list.List(normal_rules))
  let reduce = @tactics.conv_tac(@equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(normal), @equal.changed_conv(@ind_types.unwind_conv),
    @ind_types.match_conv, @equal.beta_conv,
  ]))))
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let transport_size = @tactics.first_assum(h => {
    let loc = @drule.match_mp(thm("cshmgen_transl_sizeof"))(h)
    @tactics.first_assum(h => @tactics.assume_tac(@drule.match_mp(loc)(h)))
  })
  let signed = @term_syntax.parse_type("Ctypes_signedness")
  let split_sign : @tactics.Tactic = goal => {
    for v in @kernel.frees(goal.1) {
      if @kernel.type_of(v) == signed {
        return @tactics.struct_cases_tac(@bool.ispec(v, @ind_types.cases("ctypes_signedness")))(goal)
      }
    }
    @tactics.all_tac(goal)
  }
  let invert_make =
    @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(thm("bind_inversion"))(h)))
  let difference = @simp.rewrite_rule(@list.List(eval))(thm("cshmgen_eval_pointer_difference"))
  let pointer_cases = (different : Bool) => seq([
    split_sign, cases_on("va", "Val", "val"), cases_on("vb", "Val", "val"),
    reduce, rw(normal_rules),
    @tactics.repeat_tac(@class.cond_cases_tac), asm_rw(options),
    @tactics.disch_tac, invert_make, rw([thm("archi_ptr64")] + res),
    strip, transport_size, subst_vars(), asm_rw(eval),
    if different {
      seq([
        @tactics.match_mp_tac(@simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))(difference)),
        asm_rw([]),
        @tactics.first_assum(h => {
          let (head, args) = @basics.strip_comb(@kernel.concl(h))
          guard head is Const("csharpminor_eval_expr", _) &&
            args.to_array()[5] is Comb(Comb(Const("Vptr", _), block), _) else {
            raise Failure("expected an operand evaluating to a pointer")
          }
          @tactics.exists_tac(block)
        }),
        asm_rw([]),
      ])
    } else {
      cshmgen_eval_constructed(eval)
    },
  ])
  let classify = @bool.ispec(
    tm("cop_classify_sub((tya : Ctypes_type), (tyb : Ctypes_type))"),
    @ind_types.cases("cop_classify_sub_cases"),
  )
  let matches = @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv))
  lemma("cshmgen_make_sub_correct",
    "\{ctx} ctypes_linkorder_program(cunit, prog) → cshmgen_binary_constructor_correct(ge, cshmgen_make_sub(\{small}), cop_sem_sub(\{large}))",
    seq([
      rw([bin]), gens, @tactics.disch_tac, gens, rw([thm("cshmgen_make_sub"), thm("cop_sem_sub")]),
      @tactics.thenl(@tactics.struct_cases_tac(classify), @list.List([
        pointer_cases(false), pointer_cases(true), pointer_cases(false),
        seq([
          matches, rw([]), strip,
          apply_arithmetic,
        ]),
      ])),
    ]))
}
