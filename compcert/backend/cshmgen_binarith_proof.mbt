// Cshmgenproof.v, arithmetic constructor contracts and operand casts.
// See cshmgenproof.mbt for the license.

///|
fn define_cshmgen_constructor_correct() -> Unit raise {
  let make = "(Csharpminor_expr, Ctypes_type, Csharpminor_expr, Ctypes_type) -> Res[Csharpminor_expr]"
  let sem_args = "Val, Ctypes_type, Val, Ctypes_type"
  let inputs = "∀ a : Csharpminor_expr, ∀ tya : Ctypes_type, ∀ b : Csharpminor_expr, ∀ tyb : Ctypes_type, ∀ c : Csharpminor_expr, ∀ va : Val, ∀ vb : Val, ∀ v : Val, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem,"
  let eval = "csharpminor_eval_expr(ge, e, le, m,"
  for (name, types, arguments) in [
    ("binary", sem_args + ", Mem", "va, tya, vb, tyb, m"),
    ("shift", sem_args, "va, tya, vb, tyb"),
  ] {
    let name = "cshmgen_\{name}_constructor_correct"
    def(name, (
      $|∀ ge : Csharpminor_genv, ∀ make : \{make}, ∀ sem : (\{types}) -> Option[Val],
      $|\{name}(ge, make, sem) == (\{inputs}
      $|  sem(\{arguments}) == SOME(v) → make(a, tya, b, tyb) == OK(c) →
      $|  \{eval} a, va) → \{eval} b, vb) → \{eval} c, v))
    ))
  }
}

///|
fn prove_cshmgen_binarith() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let opts = @ind_types.cases("option")
  let results = @ind_types.cases("res")
  let classes = @ind_types.cases("cop_binarith_cases")
  let sign = @term_syntax.parse_type("Ctypes_signedness")
  let signs = @ind_types.cases("ctypes_signedness")
  let val = @term_syntax.parse_type("Val")
  let vals = @ind_types.cases("val")
  let rel = thm("cshmgen_binary_constructor_correct")
  let classifier = "cop_classify_binarith((tya : Ctypes_type), (tyb : Ctypes_type))"
  let ty = "cop_binarith_type(\{classifier})"
  let left_make = tm("cshmgen_make_cast(tya, \{ty}, (a : Csharpminor_expr))")
  let right_make = tm("cshmgen_make_cast(tyb, \{ty}, (b : Csharpminor_expr))")
  let left_sem = tm("cop_sem_cast((va : Val), tya, \{ty}, (m : Mem))")
  let right_sem = tm("cop_sem_cast((vb : Val), tyb, \{ty}, (m : Mem))")
  let inversions = [thm("bind"),
    @ind_types.distinctness("res"), @ind_types.injectivity("res"),
    @ind_types.distinctness("option"), @ind_types.injectivity("option"),
    @ind_types.distinctness("val"), @ind_types.injectivity("val"),
    @ind_types.distinctness("ctypes_signedness"),
    @theorems.thm("EXISTS_UNIQUE_REFL"), @class.thm("SELECT_REFL"),
  ]
  let rewrites = @simp.rewrite_conv(@list.List(inversions))
  let reduce = @tactics.conv_tac(@equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(rewrites),
    @equal.changed_conv(@ind_types.unwind_conv),
    @ind_types.match_conv,
    @equal.beta_conv,
  ]))))
  let split_sign : @tactics.Tactic = g => {
    for v in @kernel.frees(g.1) {
      if @kernel.type_of(v) == sign {
        return @tactics.struct_cases_then(h => @tactics.subst_all_tac(h))(@bool.ispec(v, signs))(g)
      }
    }
    @tactics.all_tac(g)
  }
  let exit_sem = (sem : @kernel.Term) => @tactics.strip_assume_tac(@bool.ispec(sem, opts))
  let exit_make = (make : @kernel.Term) => @tactics.strip_assume_tac(@bool.ispec(make, results))
  let lhs_cases : @tactics.Tactic = goal => {
    // Split the actual cast results recorded as SOME on the two operands.
    let fields : Array[@kernel.Term] = []
    for item in goal.0 {
      if @kernel.concl(item.1) is Comb(Comb(Const("=", _), _), Comb(Const("SOME", _), v)) &&
        @kernel.type_of(v) == val && @kernel.is_var(v) {
        if !fields.contains(v) { fields.push(v) }
      }
    }
    seq(fields.map(w => @tactics.struct_cases_then(h => @tactics.subst_all_tac(h))(@bool.ispec(w, vals))))(goal)
  }
  let cast = thm("cshmgen_make_cast_correct")
  let eval_binary : @tactics.Tactic = goal => {
    let (_, args) = @basics.strip_comb(goal.1)
    let args = args.to_array()
    let (_, op_args) = @basics.strip_comb(args[4])
    let op_args = op_args.to_array()
    guard op_args.length() == 3 else { raise Failure("expected a translated binary operation") }
    let cast_eval = (expression : @kernel.Term) =>
      @tactics.first_assum(make => {
        let (_, result) = @kernel.dest_eq(@kernel.concl(make))
        guard result is Comb(Const("OK", _), target) && @basics.aconv(target, expression) else {
          raise Failure("not this operand's translation")
        }
        let rule = @drule.match_mp(cast)(make)
        @tactics.first_assum(source => {
          let rule = @drule.match_mp(rule)(source)
          @tactics.first_assum(sem => @tactics.assume_tac(@drule.match_mp(rule)(sem)))
        })
      })
    seq([
      cast_eval(op_args[1]), cast_eval(op_args[2]),
      cshmgen_eval_constructed([]),
    ])(goal)
  }
  let int_types = "∀ sem_int : (Ctypes_signedness, Word[32], Word[32]) -> Option[Val], ∀ sem_long : (Ctypes_signedness, Word[64], Word[64]) -> Option[Val], "
  let float_types = "∀ sem_float : (Word[64], Word[64]) -> Option[Val], ∀ sem_single : (Word[32], Word[32]) -> Option[Val], "
  for ints_only in [false, true] {
    let name = if ints_only { "cshmgen_make_binarith_int" } else { "cshmgen_make_binarith" }
    let type_args = int_types + (if ints_only { "" } else { float_types })
    let ops = if ints_only { ["iop", "iopu", "lop", "lopu"] } else {
      ["iop", "iopu", "fop", "sop", "lop", "lopu"]
    }
    let op_quant = ops.map(op => "∀ \{op} : Cminor_binary_operation, ").join("")
    let assumption = (op : String, ty : String, value : String, semantics : String) =>
      "(∀ x : \{ty}, ∀ y : \{ty}, ∀ m : Mem, cminor_eval_binop(\{op}, \{value}(x), \{value}(y), m) == \{semantics}) → "
    let laws =
      assumption("iop", "Word[32]", "Vint", "sem_int(Ctypes_Signed, x, y)") +
      assumption("iopu", "Word[32]", "Vint", "sem_int(Ctypes_Unsigned, x, y)") +
      assumption("lop", "Word[64]", "Vlong", "sem_long(Ctypes_Signed, x, y)") +
      assumption("lopu", "Word[64]", "Vlong", "sem_long(Ctypes_Unsigned, x, y)") +
      (if ints_only { "" } else {
        assumption("fop", "Word[64]", "Vfloat", "sem_float(x, y)") +
        assumption("sop", "Word[32]", "Vsingle", "sem_single(x, y)")
      })
    let sem = if ints_only {
      "sem_int, sem_long, ((x : Word[64]) => (y : Word[64]) => NONE), ((x : Word[32]) => (y : Word[32]) => NONE)"
    } else { "sem_int, sem_long, sem_float, sem_single" }
    lemma(name + "_correct",
      "∀ ge : Csharpminor_genv, \{type_args}\{op_quant}\{laws}" +
      "cshmgen_binary_constructor_correct(ge, \{name}(\{ops.join(", ")}), cop_sem_binarith(\{sem}))",
      seq([
        rw([rel]), gens,
        seq(Array::make(if ints_only { 4 } else { 6 }, @tactics.disch_tac)), gens,
        rw([thm(name), thm("cop_sem_binarith")]),
        exit_make(left_make), exit_make(right_make),
        asm_rw(inversions),
        exit_sem(left_sem), exit_sem(right_sem),
        @tactics.struct_cases_then(h => @tactics.subst_all_tac(h))(
          @bool.ispec(tm(classifier), classes),
        ),
        split_sign, lhs_cases, asm_rw(inversions), reduce, rw(inversions),
        strip, subst_vars(),
        eval_binary,
      ]))
  }
}

///|
fn prove_cshmgen_numeric_constructors() -> Unit raise {
  let expand = [thm("cshmgen_binary_constructor_correct"), @theorems.thm("IMP_IMP")]
  let saturate = @simp.rewrite_rule(@list.List(expand))
  let intermediate = @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv))
  let reductions = [
    "cminor_eval_binop", "val_mul", "val_mull", "val_mulf", "val_mulfs",
    "val_divs", "val_divu", "val_divls", "val_divlu", "val_divf", "val_divfs",
    "val_mods", "val_modu", "val_modls", "val_modlu",
    "val_and", "val_andl", "val_or", "val_orl", "val_xor", "val_xorl",
  ].map(thm)
  for (name, floating) in [("mul", true), ("div", true), ("mod", false),
    ("and", false), ("or", false), ("xor", false)] {
    let make = "cshmgen_make_\{name}"
    let sem = "cop_sem_\{name}"
    let rule = thm(if floating { "cshmgen_make_binarith_correct" } else { "cshmgen_make_binarith_int_correct" })
    lemma(make + "_correct",
      "∀ ge : Csharpminor_genv, cshmgen_binary_constructor_correct(ge, \{make}, \{sem})",
      seq([
        rw(expand + [thm(make), thm(sem)]), @tactics.gen_tac,
        @tactics.match_mp_tac(saturate(rule)),
        @tactics.repeat_tac(@tactics.conj_tac), @tactics.repeat_tac(@tactics.gen_tac),
        rw(reductions), intermediate, rw(reductions), intermediate, rw([]),
      ]))
  }
}

///|
fn prove_cshmgen_cmp() -> Unit raise {
  let tm = @common.tm
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (ts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(ts))
  let ctx = "∀ ge : Csharpminor_genv, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem,"
  let cmp_args = "∀ cmp : Comparison, ∀ a : Csharpminor_expr, ∀ va : Val, ∀ b : Csharpminor_expr, ∀ vb : Val, ∀ v : Val,"
  let eval = "csharpminor_eval_expr(ge, e, le, m,"
  let eval_binop = @bool.conjuncts_rule(thm("csharpminor_eval_expr_rules")).to_array()[4]
  let arch = thm("archi_ptr64")
  let cmp_ptr = thm("cop_cmp_ptr")
  lemma("cshmgen_make_cmp_ptr_correct",
    (
      $|\{ctx}\{cmp_args} cop_cmp_ptr(m, cmp, va, vb) == SOME(v) →
      $|\{eval} a, va) → \{eval} b, vb) → \{eval} cshmgen_make_cmp_ptr(cmp, a, b), v)
    ),
    seq([
      gen, rw([thm("cshmgen_make_cmp_ptr"), arch, cmp_ptr]), strip,
      @tactics.match_mp_tac(eval_binop),
      @tactics.exists_tac(tm("(va : Val)")), @tactics.exists_tac(tm("(vb : Val)")),
      asm_rw([thm("cminor_eval_binop"), thm("val_cmplu")]),
    ]))
  lemma("cshmgen_make_ptrofs_of_int_correct",
    (
      $|\{ctx} ∀ a : Csharpminor_expr, ∀ i : Word[32], ∀ si : Ctypes_signedness,
      $|\{eval} a, Vint(i)) →
      $|\{eval} (if archi_ptr64 { cshmgen_make_longofint(a, si) } else { a }), vptrofs(cop_ptrofs_of_int(si, i)))
    ),
    seq([
      gen, cases_on("si", "Ctypes_signedness", "ctypes_signedness"), strip,
      cshmgen_eval_constructed([
        arch, thm("vptrofs"), thm("ptrofs_to_int64"), thm("integers_repr_unsigned"),
        thm("cop_ptrofs_of_int"), thm("ptrofs_of_ints"), thm("ptrofs_of_intu"), thm("ptrofs_of_int"),
        thm("cshmgen_make_longofint"), thm("cminor_eval_unop"), thm("val_longofint"), thm("val_longofintu"),
      ]),
    ]))
  lemma("cshmgen_make_ptrofs_of_int64_correct",
    (
      $|\{ctx} ∀ a : Csharpminor_expr, ∀ i : Word[64], \{eval} a, Vlong(i)) →
      $|\{eval} (if archi_ptr64 { a } else { Csharpminor_Eunop(Cminor_Ointoflong, a) }), vptrofs(ptrofs_of_int64(i)))
    ),
    seq([
      gen, rw([arch, thm("vptrofs"), thm("ptrofs_to_int64"), thm("ptrofs_of_int64"), thm("integers_repr_unsigned")]),
    ]))
  let bin = thm("cshmgen_binary_constructor_correct")
  let arith = @bool.ispecl(@list.List([
    tm("(ge : Csharpminor_genv)"),
    tm("(sg : Ctypes_signedness) => (x : Word[32]) => (y : Word[32]) => SOME(val_of_bool(match sg { Ctypes_Signed => integers_cmp((cmp : Comparison), x, y); Ctypes_Unsigned => integers_cmpu(cmp, x, y) }))"),
    tm("(sg : Ctypes_signedness) => (x : Word[64]) => (y : Word[64]) => SOME(val_of_bool(match sg { Ctypes_Signed => integers_cmp((cmp : Comparison), x, y); Ctypes_Unsigned => integers_cmpu(cmp, x, y) }))"),
    tm("(x : Word[64]) => (y : Word[64]) => SOME(val_of_bool(float_cmp((cmp : Comparison), x, y)))"),
    tm("(x : Word[32]) => (y : Word[32]) => SOME(val_of_bool(float32_cmp((cmp : Comparison), x, y)))"),
    tm("Cminor_Ocmp((cmp : Comparison))"), tm("Cminor_Ocmpu((cmp : Comparison))"),
    tm("Cminor_Ocmpf((cmp : Comparison))"), tm("Cminor_Ocmpfs((cmp : Comparison))"),
    tm("Cminor_Ocmpl((cmp : Comparison))"), tm("Cminor_Ocmplu((cmp : Comparison))"),
  ]), thm("cshmgen_make_binarith_correct"))
  let facts = ["cminor_eval_binop", "val_cmp", "val_cmpu", "val_cmpf", "val_cmpfs", "val_cmpl", "val_cmplu",
    "val_cmp_bool", "val_cmpu_bool", "val_cmpf_bool", "val_cmpfs_bool", "val_cmpl_bool", "val_cmplu_bool",
    "val_of_optbool", "option_map"].map(thm)
  let match_conv = @equal.depth_conv(@ind_types.match_conv)
  let conv = @tactics.conv_tac(match_conv)
  let apply_arithmetic : @tactics.Tactic = goal => {
    let mut contract = arith
    for _ in 0..<6 {
      let (law, _) = @basics.dest_imp(@kernel.concl(contract))
      let reductions = facts + [thm("val_of_bool")]
      let proved = @tactics.prove(law, seq([
        gen, rw(reductions), conv, rw(reductions), conv, rw([]),
      ]))
      contract = @bool.mp(contract, proved)
    }
    let arith = @equal.conv_rule(match_conv, @simp.rewrite_rule(@list.List([bin]))(contract))
    let arith = @simp.rewrite_rule(@list.List([]))(arith)
    @tactics.first_assum(sem => {
      let rule = @drule.match_mp(arith)(sem)
      @tactics.first_assum(make => {
        let rule = @drule.match_mp(rule)(make)
        @tactics.first_assum(left => {
          let rule = @drule.match_mp(rule)(left)
          @tactics.first_assum(right => @tactics.accept_tac(@drule.match_mp(rule)(right)))
        })
      })
    })(goal)
  }
  let inj = [
    @ind_types.injectivity("res"), @ind_types.distinctness("option"),
    @theorems.thm("EXISTS_UNIQUE_REFL"), @class.thm("SELECT_REFL"),
  ]
  let cmp = @bool.ispec(tm("cop_classify_cmp((tya : Ctypes_type), (tyb : Ctypes_type))"), @ind_types.cases("cop_classify_cmp_cases"))
  let signedness = @term_syntax.parse_type("Ctypes_signedness")
  let split_sign : @tactics.Tactic = goal => {
    for v in @kernel.frees(goal.1) {
      if @kernel.type_of(v) == signedness {
        return @tactics.struct_cases_tac(@bool.ispec(v, @ind_types.cases("ctypes_signedness")))(goal)
      }
    }
    @tactics.all_tac(goal)
  }
  let reduce_pointer = [arch, cmp_ptr] + [
    "cshmgen_make_cmp_ptr", "cshmgen_make_longofint", "cminor_eval_binop", "cminor_eval_unop",
    "vptrofs", "ptrofs_to_int64", "ptrofs_of_int64", "integers_repr_unsigned",
    "cop_ptrofs_of_int", "ptrofs_of_ints", "ptrofs_of_intu", "ptrofs_of_int",
    "val_longofint", "val_longofintu", "val_cmplu",
  ].map(thm)
  let pointer = (split : String?) => seq([
    split_sign,
    match split {
      Some(v) => cases_on(v, "Val", "val")
      None => @tactics.all_tac
    },
    @tactics.conv_tac(@equal.top_depth_conv(@equal.first_conv(@list.List([
      @equal.changed_conv(@simp.rewrite_conv(@list.List(reduce_pointer + inj))),
      @equal.changed_conv(@ind_types.unwind_conv), @ind_types.match_conv, @equal.beta_conv,
    ])))),
    rw(inj),
    strip, subst_vars(),
    cshmgen_eval_constructed(reduce_pointer),
  ])
  lemma("cshmgen_make_cmp_correct",
    "∀ ge : Csharpminor_genv, ∀ cmp : Comparison, cshmgen_binary_constructor_correct(ge, cshmgen_make_cmp(cmp), cop_sem_cmp(cmp))",
    seq([
      rw([bin]), gen, rw([thm("cshmgen_make_cmp"), thm("cop_sem_cmp")]),
      @tactics.thenl(@tactics.struct_cases_tac(cmp), @list.List([
        pointer(None), pointer(Some("vb")), pointer(Some("va")),
        pointer(Some("vb")), pointer(Some("va")),
        seq([conv, rw([]), strip, apply_arithmetic]),
      ])),
    ]))
}

///|
fn prove_cshmgen_binop() -> Unit raise {
  let tm = @common.tm
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let ce1 = "ctypes_prog_comp_env((cunit : Clight_program))"
  let ce2 = "ctypes_prog_comp_env((prog : Clight_program))"
  let eval = "csharpminor_eval_expr(ge, e, le, m,"
  let bin = [thm("cshmgen_binary_constructor_correct"), thm("cshmgen_shift_constructor_correct")]
  let name_for = ["add", "sub", "mul", "div", "mod", "and", "or", "xor", "shl", "shr"]
  let comparisons = ["Ceq", "Cne", "Clt", "Cgt", "Cle", "Cge"]
  let ge = tm("(ge : Csharpminor_genv)")
  let cunit = tm("(cunit : Clight_program)")
  let prog = tm("(prog : Clight_program)")
  let apply = (rule : @kernel.Thm) => {
    let rule = @simp.rewrite_rule(@list.List(bin))(rule)
    @tactics.first_assum(sem => {
      let rule = @drule.match_mp(rule)(sem)
      @tactics.first_assum(make => {
        let rule = @drule.match_mp(rule)(make)
        @tactics.first_assum(left => {
          let rule = @drule.match_mp(rule)(left)
          @tactics.first_assum(right => @tactics.accept_tac(@drule.match_mp(rule)(right)))
        })
      })
    })
  }
  let ops = name_for.map(name => {
    let rule = thm("cshmgen_make_\{name}_correct")
    if name == "add" || name == "sub" {
      let rule = @bool.specl(@list.List([cunit, prog, ge]), rule)
      @tactics.first_assum(h => apply(@bool.mp(rule, h)))
    } else {
      apply(@bool.spec(ge, rule))
    }
  })
  let comps = comparisons.map(cmp => apply(
    @bool.specl(@list.List([ge, tm(cmp)]), thm("cshmgen_make_cmp_correct")),
  ))
  lemma("cshmgen_transl_binop_correct",
    (
      $|∀ cunit : Clight_program, ∀ prog : Clight_program, ∀ ge : Csharpminor_genv,
      $|∀ op : Cop_binary_operation, ∀ a : Csharpminor_expr, ∀ tya : Ctypes_type, ∀ b : Csharpminor_expr, ∀ tyb : Ctypes_type,
      $|∀ c : Csharpminor_expr, ∀ va : Val, ∀ vb : Val, ∀ v : Val, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem,
      $|ctypes_linkorder_program(cunit, prog) →
      $|cshmgen_transl_binop(\{ce1}, op, a, tya, b, tyb) == OK(c) →
      $|cop_sem_binary_operation(\{ce2}, op, va, tya, vb, tyb, m) == SOME(v) →
      $|\{eval} a, va) → \{eval} b, vb) → \{eval} c, v)
    ),
    seq([
      gen, rw([thm("cshmgen_transl_binop"), thm("cop_sem_binary_operation")]),
      @tactics.thenl(
        seq([cases_on("op", "Cop_binary_operation", "cop_binary_operation"),
          @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv)), rw([]), strip]),
        @list.List(ops + comps),
      ),
    ]))
}
