// SelectOp.vp and SelectLong.vp, unary constant folding on RV64.
// See selectop.mbt and selectlong.mbt for the licenses. The tests for
// is_intconst and is_longconst are inlined into the pattern matches.

///|
let selectop_casts : Array[(String, String, String, String, String, String)] = [
  // Function, input and output constants, folded value, fallback opcode,
  // and the operation in the Val semantics.
  ("negint", "Ointconst", "Ointconst", "integers_neg(n)", "Oneg", "val_neg"),
  ("cast8signed", "Ointconst", "Ointconst", "integers_sign_ext(int_of_num(8), n)", "Ocast8signed", "val_sign_ext(int_of_num(8))"),
  ("cast16signed", "Ointconst", "Ointconst", "integers_sign_ext(int_of_num(16), n)", "Ocast16signed", "val_sign_ext(int_of_num(16))"),
  ("negl", "Olongconst", "Olongconst", "integers_neg(n)", "Onegl", "val_negl"),
  ("intoflong", "Olongconst", "Ointconst", "int64_loword(n)", "Olowlong", "val_loword"),
  ("longofint", "Ointconst", "Olongconst", "integers_repr(integers_signed(n))", "Ocast32signed", "val_longofint"),
  ("longofintu", "Ointconst", "Olongconst", "integers_repr(integers_unsigned(n))", "Ocast32unsigned", "val_longofintu"),
]

///|
fn selectop_prefix(name : String) -> String {
  match name {
    "negl" | "intoflong" | "longofint" | "longofintu" => "selectlong_"
    _ => "selectop_"
  }
}

///|
fn define_selectop_casts() -> Unit raise {
  let fold = (name : String, input : String, output : String, result : String, op : String) =>
    def(name, (
      $|∀ a : Cminorsel_expr, \{name}(a) == (match a {
      $|  CminorSel_Eop(\{input}(n), CminorSel_Enil) => CminorSel_Eop(\{output}(\{result}), CminorSel_Enil);
      $|  other => CminorSel_Eop(\{op}, CminorSel_Econs(a, CminorSel_Enil))
      #|})
    ))
  for (name, input, output, result, op, _) in selectop_casts {
    fold(selectop_prefix(name) + name, input, output, result, op)
  }
  for s in ["int", "intu"] {
    fold("selectop_floatof" + s, "Ointconst", "Ofloatconst", "float_of_\{s}(n)", "Ofloatof" + s)
  }
  for (bits, mask) in [(8, 255), (16, 65535)] {
    let name = "selectop_cast\{bits}unsigned"
    def(name, "∀ a : Cminorsel_expr, \{name}(a) == selectop_andimm(integers_repr(int_of_num(\{mask})), a)")
  }
}

///|
fn prove_selectop_casts() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let unary = thm("selectop_unary_constructor_sound")
  let eval = selectop_eval_rules()
  let direct = seq([@tactics.disch_tac, selectop_exact(), rw(eval), op_meson([])])
  let laws = ["val_neg", "val_negl", "val_sign_ext", "val_loword", "val_longofint", "val_longofintu"].map(thm)
  let fold = seq([rw(eval), @tactics.strip_tac, subst_vars(), selectop_exact(), rw(laws)])
  for (name, _, _, _, _, sem) in selectop_casts {
    let prefix = selectop_prefix(name)
    lemma(prefix + "eval_" + name, selectop_ctx +
      "selectop_unary_constructor_sound(ge, sp, e, m, \{prefix}\{name}, \{sem})", seq([
      rw([unary, thm(prefix + name)]), gens, selectop_match([fold, direct]),
    ]))
  }
  lemma("selectop_negint_sub", "∀ x : Val, val_negint(x) == val_neg(x) && val_sub(vzero, x) == val_neg(x)",
    seq([gens, cases_on("x", "Val", "val"), rw([thm("val_negint"), thm("val_neg"),
      thm("val_sub"), thm("vzero"), thm("integers_sub_zero_r")])]))
  let ev = selectop_eval
  for name in ["floatofint", "floatofintu"] {
    let literal = seq([
      rw(eval), @tactics.disch_tac, subst_vars(), rw([thm("val_" + name), @ind_types.injectivity("option")]),
      @tactics.disch_tac, subst_vars(), selectop_exact(),
    ])
    lemma("selectop_eval_" + name, cminorsel_eval_context + (
      $|∀ a : Cminorsel_expr, ∀ x : Val, ∀ y : Val, \{ev}a, x) → val_\{name}(x) == SOME(y) →
      $|  (∃ v : Val, \{ev}selectop_\{name}(a), v) && val_lessdef(y, v))
    ), seq([
      gens, rw([thm("selectop_" + name)]),
      selectop_match([literal, seq([@tactics.disch_tac, @tactics.disch_tac, selectop_exact(), rw(eval), op_meson([])])]),
    ]))
  }
}

///|
fn prove_selectop_unsigned_casts() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let unary = thm("selectop_unary_constructor_sound")
  let imm = @simp.rewrite_rule(@list.List([unary]))(thm("selectop_eval_andimm"))
  for (bits, mask) in [(8, 255), (16, 65535)] {
    let name = "cast\{bits}unsigned"
    let n = "int_of_num(\{bits})"
    let positive = @int.int_arith(@common.tm("int_of_num(0) <= \{n}"))
    let reduce = @tactics.prove(@common.tm("two_p(\{n}) - int_of_num(1) == int_of_num(\{mask})"), seq([
      rw([thm("two_p_num")]), @tactics.conv_tac(@calc_num.num_reduce_conv), @tactics.conv_tac(@int.int_reduce_conv),
    ]))
    let law = @tactics.prove(@common.tm((
      $|∀ x : Val, val_zero_ext(\{n}, x) == val_and(x, Vint(integers_repr(int_of_num(\{mask}))))
    )), seq([gens, cases_on("x", "Val", "val"),
      rw([thm("val_zero_ext"), thm("val_and"), @drule.match_mp(thm("integers_zero_ext_and"))(positive), reduce])]))
    lemma("selectop_eval_" + name, selectop_ctx +
      "selectop_unary_constructor_sound(ge, sp, e, m, selectop_\{name}, val_zero_ext(\{n}))",
      seq([rw([unary, thm("selectop_" + name), law]), gens, @tactics.match_accept_tac(imm)]))
  }
}
