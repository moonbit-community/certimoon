// CompCert v3.18, SelectDiv.vp. See selectdiv.mbt for the license.

///|
/// Unfold only one unit of search fuel at a time. The next call can
/// be discarded as soon as the current candidate passes the test.
fn selectdiv_reduce(defs : Array[String]) -> @tactics.Tactic raise {
  let th = @compcert_backend.thm
  let find = th("selectdiv_find_div_mul_params")
  let step = @equal.thenc(
    @equal.rator_conv(@equal.rator_conv(@equal.land_conv(@calc_num.num_conv))),
    @simp.rewr_conv(@bool.conjunct2(find)),
  )
  let simplify = @simp.rewrite_conv(@list.List(
    defs.map(th) + [
      @bool.conjunct1(find), th("two_p_num"), th("zdiv"), th("zmod"), th("two_power_nat"),
      th("integers_signed"), th("integers_unsigned"), @words.thm("DIMINDEX_32"), @words.thm("DIMINDEX_64"),
    ],
  ))
  let reduce = @equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(simplify), step, @equal.changed_conv(@calc_num.num_reduce_conv),
    @equal.changed_conv(@int.int_reduce_conv), @equal.changed_conv(@words.word_reduce_conv),
  ])))
  @tactics.conv_tac(reduce)
}

///|
fn selectdiv_check(goal : String, defs : Array[String]) -> Unit raise {
  let proof = @tactics.prove(@common.tm(goal), selectdiv_reduce(defs))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}

///|
test "SelectDiv finds signed and unsigned multipliers at both widths" {
  @compcert_backend.load()
  for (op, d, shift, multiplier) in [
    ("divu", 3, 1, "2863311531"), ("divs", 3, 0, "1431655766"),
    ("divlu", 3, 1, "12297829382473034411"), ("divls", 3, 0, "6148914691236517206"),
    ("divs", 7, 2, "2454267027"), ("divls", 7, 1, "5270498306774157605"),
    ("divu", 10, 3, "3435973837"), ("divlu", 10, 3, "14757395258967641293"),
  ] {
    let name = "selectdiv_" + op + "_mul_params"
    selectdiv_check(
      "\{name}(int_of_num(\{d})) == SOME((int_of_num(\{shift}), int_of_num(\{multiplier})))", [name],
    )
  }
}

///|
test "SelectDiv rejects zero, negative divisors, oversized multipliers and exhausted searches" {
  @compcert_backend.load()
  for op in ["divs", "divu", "divls", "divlu"] {
    let name = "selectdiv_" + op + "_mul_params"
    selectdiv_check("\{name}(int_of_num(0)) == NONE", [name])
    if op == "divs" || op == "divls" {
      selectdiv_check("\{name}(-int_of_num(3)) == NONE", [name])
    } else {
      // For unsigned division by seven the candidate needs an extra bit.
      selectdiv_check("\{name}(int_of_num(7)) == NONE", [name])
    }
  }
  selectdiv_check((
    #|selectdiv_find_div_mul_params(1, int_of_num(4294967294), int_of_num(3), int_of_num(32)) == NONE
  ), [])
}

///|
test "SelectDiv evaluates high products and rounding at the signed and unsigned limits" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  // Evaluate the optimized side of each theorem, including the extra
  // add for multipliers whose bit pattern represents a negative number.
  let expand = @simp.rewrite_tac(@list.List([
    "integers_mulhs", "integers_mulhu", "integers_shru", "integers_shr", "int64_shru'", "int64_shr'",
    "integers_add", "integers_unsigned_repr_eq", "integers_signed_repr_eq",
  ].map(th)))
  for (width, op, variant, dividend, d, m, p, expected) in [
    (32, "divs", "_1", "2147483648", 3, "1431655766", 0, "715827882"),
    (32, "divs", "_2", "2147483648", 7, "2454267027", 2, "306783378"),
    (64, "divls", "_1", "9223372036854775808", 3, "6148914691236517206", 0, "3074457345618258602"),
    (64, "divls", "_2", "9223372036854775808", 15, "9838263505978427529", 3, "614891469123651720"),
    (32, "divu", "", "4294967295", 10, "3435973837", 3, "429496729"),
    (64, "divlu", "", "18446744073709551615", 10, "14757395258967641293", 3, "1844674407370955161"),
  ] {
    let x = "(word(\{dividend}) : Word[\{width}])"
    let y = "(word(\{d}) : Word[\{width}])"
    let base = "selectdiv_" + op
    let rule = @bool.specl(@list.List([x, y, "int_of_num(\{m})", "int_of_num(\{p})"].map(@common.tm)),
      th(base + "_mul_shift" + variant))
    let discharge = (h : @kernel.Thm) => {
      let premise = @basics.dest_imp(@kernel.concl(h)).0
      @bool.mp(h, @tactics.prove(premise, selectdiv_reduce([base + "_mul_params"])))
    }
    let accepted = discharge(rule)
    let signed = variant != ""
    let result = if signed { discharge(accepted) } else { accepted }
    let equation = @bool.conjuncts_rule(result).to_array()[2]
    let goal = if signed {
      "integers_signed(integers_divs(\{x}, \{y})) == -int_of_num(\{expected})"
    } else { "integers_unsigned(integers_divu(\{x}, \{y})) == int_of_num(\{expected})" }
    let proof = @tactics.prove(@common.tm(goal), @tactics.every(@list.List([
      @simp.rewrite_tac(@list.List([equation])), expand, selectdiv_reduce([]),
    ])))
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
}

///|
test "SelectDiv binds the dividend once for quotient and remainder expressions" {
  @compcert_backend.load()
  let tm = @common.tm
  let th = @compcert_backend.thm
  let bind = @bool.conjuncts_rule(th("cminorsel_eval_expr_rules")).to_array()[4]
  let ctx = ["(ge : Cminorsel_genv)", "(sp : Val)", "(e : Cminor_env)", "(m : Mem)"]
  let literal = @simp.rewrite_tac(@list.List([
    th("selectop_eval_nullary"), th("eval_operation"), th("eval_operation_with_symbols"),
  ]))
  let calculate = @tactics.every(@list.List([
    @tactics.match_mp_tac(th("integers_same_if_eq")),
    @simp.rewrite_tac(@list.List([
      "integers_eq", "integers_sub", "integers_mul", "integers_divs", "integers_divu",
      "integers_unsigned_repr_eq",
    ].map(th))), selectdiv_reduce(["zquot"]),
  ]))
  // Signed examples use -100, which has a nonzero remainder for both
  // divisors. The let environment outside the expression is arbitrary.
  for (width, s, dividend, d, p, k, q, r) in [
    (32, "s", "4294967196", 7, 2, "2454267027", 14, 2),
    (64, "s", "18446744073709551516", 15, 3, "9838263505978427529", 6, 10),
    (32, "u", "100", 3, 1, "2863311531", 33, 1),
    (64, "u", "109", 10, 3, "14757395258967641293", 10, 9),
  ] {
    let (suffix, ctor, op) = if width == 32 { ("", "Vint", "Ointconst") } else { ("l", "Vlong", "Olongconst") }
    let x = "(word(\{dividend}) : Word[\{width}])"
    let y = "(word(\{d}) : Word[\{width}])"
    let arg = "\{ctor}(\{x})"
    let input = "CminorSel_Eop(\{op}(\{x}), CminorSel_Enil)"
    let le = "CONS(\{arg}, (le : Cminorsel_letenv))"
    let div = "div" + suffix + s
    let mul = div + "_mul" + suffix
    let mod = "mod\{suffix}_from_div\{suffix}"
    let body = "selectdiv_\{mul}(int_of_num(\{p}), int_of_num(\{k}))"
    let law = @bool.specl(@list.List((ctx + [le, x, y, "int_of_num(\{p})", "int_of_num(\{k})"]).map(tm)),
      th("selectdiv_eval_" + mul))
    let params = @tactics.prove(@basics.dest_imp(@kernel.concl(law)).0,
      selectdiv_reduce(["selectdiv_" + div + "_mul_params"]))
    let read = @tactics.prove(tm("list_nth_z(\{le}, int_of_num(0)) == SOME(\{arg})"),
      @simp.rewrite_tac(@list.List([th("list_nth_z")])))
    let quotient = @bool.mp(@bool.mp(law, params), read)
    let rem = @drule.match_mp(th("selectdiv_eval_" + mod))(quotient)
    let remainder = @bool.mp(@bool.specl(@list.List([tm(x), tm(y)]), rem), read)
    let quot = "integers_div\{s}(\{x}, \{y})"
    let rest = "integers_sub(\{x}, integers_mul(\{quot}, \{y}))"
    for (expr, result, actual, expected) in [
      (body, quotient, quot, q), ("selectdiv_\{mod}(\{body}, \{y})", remainder, rest, r),
    ] {
      let sign = if s == "s" { "-" } else { "" }
      let value = "integers_repr(\{sign}int_of_num(\{expected}))"
      let answer = @tactics.prove(tm("\{actual} == \{value}"), calculate)
      let evaluation = @simp.rewrite_rule(@list.List([answer]))(result)
      let proof = @tactics.prove(tm((
        #|∀ ge : Cminorsel_genv, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, ∀ le : Cminorsel_letenv,
        $|cminorsel_eval_expr(ge, sp, e, m, le, CminorSel_Elet(\{input}, \{expr}), \{ctor}(\{value}))
      )), @tactics.every(@list.List([
        @tactics.repeat_tac(@tactics.gen_tac), @tactics.match_mp_tac(bind),
        @tactics.exists_tac(tm(arg)),
        @tactics.thenl(@tactics.conj_tac, @list.List([literal, @tactics.accept_tac(evaluation)])),
      ])))
      assert_true(@kernel.hyp(proof).is_empty())
      assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
    }
  }
}
