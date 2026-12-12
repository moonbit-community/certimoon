// CompCert v3.18, SelectDivproof.v. See selectdiv.mbt for the license.

///|
/// Inverting a successful Val operation rules out non-integers, zero
/// divisors and (for signed operations) the overflowing quotient.
fn selectdiv_invert(
  op : String, word : String, ctor : String, integer : String,
) -> @kernel.Thm raise {
  let none = @ind_types.distinctness("option")
  let some = @ind_types.injectivity("option")
  @tactics.prove(@common.tm((
    $|∀ x : Val, ∀ n : \{word}, ∀ z : Val, val_\{op}(x, \{ctor}(n)) == SOME(z) →
    $|  (∃ i : \{word}, x == \{ctor}(i) && z == \{ctor}(\{integer}(i, n)) && !(n == integers_zero))
  )), seq([
    @tactics.repeat_tac(@tactics.gen_tac), cases_on("x", "Val", "val"),
    rw([thm("val_" + op), none]), @class.cond_cases_tac, rw([none, some]),
    @tactics.disch_tac, subst_vars(), op_meson([thm("integers_eq_true")]),
  ]))
}

///|
/// At a power of two the selected instruction gives an exact result.
/// The signed remainder case uses the same signed-quotient rule under
/// a let binding. The unsigned remainder uses a mask at either width.
fn selectdiv_pow2_eval(width : Int, signed : Bool, mask : Bool) -> @kernel.Thm raise {
  let tm = @common.tm
  let mp = @drule.match_mp
  let long = width == 64
  let (prefix, suffix, word, ctor, _) = selectop_width(long)
  let exact = selectdiv_exact(ctor, word)
  let eval = selectop_eval
  let power = selectdiv_power(long, mask)
  let count = if mask { word } else { "Word[32]" }
  let law = if mask { "integers_modu_and" } else {
    let div = if signed { "divs" } else { "divu" }
    if long { "int64_" + div + "_pow2'" } else { "integers_" + div + "_pow2" }
  }
  let bits = "integers_sub((n : \{word}), integers_one)"
  let ctx = cminorsel_eval_context + "∀ a : Cminorsel_expr, ∀ i : \{word}, ∀ n : \{word}, ∀ l : \{count}, "
  let bound = if signed { "integers_ltu(l, integers_repr(int_of_num(\{width - 1}))) → " } else { "" }
  let (op, expr, sem) = if signed {
    let op = "shrx" + suffix
    (op, "\{prefix}\{op}imm(a, l)", "integers_divs")
  } else if mask {
    let expr = if long { "selectlong_andl(a, selectlong_longconst(\{bits}))" } else {
      "selectop_andimm(\{bits}, a)"
    }
    ("and" + suffix, expr, "integers_modu")
  } else {
    let op = "shr" + suffix + "u"
    (op, "\{prefix}\{op}imm(a, l)", "integers_divu")
  }
  let rule = if mask && long {
    let andl = @simp.rewrite_rule(@list.List([thm("selectop_binary_constructor_sound")]))(
      thm("selectlong_eval_andl"))
    let literal = @bool.specl(@list.List([
      "(ge : Cminorsel_genv)", "(sp : Val)", "(e : Cminor_env)", "(m : Mem)", "(le : Cminorsel_letenv)", bits,
    ].map(tm)), thm("selectlong_eval_longconst"))
    (input : @kernel.Thm) => mp(mp(andl)(input))(literal)
  } else if signed {
    let shift = thm(prefix + "eval_" + op + "imm")
    (input : @kernel.Thm) => @bool.spec(tm("(l : Word[32])"), mp(shift)(input))
  } else {
    let imm = @simp.rewrite_rule(@list.List([thm("selectop_unary_constructor_sound")]))(
      thm(prefix + "eval_" + op + "imm"))
    let arg = tm(if mask { bits } else { "(l : Word[32])" })
    (input : @kernel.Thm) => @bool.spec(arg, mp(imm)(input))
  }
  @tactics.prove(tm(ctx + "\{power}(n) == SOME(l) → " + bound + (
    $|\{eval}a, \{ctor}(i)) → \{eval}\{expr}, \{ctor}(\{sem}(i, n)))
  )), seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.disch_then(h => {
      let reduce = mp(thm(law))(h)
      let run = (facts : Array[@kernel.Thm]) => @tactics.disch_then(input => {
        let result = @simp.rewrite_rule(@list.List([thm("val_" + op)] + facts))(rule(input))
        seq([
          rw([reduce]), @tactics.match_mp_tac(exact),
          if signed { @tactics.match_mp_tac(result) } else { @tactics.accept_tac(result) },
          rw([]),
        ])
      })
      if signed { @tactics.disch_then(small => run([small])) } else if mask { run([]) } else {
        run([mp(thm(power + "_range"))(h)])
      }
    }),
  ]))
}

///|
fn prove_selectdiv_immediate() -> Unit raise {
  let tm = @common.tm
  let eval = selectop_eval
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let flatten = @simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))
  let expr = @bool.conjuncts_rule(thm("cminorsel_eval_expr_rules")).to_array()
  let nth = thm("list_nth_z")
  let asm_rw = @simp.asm_rewrite_tac(@list.List([]))
  // Ordered matching puts SOME on the left. Turn the equation around
  // to reduce the selector and retain evidence for its arithmetic rule.
  let found = @tactics.pop_assum(h => {
    let equation = @equal.sym(h)
    seq([@tactics.assume_tac(equation), rw([equation])])
  })
  let cond = (yes : @tactics.Tactic, no : @tactics.Tactic) =>
    @tactics.thenl(@class.cond_cases_tac, @list.List([yes, no]))
  for (div, width, signed) in selectdiv_ops {
    let long = width == 64
    let (prefix, suffix, word, ctor, _) = selectop_width(long)
    let dividend = tm("\{ctor}(i)")
    let divisor = tm("\{ctor}(n)")
    let arg = if long { "∀ b : Cminorsel_expr, " } else { "" }
    let args = if long { "size, a, b, n" } else { "size, a, n" }
    let given = if long { "\{eval}b, \{ctor}(n)) → " } else { "" }
    let s = if signed { "s" } else { "u" }
    let mod = "mod" + suffix + s
    let multiply = flatten(thm("selectdiv_eval_" + div + "_mul" + suffix))
    let from_div = flatten(thm("selectdiv_eval_mod" + suffix + "_from_div" + suffix))
    let shift = flatten(selectdiv_pow2_eval(width, signed, false))
    for remainder in [false, true] {
      let op = if remainder { mod } else { div }
      let integer = "integers_" + (if remainder { "mod" } else { "div" }) + s
      let invert = selectdiv_invert(op, word, ctor, integer)
      let inputs = seq([
        @tactics.disch_tac, if long { @tactics.disch_tac } else { @tactics.all_tac },
        @tactics.disch_then(h => seq([
          @tactics.assume_tac(h), @tactics.strip_assume_tac(@drule.match_mp(invert)(h)),
        ])), subst_vars(),
      ])
      let base = seq([
        @tactics.match_mp_tac(flatten(thm(prefix + "eval_" + op + "_base"))),
        @tactics.exists_tac(dividend), @tactics.exists_tac(divisor),
        @simp.asm_rewrite_tac(@list.List(selectop_eval_rules())),
      ])
      // Both the multiply and the signed remainder by a power of two
      // read the dividend from the newly introduced let binding.
      let bind = seq([
        @tactics.match_mp_tac(expr[4]), @tactics.exists_tac(dividend), asm_rw,
      ])
      let quotient = if remainder {
        seq([
          @simp.asm_simp_tac(@list.List([thm(integer + "_div" + s)])),
          @tactics.match_mp_tac(from_div), rw([nth]),
        ])
      } else { @tactics.all_tac }
      let product = seq([
        selectop_exact(), bind, quotient, @tactics.match_mp_tac(multiply), rw([nth]), op_meson([]),
      ])
      let general = cond(base, selectop_match([seq([found, product]), base]))
      let fast = if !signed && remainder {
        let mask = flatten(selectdiv_pow2_eval(width, false, true))
        seq([
          selectop_exact(), @tactics.match_mp_tac(mask), @tactics.exists_tac(tm("(l : \{word})")), op_meson([]),
        ])
      } else {
        let under_let = if remainder { seq([bind, quotient]) } else { @tactics.all_tac }
        let by_shift = seq([
          selectop_exact(), under_let, @tactics.match_mp_tac(shift),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.try_tac(@tactics.match_mp_tac(expr[5])), rw([nth]), op_meson([]),
        ])
        if signed { cond(by_shift, base) } else { by_shift }
      }
      lemma("selectdiv_eval_" + op + "imm", cminorsel_eval_context +
        "∀ size : Bool, ∀ a : Cminorsel_expr, " + arg + (
          $|∀ x : Val, ∀ n : \{word}, ∀ z : Val, \{eval}a, x) →
          $|\{given}val_\{op}(x, \{ctor}(n)) == SOME(z) →
          $|  (∃ v : Val, \{eval}selectdiv_\{op}imm(\{args}), v) && val_lessdef(z, v))
        ), seq([
          gens, inputs, rw([thm("selectdiv_" + op + "imm")]), selectop_match([seq([found, fast]), general]),
        ]))
    }
  }
}
