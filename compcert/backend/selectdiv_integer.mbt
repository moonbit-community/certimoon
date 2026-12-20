// CompCert v3.18, SelectDiv.vp and SelectDivproof.v, integer dispatch.
// See selectdiv.mbt and selectlong.mbt for the licenses. On RV64,
// is_longconst matches an empty argument list. The 32-bit is_intconst
// matches any argument list, but a successful evaluation forces it empty.

///|
fn selectdiv_recognizer(long : Bool) -> String {
  if long { "selectlong_is_longconst" } else { "selectdiv_is_intconst" }
}

///|
fn define_selectdiv_recognizers() -> Unit raise {
  for long in [false, true] {
    let (_, _, _, _, constant) = selectop_width(long)
    let args = if long { "CminorSel_Enil" } else { "al" }
    let recognize = selectdiv_recognizer(long)
    def(recognize, (
      $|∀ a : Cminorsel_expr, \{recognize}(a) == (match a {
      $|  CminorSel_Eop(\{constant}(n), \{args}) => SOME(n);
      #|  other => NONE
      #|})
    ))
  }
}

///|
fn prove_selectdiv_recognizers() -> Unit raise {
  let eval = selectop_eval
  let none = @ind_types.distinctness("option")
  let some = @ind_types.injectivity("option")
  let rules = [thm("selectop_eval_op"), thm("eval_operation"), thm("eval_operation_with_symbols")]
  let constant = seq([
    rw([some]), @tactics.disch_tac, subst_vars(), rw(rules), @tactics.strip_tac,
    @tactics.pop_assum(h => @tactics.mp_tac(h)), cases_on("vl", "List[Val]", "list"),
    rw([none, some]), op_meson([]),
  ])
  for long in [false, true] {
    let (_, _, word, ctor, _) = selectop_width(long)
    let recognize = selectdiv_recognizer(long)
    lemma(recognize + "_sound", cminorsel_eval_context + (
      $|∀ v : Val, ∀ a : Cminorsel_expr, ∀ n : \{word},
      $|\{recognize}(a) == SOME(n) → \{eval}a, v) → v == \{ctor}(n)
    ), seq([
      @tactics.repeat_tac(@tactics.gen_tac), rw([thm(recognize)]),
      selectop_match([constant, rw([none])]),
    ]))
  }
}

///|
/// Keep both operands for the fallback. CompCert guards a folded
/// 32-bit division or remainder by zero but folds long literals
/// unconditionally. The value semantics excludes undefined results.
fn define_selectdiv_integer() -> Unit raise {
  for long in [false, true] {
    let (prefix, suffix, _, _, _) = selectop_width(long)
    let recognize = selectdiv_recognizer(long)
    let args = if long { "size, a, b, n" } else { "size, a, n" }
    for kind in ["div", "mod"] {
      for sign in ["s", "u"] {
        let op = kind + suffix + sign
        let name = "selectdiv_" + op
        let base = prefix + op + "_base(a, b)"
        let value = "integers_\{kind}\{sign}(k, n)"
        let folded = if long { "selectlong_longconst(\{value})" } else {
          "if n == integers_zero { \{base} } else { \{selectdiv_literal(value)} }"
        }
        def(name, (
          #|∀ size : Bool, ∀ a : Cminorsel_expr, ∀ b : Cminorsel_expr,
          $|\{name}(size, a, b) == (match (\{recognize}(b), \{recognize}(a)) {
          $|  (SOME(n), SOME(k)) => \{folded};
          $|  (SOME(n), other) => \{name}imm(\{args});
          $|  rest => \{base}
          #|})
        ))
      }
    }
  }
}

///|
fn prove_selectdiv_integer() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let eval = selectop_eval
  // The pattern equations describe the recognizer results. Orient them
  // toward SOME to reduce the match without expanding either operand.
  let expose = seq([
    @tactics.rule_assum_tac(h => @equal.sym(h)),
    @simp.asm_rewrite_tac(@list.List([])),
  ])
  let inputs = seq([@tactics.disch_tac, @tactics.disch_tac])
  let option = [@ind_types.injectivity("option"), @ind_types.distinctness("option")]
  let literal = rw([thm("selectlong_longconst")] + selectop_eval_rules())
  for long in [false, true] {
    let (prefix, suffix, word, ctor, _) = selectop_width(long)
    let sound = thm(selectdiv_recognizer(long) + "_sound")
    let identify = (v : String, n : String) =>
      @tactics.thenl(@tactics.subgoal_then(
        @common.tm("(\{v} : Val) == \{ctor}((\{n} : \{word}))"),
        h => @tactics.subst_all_tac(h),
      ), @list.List([op_meson([sound]), @tactics.all_tac]))
    for kind in ["div", "mod"] {
      for sign in ["s", "u"] {
        let op = kind + suffix + sign
        let name = "selectdiv_" + op
        let direct = @tactics.match_accept_tac(thm(prefix + "eval_" + op + "_base"))
        let fold = seq([
          inputs, identify("x", "k"), identify("y", "n"),
          rw([thm("val_" + op)]), @class.cond_cases_tac,
          rw(option), @tactics.disch_tac, subst_vars(), selectop_exact(), literal,
        ])
        let both = if long { fold } else {
          @tactics.thenl(@class.cond_cases_tac, @list.List([direct, fold]))
        }
        let imm = thm("selectdiv_eval_" + op + "imm")
        let immediate = seq([
          inputs, identify("y", "n"), @tactics.disch_tac, op_meson([imm]),
        ])
        lemma("selectdiv_eval_" + op, cminorsel_eval_context + (
          #|∀ size : Bool, ∀ a : Cminorsel_expr, ∀ b : Cminorsel_expr,
          #|∀ x : Val, ∀ y : Val, ∀ z : Val,
          $|\{eval}a, x) → \{eval}b, y) → val_\{op}(x, y) == SOME(z) →
          $|  (∃ v : Val, \{eval}\{name}(size, a, b), v) && val_lessdef(z, v))
        ), seq([
          gens, rw([thm(name)]), selectop_match([seq([expose, both]), seq([expose, immediate]), direct]),
        ]))
      }
    }
  }
}
