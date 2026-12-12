// CompCert v3.18, backend/SelectDiv.vp and SelectDivproof.v, by Xavier
// Leroy, INRIA Paris-Rocquencourt. Copyright INRIA. Distributed under
// the INRIA Non-Commercial License Agreement. See LICENSE.
//
// This part covers the bounded search for a multiplier and shift, and
// the checks on the result at both widths. selectdiv_arith.mbt proves
// the quotient identities over mathematical integers. selectdiv_words.mbt
// proves the high-product and shift formulas at both widths. The quotient
// and remainder bodies using these multipliers are in selectdiv_mul.mbt.
// selectdiv_immediate*.mbt proves the choice of shift, mask, multiply
// or fallback for each constant divisor. selectdiv_integer.mbt handles
// the outer matches and folding. selectdiv_float.mbt proves the default
// division and the reciprocal optimization given an exact inverse law.

///|
let selectdiv_ops : Array[(String, Int, Bool)] = [
  ("divs", 32, true), ("divu", 32, false), ("divls", 64, true), ("divlu", 64, false),
]

///|
fn selectdiv_search(width : Int, signed : Bool) -> String {
  let range = if signed { width - 1 } else { width }
  let limit = "two_p(int_of_num(\{range}))"
  let nc = "\{limit} - zmod(\{limit}, d) - int_of_num(1)"
  "selectdiv_find_div_mul_params(\{width}, \{nc}, d, int_of_num(\{width}))"
}

///|
fn define_selectdiv_params() -> Unit raise {
  rec_def("selectdiv_find_div_mul_params", @nums.thm("num_RECURSION"), (
    #|(selectdiv_find_div_mul_params : (Num, Int, Int, Int) -> Option[(Int, Int)])(0, nc, d, p) == NONE &&
    #|selectdiv_find_div_mul_params(SUC(fuel), nc, d, p) ==
    #|  (if nc * (d - zmod(two_p(p), d)) < two_p(p) {
    #|     SOME((p, zdiv(two_p(p) + d - zmod(two_p(p), d), d)))
    #|   } else { selectdiv_find_div_mul_params(fuel, nc, d, p + int_of_num(1)) })
  ))
  for (op, width, signed) in selectdiv_ops {
    let w = "int_of_num(\{width})"
    let p = "(k - \{w})"
    let cmp = if signed { "<" } else { "<=" }
    let slack = if signed { "two_p(\{p} + int_of_num(1))" } else { "two_p(\{p})" }
    let scale = "two_p(\{w} + \{p})"
    let name = "selectdiv_" + op + "_mul_params"
    def(name, (
      $|∀ d : Int, \{name}(d) == (match \{selectdiv_search(width, signed)} {
      #|  SOME((k, m)) =>
      $|    if int_of_num(0) < d && \{scale} \{cmp} m * d && m * d <= \{scale} + \{slack} &&
      $|       int_of_num(0) <= m && m < two_p(\{w}) && int_of_num(0) <= \{p} && \{p} < \{w}
      $|    { SOME((\{p}, m)) } else { NONE };
      #|  other => NONE
      #|})
    ))
  }
}

///|
/// The inequalities checked after the search suffice on their own.
/// Generalizing the candidate also covers failure or exhausted fuel.
fn prove_selectdiv_params() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let none = @ind_types.distinctness("option")
  let some = @ind_types.injectivity("option")
  let fail = rw([none])
  for (op, width, signed) in selectdiv_ops {
    let name = "selectdiv_" + op + "_mul_params"
    let w = "int_of_num(\{width})"
    let half = "two_p(int_of_num(\{width - 1}))"
    let range = if signed { "-\{half} <= n && n < \{half}" } else { "int_of_num(0) <= n && n < two_p(\{w})" }
    let result = "zdiv(m * n, two_p(\{w} + p))"
    let equation = if signed {
      "zquot(n, d) == \{result} + (if n < int_of_num(0) { int_of_num(1) } else { int_of_num(0) })"
    } else { "zdiv(n, d) == \{result}" }
    // A signed dividend has one fewer magnitude bit. Transfer that
    // bit to the exponent of the allowed error.
    let law = if signed {
      let bits = "int_of_num(\{width - 1})"
      let args = ["(d : Int)", "(m : Int)", "(p : Int)"].map(tm)
      let inst = @bool.specl(@list.List([
        tm(bits), args[0], args[1], tm("(p : Int) + int_of_num(1)"),
      ]), thm("selectdiv_Zquot_mul"))
      let total = @tactics.prove(tm("\{bits} + ((p : Int) + int_of_num(1)) == \{w} + p"), @int.int_arith_tac)
      @bool.genl(@list.List(args), @simp.rewrite_rule(@list.List([total]))(inst))
    } else { thm("selectdiv_Zdiv_mul_pos") }
    let success = seq([
      rw([some, @pair.thm("PAIR_EQ")]), @tactics.strip_tac, subst_vars(),
      @tactics.repeat_tac(@tactics.strip_tac), @tactics.try_tac(@tactics.match_mp_tac(law)),
      @int.asm_int_arith_tac,
    ])
    let validate = @tactics.thenl(@class.cond_cases_tac, @list.List([success, fail]))
    lemma(name + "_sound", (
      $|∀ d : Int, ∀ m : Int, ∀ p : Int, \{name}(d) == SOME((p, m)) →
      $|  int_of_num(0) <= m && m < two_p(\{w}) && int_of_num(0) <= p && p < \{w} &&
      $|  (∀ n : Int, \{range} → \{equation})
    ), seq([
      gens, rw([thm(name)]),
      @tactics.spec_tac(tm(selectdiv_search(width, signed)), tm("(candidate : Option[(Int, Int)])")),
      @tactics.gen_tac, selectop_match([validate, fail]),
    ]))
  }
}
