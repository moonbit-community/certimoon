// CompCert's lib/Floats.v (v3.18), as far as the slice needs it: the type
// of floats, their comparisons, their bit encoding, and the arithmetic and
// most conversions as uninterpreted constants (compcert/PLAN.md, decision 4).
//
// Differences from Coq:
// - float is Word[64] and float32 is Word[32]: a float is its IEEE 754 bit
//   pattern, so to_bits and of_bits are the identity. Float.x is float_x
//   and Float32.x is float32_x.
// - compare is defined on the bit patterns, as Flocq's Bcompare computes
//   it: NONE if either operand is a NaN, and otherwise the order of the
//   values, where +0 and -0 are equal. Without NaNs, the order of the
//   values is the order of ieee_key: the bits below the sign bit, negated
//   when the sign bit is set. ieee_is_nan, ieee_key and ieee_compare take
//   the widths of the mantissa and of the exponent (52 and 11 for float,
//   23 and 8 for float32).
// - The arithmetic (neg, abs, add, sub, mul, div, float_sqrt), the conversions (to_int,
//   of_single, ...) use new_constant and add no axioms. Float.of_int and
//   Float32.of_int map signed integer zero to positive zero, as required
//   by Asmgen's use of fcvt.d.w and fcvt.s.w with X0. Both conversions
//   remain abstract for nonzero inputs.
// - Coq's Datatypes.comparison is Coq_comparison (Eq, Lt, Gt), and CompOpp
//   is comp_opp. cmp_of_comparison's or-patterns are disjunctions.
// - Not ported: the NaN payloads (quiet_nan_64, expand_nan, binop_nan,
//   ...), fma, from_parsed, exact_inverse, and the lemmas on the
//   arithmetic (add_commut, mul_commut, mul2_add, div_mul_inverse,
//   of_intu_of_int_1, ...). They need IEEE 754 arithmetic; the slice does
//   not use them.

///|
fn define_floats() -> Unit raise {
  let _ = datatype("coq_comparison", "enum Coq_comparison { Eq; Lt; Gt }")
  let _ = def(
    "comp_opp",
    "(comp_opp : (Coq_comparison) -> Coq_comparison)(Eq) == Eq && comp_opp(Lt) == Gt && comp_opp(Gt) == Lt",
  )
  let _ = def(
    "cmp_of_comparison",
    "(cmp_of_comparison : (Comparison, Option[Coq_comparison]) -> Bool)(Ceq, x) == (x == SOME(Eq)) && cmp_of_comparison(Cne, x) == !(x == SOME(Eq)) && cmp_of_comparison(Clt, x) == (x == SOME(Lt)) && cmp_of_comparison(Cle, x) == (x == SOME(Lt) || x == SOME(Eq)) && cmp_of_comparison(Cgt, x) == (x == SOME(Gt)) && cmp_of_comparison(Cge, x) == (x == SOME(Gt) || x == SOME(Eq))",
  )
  let _ = def(
    "ordered_of_comparison",
    "∀ x : Option[Coq_comparison], ordered_of_comparison(x) == !(x == NONE)",
  )
  let mw = "∀ mw : Num, ∀ ew : Num, "
  let _ = def(
    "ieee_is_nan",
    mw +
    "∀ u : Int, ieee_is_nan(mw, ew, u) == (zmod(zdiv(u, two_power_nat(mw)), two_power_nat(ew)) == two_power_nat(ew) - int_of_num(1) && !(zmod(u, two_power_nat(mw)) == int_of_num(0)))",
  )
  let _ = def(
    "ieee_key",
    mw +
    "∀ u : Int, ieee_key(mw, ew, u) == (if zmod(zdiv(u, two_power_nat(mw + ew)), int_of_num(2)) == int_of_num(0) { zmod(u, two_power_nat(mw + ew)) } else { -zmod(u, two_power_nat(mw + ew)) })",
  )
  let _ = def(
    "ieee_compare",
    mw +
    "∀ u : Int, ∀ v : Int, ieee_compare(mw, ew, u, v) == (if ieee_is_nan(mw, ew, u) || ieee_is_nan(mw, ew, v) { NONE } else { if ieee_key(mw, ew, u) < ieee_key(mw, ew, v) { SOME(Lt) } else { if ieee_key(mw, ew, u) == ieee_key(mw, ew, v) { SOME(Eq) } else { SOME(Gt) } } })",
  )
  for p in [("float", "Word[64]", "52", "11"), ("float32", "Word[32]", "23", "8")] {
    let (f, t, m, e) = p
    let _ = def("\{f}_zero", "(\{f}_zero : \{t}) == integers_zero")
    for op in ["neg", "abs"] {
      constant("\{f}_\{op}", "(\{t}) -> \{t}")
    }
    for op in ["add", "sub", "mul", "div"] {
      constant("\{f}_\{op}", "(\{t}, \{t}) -> \{t}")
    }
    constant("\{f}_to_int", "(\{t}) -> Option[Word[32]]")
    constant("\{f}_to_intu", "(\{t}) -> Option[Word[32]]")
    constant("\{f}_to_long", "(\{t}) -> Option[Word[64]]")
    constant("\{f}_to_longu", "(\{t}) -> Option[Word[64]]")
    constant("\{f}_of_int_nonzero", "(Word[32]) -> \{t}")
    let convert = def("\{f}_of_int", (
      $|∀ n : Word[32], \{f}_of_int(n) ==
      $|  (if n == integers_zero { \{f}_zero } else { \{f}_of_int_nonzero(n) })
    ))
    let _ = lemma("\{f}_of_int_zero", "\{f}_of_int(integers_zero) == \{f}_zero", rw([convert]))
    constant("\{f}_of_intu", "(Word[32]) -> \{t}")
    constant("\{f}_of_long", "(Word[64]) -> \{t}")
    constant("\{f}_of_longu", "(Word[64]) -> \{t}")
    let _ = def(
      "\{f}_compare",
      "∀ f1 : \{t}, ∀ f2 : \{t}, \{f}_compare(f1, f2) == ieee_compare(\{m}, \{e}, int_of_num(val(f1)), int_of_num(val(f2)))",
    )
    let _ = def(
      "\{f}_cmp",
      "∀ c : Comparison, ∀ f1 : \{t}, ∀ f2 : \{t}, \{f}_cmp(c, f1, f2) == cmp_of_comparison(c, \{f}_compare(f1, f2))",
    )
    let _ = def(
      "\{f}_ordered",
      "∀ f1 : \{t}, ∀ f2 : \{t}, \{f}_ordered(f1, f2) == ordered_of_comparison(\{f}_compare(f1, f2))",
    )
    let bits = if f == "float" { "Word[64]" } else { "Word[32]" }
    let _ = def("\{f}_to_bits", "∀ x : \{t}, \{f}_to_bits(x) == (x : \{bits})")
    let _ = def("\{f}_of_bits", "∀ b : \{bits}, \{f}_of_bits(b) == (b : \{t})")
  }
  constant("float_sqrt", "(Word[64]) -> Word[64]")
  constant("float_of_single", "(Word[32]) -> Word[64]")
  constant("float_to_single", "(Word[64]) -> Word[32]")
  let _ = def(
    "float_from_words",
    "∀ hi : Word[32], ∀ lo : Word[32], float_from_words(hi, lo) == float_of_bits(int64_ofwords(hi, lo))",
  )
}

///|
fn prove_floats() -> Unit raise {
  let cmp_of = thm("cmp_of_comparison")
  let opt_distinct = @ind_types.distinctness("option")
  let opt_inj = @ind_types.injectivity("option")
  let cc_distinct = @ind_types.distinctness("coq_comparison")
  let cases = (v : String, ty : String, name : String) => @tactics.struct_cases_tac(
    @bool.ispec(tm("(\{v} : \{ty})"), @ind_types.cases(name)),
  )
  // every case of x : Option[Coq_comparison]
  let x_cases = seq([
    cases("x", "Option[Coq_comparison]", "option"),
    @tactics.try_tac(cases("a", "Coq_comparison", "coq_comparison")),
    rw([cmp_of, opt_distinct, opt_inj, cc_distinct, thm("option_map"), thm("comp_opp")]),
  ])
  let _ = lemma(
    "cmp_of_comparison_swap",
    "∀ c : Comparison, ∀ x : Option[Coq_comparison], cmp_of_comparison(swap_comparison(c), x) == cmp_of_comparison(c, option_map(comp_opp, x))",
    seq([
      @tactics.gen_tac,
      cases("c", "Comparison", "comparison"),
      @tactics.gen_tac,
      rw([thm("swap_comparison")]),
      x_cases,
    ]),
  )
  let x = "∀ x : Option[Coq_comparison], "
  let ne_eq = lemma(
    "cmp_of_comparison_ne_eq",
    x + "cmp_of_comparison(Cne, x) == !cmp_of_comparison(Ceq, x)",
    seq([@tactics.gen_tac, x_cases]),
  )
  let lt_eq_false = lemma(
    "cmp_of_comparison_lt_eq_false",
    x + "cmp_of_comparison(Clt, x) → cmp_of_comparison(Ceq, x) → F",
    seq([@tactics.gen_tac, x_cases]),
  )
  let le_lt_eq = lemma(
    "cmp_of_comparison_le_lt_eq",
    x + "cmp_of_comparison(Cle, x) == (cmp_of_comparison(Clt, x) || cmp_of_comparison(Ceq, x))",
    seq([@tactics.gen_tac, x_cases]),
  )
  let gt_eq_false = lemma(
    "cmp_of_comparison_gt_eq_false",
    x + "cmp_of_comparison(Cgt, x) → cmp_of_comparison(Ceq, x) → F",
    seq([@tactics.gen_tac, x_cases]),
  )
  let ge_gt_eq = lemma(
    "cmp_of_comparison_ge_gt_eq",
    x + "cmp_of_comparison(Cge, x) == (cmp_of_comparison(Cgt, x) || cmp_of_comparison(Ceq, x))",
    seq([@tactics.gen_tac, x_cases]),
  )
  let lt_gt_false = lemma(
    "cmp_of_comparison_lt_gt_false",
    x + "cmp_of_comparison(Clt, x) → cmp_of_comparison(Cgt, x) → F",
    seq([@tactics.gen_tac, x_cases]),
  )
  // Flocq's Bcompare_swap, on the bit patterns
  let ieee_swap = lemma(
    "ieee_compare_swap",
    "∀ mw : Num, ∀ ew : Num, ∀ u : Int, ∀ v : Int, ieee_compare(mw, ew, v, u) == option_map(comp_opp, ieee_compare(mw, ew, u, v))",
    seq([
      strip(),
      rw([thm("ieee_compare")]),
      @tactics.repeat_tac(@class.cond_cases_tac),
      rw([thm("option_map"), thm("comp_opp")]),
      @tactics.try_tac(asm_int_arith()),
      @tactics.try_tac(meson([])),
    ]),
  )
  for p in [("float", "Word[64]"), ("float32", "Word[32]")] {
    let (f, t) = p
    let cmp = thm("\{f}_cmp")
    let xy = "∀ f1 : \{t}, ∀ f2 : \{t}, "
    let _ = lemma(
      "\{f}_cmp_swap",
      "∀ c : Comparison, " + xy + "\{f}_cmp(swap_comparison(c), f1, f2) == \{f}_cmp(c, f2, f1)",
      seq([
        strip(),
        rw([cmp, thm("\{f}_compare"), thm("cmp_of_comparison_swap"), @equal.gsym(ieee_swap)]),
      ]),
    )
    let _ = lemma("\{f}_cmp_ne_eq", xy + "\{f}_cmp(Cne, f1, f2) == !\{f}_cmp(Ceq, f1, f2)", rw([cmp, ne_eq]))
    let _ = lemma(
      "\{f}_cmp_lt_eq_false",
      xy + "\{f}_cmp(Clt, f1, f2) → \{f}_cmp(Ceq, f1, f2) → F",
      seq([rw([cmp]), meson([lt_eq_false])]),
    )
    let _ = lemma(
      "\{f}_cmp_le_lt_eq",
      xy + "\{f}_cmp(Cle, f1, f2) == (\{f}_cmp(Clt, f1, f2) || \{f}_cmp(Ceq, f1, f2))",
      rw([cmp, le_lt_eq]),
    )
    let _ = lemma(
      "\{f}_cmp_gt_eq_false",
      xy + "\{f}_cmp(Cgt, f1, f2) → \{f}_cmp(Ceq, f1, f2) → F",
      seq([rw([cmp]), meson([gt_eq_false])]),
    )
    let _ = lemma(
      "\{f}_cmp_ge_gt_eq",
      xy + "\{f}_cmp(Cge, f1, f2) == (\{f}_cmp(Cgt, f1, f2) || \{f}_cmp(Ceq, f1, f2))",
      rw([cmp, ge_gt_eq]),
    )
    let _ = lemma(
      "\{f}_cmp_lt_gt_false",
      xy + "\{f}_cmp(Clt, f1, f2) → \{f}_cmp(Cgt, f1, f2) → F",
      seq([rw([cmp]), meson([lt_gt_false])]),
    )
    let bits = if f == "float" { "Word[64]" } else { "Word[32]" }
    let _ = lemma(
      "\{f}_of_to_bits",
      "∀ x : \{t}, \{f}_of_bits(\{f}_to_bits(x)) == x",
      rw([thm("\{f}_of_bits"), thm("\{f}_to_bits")]),
    )
    let _ = lemma(
      "\{f}_to_of_bits",
      "∀ b : \{bits}, \{f}_to_bits(\{f}_of_bits(b)) == b",
      rw([thm("\{f}_of_bits"), thm("\{f}_to_bits")]),
    )
  }
}
