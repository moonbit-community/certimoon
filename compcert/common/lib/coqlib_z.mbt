// CompCert's lib/Coqlib.v, continued: definitions and theorems over Z.
//
// Differences from Coq:
// - Z is HOL's Int. Coq's Z.div and Z.modulo (rounding down) are zdiv and
//   zmod, defined through HOL's div and rem (which round so that the
//   remainder is nonnegative); for a positive divisor they agree
//   (zdiv_pos, zmod_pos). Coq's Z.quot and Z.rem (rounding towards zero)
//   are zquot and zrem. Z.to_nat is z_to_nat (0 on negative numbers, as
//   in Coq; HOL's num_of_int is unspecified there). Z.max is HOL's max.
// - Only the lemmas the slice uses are ported (see compcert/PLAN.md); the
//   others are listed here and are ported when a file needs them:
//   two_p_strict, two_p_strict_2, two_p_is_exp_2, Zmin_spec,
//   Zmax_bound_l, Zmax_bound_r, Zdiv_interval_2, Zmod_recombine,
//   Zdivide_interval, Z_to_nat_max, align_lt, align_same, floor_divides,
//   floor_same, and floor_align_interval.

///|
let z0 : String = "int_of_num(0)"

///|
fn define_coqlib_z() -> Unit raise {
  let tpn = def("two_power_nat", "∀ n : Num, two_power_nat(n) == int_of_num(EXP(2, n))")
  let tp = def(
    "two_p",
    "∀ x : Int, two_p(x) == (if x < \{z0} { \{z0} } else { int_of_num(EXP(2, num_of_int(x))) })",
  )
  let zdiv = def(
    "zdiv",
    "∀ a : Int, ∀ b : Int, zdiv(a, b) == (if b == \{z0} { \{z0} } else { if \{z0} < b { div(a, b) } else { div(-a, -b) } })",
  )
  let zmod = def("zmod", "∀ a : Int, ∀ b : Int, zmod(a, b) == a - b * zdiv(a, b)")
  let _ = def(
    "zquot",
    "∀ a : Int, ∀ b : Int, zquot(a, b) == (if (a < \{z0}) == (b < \{z0}) { div(abs(a), abs(b)) } else { -div(abs(a), abs(b)) })",
  )
  let _ = def("zrem", "∀ a : Int, ∀ b : Int, zrem(a, b) == a - b * zquot(a, b)")
  let to_nat = def("z_to_nat", "∀ z : Int, z_to_nat(z) == num_of_int(max(z, \{z0}))")
  let align = def(
    "align",
    "∀ n : Int, ∀ amount : Int, align(n, amount) == zdiv(n + amount - int_of_num(1), amount) * amount",
  )
  let zdiv_pos = lemma(
    "zdiv_pos",
    "∀ a : Int, ∀ b : Int, \{z0} < b → zdiv(a, b) == div(a, b)",
    seq([strip(), have("!(b == \{z0})", asm_int_arith()), asm_rw([zdiv])]),
  )
  let zmod_pos = lemma(
    "zmod_pos",
    "∀ a : Int, ∀ b : Int, \{z0} < b → zmod(a, b) == rem(a, b)",
    seq([strip(), asm_simp([zmod, zdiv_pos, @int.thm("INT_REM_DIV")]), int_arith()]),
  )
  let tp_num = lemma(
    "two_p_num",
    "∀ n : Num, two_p(int_of_num(n)) == int_of_num(EXP(2, n))",
    rw([tp, @int.thm("INT_OF_NUM_LT"), arith_rule("∀ n : Num, (n < 0) == false"), @int.thm("NUM_OF_INT_OF_NUM")]),
  )
  let _ = lemma(
    "two_power_nat_O",
    "two_power_nat(0) == int_of_num(1)",
    seq([rw([tpn]), @tactics.conv_tac(@calc_num.num_reduce_conv)]),
  )
  let _ = lemma(
    "two_power_nat_pos",
    "∀ n : Num, two_power_nat(n) > \{z0}",
    seq([
      rw([tpn, int_arith_rule("∀ x : Int, ∀ y : Int, (x > y) == (y < x)"), @int.thm("INT_OF_NUM_LT"), @arith.thm("EXP_LT_0")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
  let _ = lemma(
    "two_p_is_exp",
    "∀ x : Int, ∀ y : Int, \{z0} <= x → \{z0} <= y → two_p(x + y) == two_p(x) * two_p(y)",
    seq([
      strip(),
      nonneg("x"),
      nonneg("y"),
      rw([@int.thm("INT_OF_NUM_ADD"), tp_num, @arith.thm("EXP_ADD"), @int.thm("INT_OF_NUM_MUL")]),
    ]),
  )
  let _ = lemma(
    "two_power_nat_two_p",
    "∀ x : Num, two_power_nat(x) == two_p(int_of_num(x))",
    rw([tpn, tp_num]),
  )
  let _ = lemma(
    "two_p_monotone",
    "∀ x : Int, ∀ y : Int, \{z0} <= x && x <= y → two_p(x) <= two_p(y)",
    seq([
      strip(),
      nonneg("x"),
      nonneg("y"),
      @tactics.repeat_tac(@tactics.first_x_assum(th => @tactics.mp_tac(th))),
      rw([tp_num, @int.thm("INT_OF_NUM_LE"), @arith.thm("LE_EXP")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      arith(),
    ]),
  )
  let _ = lemma(
    "two_p_monotone_strict",
    "∀ x : Int, ∀ y : Int, \{z0} <= x && x < y → two_p(x) < two_p(y)",
    seq([
      strip(),
      nonneg("x"),
      nonneg("y"),
      @tactics.repeat_tac(@tactics.first_x_assum(th => @tactics.mp_tac(th))),
      rw([tp_num, @int.thm("INT_OF_NUM_LE"), @int.thm("INT_OF_NUM_LT"), @arith.thm("LT_EXP")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      arith(),
    ]),
  )
  let _ = lemma(
    "Zmax_spec",
    "∀ x : Int, ∀ y : Int, max(x, y) == (if y < x { x } else { y })",
    seq([strip(), @class.cond_cases_tac, asm_int_arith()]),
  )
  let _ = lemma(
    "Z_div_mod_eq",
    "∀ a : Int, ∀ b : Int, b > \{z0} → a == b * zdiv(a, b) + zmod(a, b)",
    seq([rw([zmod]), int_arith()]),
  )
  let _ = lemma(
    "Zmod_unique",
    "∀ x : Int, ∀ y : Int, ∀ a : Int, ∀ b : Int, x == a * y + b → \{z0} <= b && b < y → zmod(x, y) == b",
    seq([
      strip(),
      have("\{z0} < y", asm_int_arith()),
      asm_simp([zmod_pos]),
      @tactics.match_mp_tac(@int.thm("INT_REM_UNIQ")),
      @tactics.exists_tac(tm("(a : Int)")),
      asm_int_arith(),
    ]),
  )
  let _ = lemma(
    "Zdiv_unique",
    "∀ x : Int, ∀ y : Int, ∀ a : Int, ∀ b : Int, x == a * y + b → \{z0} <= b && b < y → zdiv(x, y) == a",
    seq([
      strip(),
      have("\{z0} < y", asm_int_arith()),
      asm_simp([zdiv_pos]),
      @tactics.match_mp_tac(@int.thm("INT_DIV_UNIQ")),
      @tactics.exists_tac(tm("(b : Int)")),
      asm_int_arith(),
    ]),
  )
  let _ = lemma(
    "Zdiv_Zdiv",
    "∀ a : Int, ∀ b : Int, ∀ c : Int, b > \{z0} → c > \{z0} → zdiv(zdiv(a, b), c) == zdiv(a, b * c)",
    seq([
      strip(),
      have("\{z0} < b", asm_int_arith()),
      have("\{z0} < c", asm_int_arith()),
      have("\{z0} <= b", asm_int_arith()),
      have("\{z0} < b * c", seq([@tactics.match_mp_tac(@int.thm("INT_LT_MUL")), asm_int_arith()])),
      asm_simp([zdiv_pos, @int.thm("INT_DIV_DIV")]),
    ]),
  )
  let _ = lemma(
    "Zdiv_interval_1",
    "∀ lo : Int, ∀ hi : Int, ∀ a : Int, ∀ b : Int, lo <= \{z0} → hi > \{z0} → b > \{z0} → lo * b <= a && a < hi * b → lo <= zdiv(a, b) && zdiv(a, b) < hi",
    seq([
      strip(),
      have("\{z0} < b", asm_int_arith()),
      asm_simp([zdiv_pos, @int.thm("INT_LE_DIV_EQ"), @int.thm("INT_DIV_LT_EQ")]),
      asm_int_arith(),
    ]),
  )
  let _ = lemma(
    "Z_to_nat_neg",
    "∀ n : Int, n <= \{z0} → z_to_nat(n) == 0",
    seq([strip(), have("max(n, \{z0}) == \{z0}", asm_int_arith()), asm_rw([to_nat, @int.thm("NUM_OF_INT_OF_NUM")])]),
  )
  let floor = def(
    "floor",
    "∀ x : Int, ∀ y : Int, floor(x, y) == zdiv(x, y) * y",
  )
  let floor_interval = lemma(
    "floor_interval",
    "∀ x : Int, ∀ y : Int, y > \{z0} → floor(x, y) <= x && x < floor(x, y) + y",
    seq([
      strip(),
      have("\{z0} < y", asm_int_arith()),
      have("!(y == \{z0})", asm_int_arith()),
      have("abs(y) == y", seq([rw([@int.thm("INT_ABS_REFL")]), asm_int_arith()])),
      @tactics.mp_tac(@bool.specl(@list.List([tm("(x : Int)"), tm("(y : Int)")]), @int.thm("INT_DIVISION"))),
      asm_simp([floor, zdiv_pos]),
      asm_int_arith(),
    ]),
  )
  let _ = lemma(
    "align_le",
    "∀ x : Int, ∀ y : Int, y > \{z0} → x <= align(x, y)",
    seq([
      strip(),
      @tactics.mp_tac(@bool.specl(@list.List([tm("(x : Int) + y - int_of_num(1)"), tm("(y : Int)")]), floor_interval)),
      asm_rw([floor, align]),
      asm_int_arith(),
    ]),
  )
  let _ = lemma(
    "align_divides",
    "∀ x : Int, ∀ y : Int, y > \{z0} → divides(y, align(x, y))",
    seq([
      rw([align, @int.thm("int_divides")]),
      strip(),
      @tactics.exists_tac(tm("zdiv((x : Int) + y - int_of_num(1), y)")),
      int_arith(),
    ]),
  )
}
