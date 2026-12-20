// CompCert's lib/Zbits.v (v3.18), the part that Integers needs on words:
// congruence modulo an integer (section EQ_MODULO) and zero and sign
// extension, with the two lemmas of Coq's Zpower they use.
// zbits_one_bits.mbt covers Z_one_bits, powerserie, and their range
// and reconstruction lemmas for constant multiplication.
// zbits_power2.mbt proves P_is_power2 and Z_is_power2 properties and
// describes the set bits of zero and powers of two.
//
// Differences from Coq:
// - the section variable `modul` is eqmod's first argument; the
//   hypothesis `modul > 0` is a premise of the three lemmas that use it
//   (eqmod_small_eq, eqmod_mod_eq, eqmod_mod);
// - Zzero_ext and Zsign_ext are defined by what they compute, not by
//   Z.iter over bits: Zzero_ext n x is x mod 2^n (0 if n < 0), as Coq's
//   Zzero_ext_mod states, and Zsign_ext n x is the representative of x
//   modulo 2^n in [-2^(n-1), 2^(n-1)) (0 if n <= 0), as Zsign_ext_range and
//   eqmod_Zsign_ext state. The names are zzero_ext and zsign_ext.
// - Integers' bitwise operations are word operations (see integers.mbt),
//   so the bit-level part of Zbits (Z.testbit, Zshiftin and their
//   lemmas, Z_mod_two_p) is not needed and not ported. Also not ported,
//   until a file needs them: Zsize (Int.size),
//   Zextract_u, Zextract_s and Zinsert (Int's bitfield operations), the
//   lemmas about Z.shiftl, Z.shiftr and Z.quot, and the range lemmas
//   (Zbits_unsigned_range ... Zdiv_signed_range); Zsign_ext_zero_ext, which
//   is stated with Z.testbit.

///|
fn define_zbits() -> Unit raise {
  let _ = def(
    "eqmod",
    "∀ modul : Int, ∀ x : Int, ∀ y : Int, eqmod(modul, x, y) == (∃ k : Int, x == k * modul + y)",
  )
  let _ = def(
    "zzero_ext",
    "∀ n : Int, ∀ x : Int, zzero_ext(n, x) == (if n < \{z0} { \{z0} } else { zmod(x, two_p(n)) })",
  )
  let _ = def(
    "zsign_ext",
    "∀ n : Int, ∀ x : Int, zsign_ext(n, x) == (if n <= \{z0} { \{z0} } else { if zmod(x, two_p(n)) < two_p(n - int_of_num(1)) { zmod(x, two_p(n)) } else { zmod(x, two_p(n)) - two_p(n) } })",
  )
}

///|
fn prove_zbits() -> Unit raise {
  let tp_num = thm("two_p_num")
  let eqmod = thm("eqmod")
  // Coq's Zpower
  let tp_pos = lemma(
    "two_p_gt_ZERO",
    "∀ x : Int, \{z0} <= x → two_p(x) > \{z0}",
    seq([
      strip(),
      nonneg("x"),
      rw([tp_num, int_arith_rule("∀ x : Int, ∀ y : Int, (x > y) == (y < x)"), @int.thm("INT_OF_NUM_LT"), @arith.thm("EXP_LT_0")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
  let tp_s = lemma(
    "two_p_S",
    "∀ x : Int, \{z0} <= x → two_p(x + int_of_num(1)) == int_of_num(2) * two_p(x)",
    seq([
      strip(),
      nonneg("x"),
      rw([
        @int.thm("INT_OF_NUM_ADD"),
        tp_num,
        @arith.thm("EXP_ADD"),
        @arith.thm("EXP_1"),
        arith_rule("∀ a : Num, a * 2 == 2 * a"),
        @int.thm("INT_OF_NUM_MUL"),
      ]),
    ]),
  )
  let _ = lemma(
    "eqmod_refl",
    "∀ modul : Int, ∀ x : Int, eqmod(modul, x, x)",
    seq([rw([eqmod]), by_rule(@int.integer_rule)]),
  )
  let _ = lemma(
    "eqmod_refl2",
    "∀ modul : Int, ∀ x : Int, ∀ y : Int, x == y → eqmod(modul, x, y)",
    seq([rw([eqmod]), by_rule(@int.integer_rule)]),
  )
  let _ = lemma(
    "eqmod_sym",
    "∀ modul : Int, ∀ x : Int, ∀ y : Int, eqmod(modul, x, y) → eqmod(modul, y, x)",
    seq([rw([eqmod]), by_rule(@int.integer_rule)]),
  )
  let _ = lemma(
    "eqmod_trans",
    "∀ modul : Int, ∀ x : Int, ∀ y : Int, ∀ z : Int, eqmod(modul, x, y) && eqmod(modul, y, z) → eqmod(modul, x, z)",
    seq([rw([eqmod]), by_rule(@int.integer_rule)]),
  )
  let _ = lemma(
    "eqmod_small_eq",
    "∀ modul : Int, ∀ x : Int, ∀ y : Int, modul > \{z0} && eqmod(modul, x, y) && \{z0} <= x && x < modul && \{z0} <= y && y < modul → x == y",
    seq([
      rw([eqmod]),
      strip(),
      have("rem(x, modul) == y", seq([
        @tactics.match_mp_tac(@int.thm("INT_REM_UNIQ")),
        @tactics.exists_tac(tm("(k : Int)")),
        asm_rw([]),
        asm_int_arith(),
      ])),
      have("rem(x, modul) == x", seq([@tactics.match_mp_tac(@int.thm("INT_REM_LT")), asm_int_arith()])),
      asm_int_arith(),
    ]),
  )
  let _ = lemma(
    "eqmod_mod_eq",
    "∀ modul : Int, ∀ x : Int, ∀ y : Int, modul > \{z0} && eqmod(modul, x, y) → zmod(x, modul) == zmod(y, modul)",
    seq([
      rw([eqmod]),
      strip(),
      have("\{z0} < modul", asm_int_arith()),
      asm_simp([thm("zmod_pos"), @int.thm("INT_REM_EQ")]),
      @tactics.try_tac(@tactics.first_x_assum(th => @tactics.subst_all_tac(th))),
      by_rule(@int.integer_rule),
    ]),
  )
  let _ = lemma(
    "eqmod_mod",
    "∀ modul : Int, ∀ x : Int, modul > \{z0} → eqmod(modul, x, zmod(x, modul))",
    seq([
      rw([eqmod]),
      strip(),
      have("\{z0} < modul", asm_int_arith()),
      asm_simp([thm("zmod_pos"), @int.thm("INT_REM_DIV")]),
      @tactics.exists_tac(tm("div((x : Int), (modul : Int))")),
      int_arith(),
    ]),
  )
  let _ = lemma(
    "eqmod_add",
    "∀ modul : Int, ∀ a : Int, ∀ b : Int, ∀ c : Int, ∀ d : Int, eqmod(modul, a, b) && eqmod(modul, c, d) → eqmod(modul, a + c, b + d)",
    seq([rw([eqmod]), by_rule(@int.integer_rule)]),
  )
  let _ = lemma(
    "eqmod_neg",
    "∀ modul : Int, ∀ x : Int, ∀ y : Int, eqmod(modul, x, y) → eqmod(modul, -x, -y)",
    seq([rw([eqmod]), by_rule(@int.integer_rule)]),
  )
  let _ = lemma(
    "eqmod_sub",
    "∀ modul : Int, ∀ a : Int, ∀ b : Int, ∀ c : Int, ∀ d : Int, eqmod(modul, a, b) && eqmod(modul, c, d) → eqmod(modul, a - c, b - d)",
    seq([rw([eqmod]), by_rule(@int.integer_rule)]),
  )
  let _ = lemma(
    "eqmod_mult",
    "∀ modul : Int, ∀ a : Int, ∀ b : Int, ∀ c : Int, ∀ d : Int, eqmod(modul, a, c) && eqmod(modul, b, d) → eqmod(modul, a * b, c * d)",
    seq([rw([eqmod]), by_rule(@int.integer_rule)]),
  )
  let _ = lemma(
    "eqmod_divides",
    "∀ n : Int, ∀ m : Int, ∀ x : Int, ∀ y : Int, eqmod(n, x, y) && (∃ c : Int, n == c * m) → eqmod(m, x, y)",
    seq([rw([eqmod]), by_rule(@int.integer_rule)]),
  )
  let zzero = thm("zzero_ext")
  let zsign = thm("zsign_ext")
  let _ = lemma(
    "Zzero_ext_mod",
    "∀ n : Int, ∀ x : Int, \{z0} <= n → zzero_ext(n, x) == zmod(x, two_p(n))",
    seq([strip(), have("!(n < \{z0})", asm_int_arith()), asm_rw([zzero])]),
  )
  // two_p(n) is positive and zmod by it is rem
  let tp_rem = (n : String) => seq([
    have("two_p(\{n}) > \{z0}", seq([@tactics.match_mp_tac(tp_pos), asm_int_arith()])),
    have("\{z0} < two_p(\{n})", asm_int_arith()),
    asm_simp([thm("zmod_pos")]),
  ])
  let _ = lemma(
    "Zzero_ext_range",
    "∀ n : Int, ∀ x : Int, \{z0} <= n → \{z0} <= zzero_ext(n, x) && zzero_ext(n, x) < two_p(n)",
    seq([
      strip(),
      have("!(n < \{z0})", asm_int_arith()),
      asm_rw([zzero]),
      tp_rem("n"),
      asm_simp([@int.thm("INT_REM_POS"), @int.thm("INT_LT_REM"), int_arith_rule("∀ x : Int, !(x == \{z0}) == (x < \{z0} || \{z0} < x)")]),
    ]),
  )
  let _ = lemma(
    "eqmod_Zzero_ext",
    "∀ n : Int, ∀ x : Int, \{z0} <= n → eqmod(two_p(n), zzero_ext(n, x), x)",
    seq([
      strip(),
      have("!(n < \{z0})", asm_int_arith()),
      asm_rw([zzero, eqmod]),
      tp_rem("n"),
      rw([@int.thm("INT_REM_DIV")]),
      @tactics.exists_tac(tm("-div((x : Int), two_p((n : Int)))")),
      by_rule(@int.int_ring),
    ]),
  )
  // for 0 < n, two_p(n) is 2 * two_p(n - 1), and two_p(n - 1) is positive
  let tp_pred = seq([
    have("two_p(n) == int_of_num(2) * two_p(n - int_of_num(1))", seq([
      @tactics.mp_tac(@bool.spec(tm("(n : Int) - int_of_num(1)"), tp_s)),
      rw([int_arith_rule("∀ n : Int, n - int_of_num(1) + int_of_num(1) == n")]),
      @tactics.disch_then(th => @tactics.match_mp_tac(th)),
      asm_int_arith(),
    ])),
    have("two_p(n - int_of_num(1)) > \{z0}", seq([@tactics.match_mp_tac(tp_pos), asm_int_arith()])),
  ])
  let rem_bounds = seq([
    have("\{z0} <= rem(x, two_p(n))", seq([@tactics.match_mp_tac(@int.thm("INT_REM_POS")), asm_int_arith()])),
    have("rem(x, two_p(n)) < two_p(n)", seq([@tactics.match_mp_tac(@int.thm("INT_LT_REM")), asm_int_arith()])),
  ])
  let _ = lemma(
    "Zsign_ext_range",
    "∀ n : Int, ∀ x : Int, \{z0} < n → -two_p(n - int_of_num(1)) <= zsign_ext(n, x) && zsign_ext(n, x) < two_p(n - int_of_num(1))",
    seq([
      strip(),
      have("!(n <= \{z0})", asm_int_arith()),
      asm_rw([zsign]),
      tp_pred,
      tp_rem("n"),
      rem_bounds,
      @class.cond_cases_tac,
      asm_int_arith(),
    ]),
  )
  let _ = lemma(
    "eqmod_Zsign_ext",
    "∀ n : Int, ∀ x : Int, \{z0} <= n → eqmod(two_p(n), zsign_ext(n, x), x)",
    seq([
      strip(),
      rw([zsign, eqmod]),
      @tactics.thenl(@class.cond_cases_tac, @list.List([
        // n = 0, and two_p(0) = 1
        seq([
          have("n == \{z0}", asm_int_arith()),
          asm_rw([tp_num, @arith.thm("EXP")]),
          @tactics.exists_tac(tm("-(x : Int)")),
          by_rule(@int.int_ring),
        ]),
        seq([
          tp_rem("n"),
          rw([@int.thm("INT_REM_DIV")]),
          @class.cond_cases_tac,
          @tactics.first(@list.List([
            seq([@tactics.exists_tac(tm("-div((x : Int), two_p((n : Int)))")), by_rule(@int.int_ring)]),
            seq([
              @tactics.exists_tac(tm("-div((x : Int), two_p((n : Int))) - int_of_num(1)")),
              by_rule(@int.int_ring),
            ]),
          ])),
        ]),
      ])),
    ]),
  )
}
