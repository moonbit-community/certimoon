// CompCert v3.18, lib/Zbits.v, decomposition as a sum of powers of two.
// See zbits.mbt. HOL's Euclidean remainder and quotient by two implement
// Z.odd and Z.div2, including for negative inputs.

///|
fn prove_z_one_bits() -> Unit raise {
  let bits = def("z_one_bits", (
    #|(z_one_bits : (Num, Int, Int) -> List[Int])(0, x, i) == NIL &&
    #|z_one_bits(SUC(n), x, i) ==
    #|  (if rem(x, int_of_num(2)) == int_of_num(1) {
    #|    CONS(i, z_one_bits(n, div(x, int_of_num(2)), i + int_of_num(1)))
    #|  } else { z_one_bits(n, div(x, int_of_num(2)), i + int_of_num(1)) })
  ))
  let sum = def("powerserie", (
    #|(powerserie : (List[Int]) -> Int)(NIL) == int_of_num(0) &&
    #|powerserie(CONS(x, xs)) == two_p(x) + powerserie(xs)
  ))
  let zero = "int_of_num(0)"
  let one = "int_of_num(1)"
  let two = "int_of_num(2)"
  let half = "div((x : Int), \{two})"
  let next = "(i : Int) + \{one}"
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let range = @tactics.prove(tm((
    #|∀ n : Num, ∀ x : Int, ∀ i : Int, ∀ j : Int,
    #|MEM(j, z_one_bits(n, x, i)) → i <= j && j < i + int_of_num(n)
  )), @tactics.thenl(@nums.induct_tac, @list.List([
    rw([bits, @lists.thm("MEM")]),
    seq([
      gens, @tactics.pop_assum(ih => @tactics.mp_tac(@bool.specl(@list.List([half, next, "(j : Int)"].map(tm)), ih))),
      rw([bits, @equal.gsym(@int.thm("INT_OF_NUM_SUC"))]), @class.cond_cases_tac,
      rw([@lists.thm("MEM")]),
      @class.bool_cases_tac(tm("MEM((j : Int), z_one_bits((n : Num), \{half}, \{next}))")),
      rw([]), @tactics.mp_tac(@bool.spec(tm("(n : Num)"), @int.thm("INT_POS"))),
      int_arith(),
    ]),
  ])))
  let _ = lemma("z_one_bits_range", (
    #|∀ n : Num, ∀ x : Int, ∀ i : Int,
    #|MEM(i, z_one_bits(n, x, int_of_num(0))) → int_of_num(0) <= i && i < int_of_num(n)
  ), seq([gens, @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(range)(h))), int_arith()]))
  let succ = @tactics.prove(tm((
    $|∀ n : Num, two_power_nat(SUC(n)) == \{two} * two_power_nat(n)
  )), rw([thm("two_power_nat"), @arith.thm("EXP"), @int.thm("INT_OF_NUM_MUL")]))
  let digit = (odd : Bool) => {
    let unit = if odd { " + \{one}" } else { "" }
    let term = if odd { "p + " } else { "" }
    @tactics.prove(tm((
      $|∀ x : Int, ∀ q : Int, ∀ p : Int,
      $|x == q * \{two}\{unit} → x * p == \{term}q * (\{two} * p)
    )), seq([strip(), subst_vars(), by_rule(@int.int_ring)]))
  }
  // At offset i the remaining digits represent x scaled by 2^i.
  let scaled = @tactics.prove(tm((
    #|∀ n : Num, ∀ x : Int, ∀ i : Int,
    $|\{zero} <= i && \{zero} <= x && x < two_power_nat(n) →
    #|powerserie(z_one_bits(n, x, i)) == x * two_p(i)
  )), @tactics.thenl(@nums.induct_tac, @list.List([
    seq([
      rw([bits, sum, thm("two_power_nat_O")]), strip(),
      have("x == \{zero}", asm_int_arith()), asm_rw([@int.thm("INT_MUL_LZERO")]),
    ]),
    @tactics.pop_assum(ih => seq([
      rw([succ]), strip(),
      have("powerserie(z_one_bits(n, \{half}, \{next})) == \{half} * two_p(\{next})",
        seq([@tactics.match_mp_tac(ih), asm_int_arith()])),
      rw([bits]), @class.cond_cases_tac, asm_simp([sum, thm("two_p_S")]),
      @tactics.conv_tac(@equal.sym_conv),
      @tactics.first(@list.List([@tactics.match_mp_tac(digit(true)), @tactics.match_mp_tac(digit(false))])),
      asm_int_arith(),
    ])),
  ])))
  let _ = lemma("z_one_bits_powerserie", (
    #|∀ n : Num, ∀ x : Int, int_of_num(0) <= x && x < two_power_nat(n) →
    #|  x == powerserie(z_one_bits(n, x, int_of_num(0)))
  ), seq([
    strip(), asm_simp([scaled, thm("two_p_num"), @arith.thm("EXP"), @int.thm("INT_MUL_RID"), @int.thm("INT_LE_REFL")]),
  ]))
}
