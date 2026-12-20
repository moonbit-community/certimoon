// CompCert v3.18, SelectDivproof.v, division by a multiplier and a shift.
// See selectdiv.mbt for the license. The primed right-shift equations
// on 64-bit words are the definitions of int64_shr' and int64_shru'.

///|
/// A high product stays in the dividend's interval when the multiplier
/// is nonnegative and smaller than the modulus.
fn selectdiv_product_range() -> @kernel.Thm raise {
  let tm = @common.tm
  let arith = @int.asm_int_arith_tac
  let bound = (stmt : String, rule : String) =>
    selectdiv_have(stmt, seq([@tactics.match_mp_tac(@int.thm(rule)), arith]))
  let args = ["(lo : Int)", "(hi : Int)", "(x : Int) * (m : Int)", "(d : Int)"].map(tm)
  @tactics.prove(tm((
    #|∀ lo : Int, ∀ hi : Int, ∀ x : Int, ∀ m : Int, ∀ d : Int,
    #|lo <= int_of_num(0) && int_of_num(0) < hi && lo <= x && x < hi &&
    #|int_of_num(0) <= m && m < d →
    #|  lo <= zdiv(x * m, d) && zdiv(x * m, d) < hi
  )), seq([
    @tactics.repeat_tac(@tactics.strip_tac),
    bound("int_of_num(0) <= (-(lo : Int)) * (d - m)", "INT_LE_MUL"),
    bound("(lo : Int) * m <= x * m", "INT_LE_RMUL"),
    bound("(x : Int) * m <= hi * m", "INT_LE_RMUL"),
    bound("(hi : Int) * m < hi * d", "INT_LT_LMUL"),
    @tactics.mp_tac(@bool.specl(@list.List(args), thm("Zdiv_interval_1"))), arith,
  ]))
}

///|
fn selectdiv_split_shift() -> @kernel.Thm raise {
  let arith = @int.asm_int_arith_tac
  let pos = (x : String) => selectdiv_have("two_p(\{x}) > int_of_num(0)",
    seq([@tactics.match_mp_tac(thm("two_p_gt_ZERO")), arith]))
  @tactics.prove(@common.tm((
    #|∀ w : Int, ∀ p : Int, ∀ m : Int, ∀ x : Int,
    #|int_of_num(0) <= w && int_of_num(0) <= p →
    #|zdiv(m * x, two_p(w + p)) == zdiv(zdiv(x * m, two_p(w)), two_p(p))
  )), seq([
    @tactics.repeat_tac(@tactics.strip_tac), pos("w"), pos("p"),
    @simp.asm_simp_tac(@list.List([thm("Zdiv_Zdiv"), thm("two_p_is_exp"), @int.thm("INT_MUL_SYM")])),
  ]))
}

///|
/// Reduce only the fixed widths and bounds. The dividend, multiplier
/// and shift remain symbolic.
fn selectdiv_arith() -> @tactics.Tactic raise {
  seq([
    @tactics.repeat_tac(@tactics.pop_assum(h => @tactics.mp_tac(h))),
    rw([thm("integers_half_modulus_exp"), thm("two_power_nat"), thm("two_p_num"),
      @words.thm("DIMINDEX_32"), @words.thm("DIMINDEX_64")]),
    @tactics.conv_tac(@calc_num.num_reduce_conv), @tactics.conv_tac(@int.int_reduce_conv),
    @int.int_arith_tac,
  ])
}

///|
fn prove_selectdiv_words() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let arith = selectdiv_arith()
  let range = selectdiv_product_range()
  let split = selectdiv_split_shift()
  let have = selectdiv_have
  let zero = "int_of_num(0)"
  for width in [32, 64] {
    let word = "Word[\{width}]"
    let half = "two_p(int_of_num(\{width - 1}))"
    let shru = if width == 32 { "integers_shru" } else { "int64_shru'" }
    let count = "integers_repr(int_of_num(\{width - 1}))"
    let x = tm("(x : \{word})")
    let small = @tactics.prove(tm("integers_unsigned((\{count} : Word[32])) == int_of_num(\{width - 1})"),
      seq([@tactics.match_mp_tac(thm("integers_unsigned_repr")), arith]))
    let pos = @tactics.prove(tm("int_of_num(0) < \{half}"), arith)
    let remainder = (r : String) => seq([
      @tactics.match_mp_tac(@int.thm("INT_DIV_UNIQ")), @tactics.exists_tac(tm(r)), arith,
    ])
    let n = "integers_signed((x : \{word}))"
    let sign = @tactics.prove(tm((
      $|∀ x : \{word}, \{shru}(x, \{count}) ==
      $|  integers_repr(if integers_signed(x) < int_of_num(0) { int_of_num(1) } else { int_of_num(0) })
    )), seq([
      gens, rw([thm(shru), small]), @tactics.ap_term_tac,
      @simp.simp_tac(@list.List([thm("zdiv_pos"), pos])),
      rw([thm("integers_unsigned_signed"), thm("integers_lt"), thm("integers_signed_zero")]),
      @tactics.strip_assume_tac(@bool.ispec(x, thm("integers_signed_range"))),
      @tactics.thenl(@class.cond_cases_tac, @list.List([remainder("\{n} + \{half}"), remainder(n)])),
    ]))
    let sum = @tactics.prove(tm((
      $|∀ a : Int, ∀ b : Int, (integers_add(integers_repr(a), integers_repr(b)) : \{word}) == integers_repr(a + b)
    )), seq([
      gens, rw([thm("integers_add")]), @tactics.conv_tac(@equal.sym_conv),
      @tactics.match_mp_tac(thm("integers_eqm_samerepr")), @tactics.match_mp_tac(thm("integers_eqm_add")),
      rw([thm("integers_eqm_unsigned_repr")]),
    ]))
    let w = "int_of_num(\{width})"
    let modulus = "two_power_nat(dimindex((UNIV : (\{width}) -> Bool)))"
    let power = @tactics.prove(tm("\{modulus} == two_p(\{w})"),
      rw([thm("two_power_nat_two_p"), @words.thm("DIMINDEX_\{width}")]))
    let ctx = "∀ x : \{word}, ∀ y : \{word}, ∀ m : Int, ∀ p : Int, "
    let fix = "\{shru}(x, \{count})"
    // The intermediate 64-bit lemma uses an unprimed shift by 63.
    // The final instructions take the same count in a 32-bit word.
    let same_count = if width == 64 {
      let wide = @tactics.prove(tm("integers_unsigned((\{count} : Word[64])) == int_of_num(63)"),
        seq([@tactics.match_mp_tac(thm("integers_unsigned_repr")), arith]))
      [@tactics.prove(tm("∀ x : Word[64], integers_shru(x, \{count}) == \{fix}"),
        rw([thm("int64_shru'"), thm("integers_shru"), small, wide]))]
    } else { [] }
    let shr = if width == 32 { "integers_shr" } else { "int64_shr'" }
    let shifted = (a : String, correction : String) => "integers_add(\{shr}(\{a}, integers_repr(p)), \{correction})"
    for signed in [false, true] {
      let op = if signed { "divs" } else { "divu" }
      let base = "selectdiv_div" + (if width == 32 { "" } else { "l" }) + (if signed { "s" } else { "u" })
      let name = base + "_mul_shift"
      let params = base + "_mul_params"
      let read = if signed { "integers_signed" } else { "integers_unsigned" }
      let input = "\{read}((x : \{word}))"
      let high = "zdiv(\{input} * m, \{modulus})"
      let lo = if signed { "-" + half } else { zero }
      let hi = if signed { half } else { modulus }
      let bounds = @bool.specl(@list.List([lo, hi, input, "(m : Int)", modulus].map(tm)), range)
      let result = if signed { shifted("integers_repr(\{high})", "integers_shru(x, \{count})") } else {
        "\{shru}(integers_mulhu(x, integers_repr(m)), integers_repr(p))"
      }
      let pre = ctx + "\{params}(\{read}(y)) == SOME((p, m)) → "
      let mb = if signed { "\{zero} <= m && m < two_p(\{w}) && " } else { "" }
      let post = "\{zero} <= p && p < \{w} && integers_\{op}(x, y) == "
      let rules = if signed { same_count + [sign, thm(shr), sum] } else { [thm(shru), thm("integers_mulhu")] }
      let m_exact = if signed { @tactics.all_tac } else {
        have("integers_unsigned((integers_repr(m) : \{word})) == m",
          seq([@tactics.match_mp_tac(thm("integers_unsigned_repr")), arith]))
      }
      let gen = if signed { name + "_gen" } else { name }
      lemma(gen, pre + mb + post + result, seq([
        gens, @tactics.disch_then(h =>
          @tactics.strip_assume_tac(@drule.match_mp(thm(params + "_sound"))(h))),
        @tactics.strip_assume_tac(@bool.ispec(x, thm(read + "_range"))),
        @tactics.first_x_assum(h => @tactics.mp_tac(@bool.spec(tm(input), h))),
        @tactics.thenl(@tactics.ants_tac, @list.List([arith, @tactics.disch_tac])),
        have("integers_unsigned((integers_repr(p) : Word[32])) == p",
          seq([@tactics.match_mp_tac(thm("integers_unsigned_repr")), arith])),
        m_exact,
        have("\{read}((integers_repr(\{high}) : \{word})) == \{high}", seq([
          @tactics.match_mp_tac(thm(read + "_repr")), @tactics.mp_tac(bounds), arith,
        ])),
        have("zdiv(m * \{input}, two_p(\{w} + p)) == zdiv(\{high}, two_p(p))",
          seq([rw([power]), @tactics.match_mp_tac(split), arith])),
        @simp.asm_rewrite_tac(@list.List([thm("integers_" + op)] + rules)),
      ]))
      if signed {
        let use_gen = seq([
          gens, @tactics.disch_then(h =>
            @tactics.strip_assume_tac(@simp.rewrite_rule(@list.List(same_count))(
              @bool.spec(x, @drule.match_mp(thm(gen))(h))))),
          @tactics.disch_tac,
        ])
        let mul = "integers_mulhs(x, integers_repr(m))"
        let signed_m = "integers_signed((integers_repr(m) : \{word}))"
        lemma(name + "_1", pre + "m < \{half} → " + post + shifted(mul, fix), seq([
          use_gen, have("\{signed_m} == m", seq([@tactics.match_mp_tac(thm("integers_signed_repr")), arith])),
          @simp.asm_rewrite_tac(@list.List([thm("integers_mulhs")])),
        ]))
        // When m has the sign bit set, mulhs uses m - modulus.
        // Adding the dividend restores exactly one missing multiple.
        let a = tm("(a : Int)")
        let add_back = @bool.genl(@list.List([a, x]),
          @simp.rewrite_rule(@list.List([thm("integers_repr_signed")]))(
            @bool.specl(@list.List([a, tm(input)]), sum)))
        let positive = @tactics.prove(tm("\{zero} < \{modulus}"), arith)
        let nonzero = @tactics.prove(tm("!(\{modulus} == \{zero})"), arith)
        let distribute = @int.int_arith(tm(
          "\{input} * (m - \{modulus}) == (-\{input}) * \{modulus} + \{input} * m"))
        let restore = @tactics.prove(tm(
          "zdiv(\{input} * (m - \{modulus}), \{modulus}) + \{input} == \{high}"), seq([
          @simp.simp_tac(@list.List([distribute, positive, nonzero, thm("zdiv_pos"),
            @bool.conjunct1(@int.thm("INT_DIV_MUL_ADD"))])), @int.int_arith_tac,
        ]))
        let adjusted = "integers_add(\{mul}, x)"
        lemma(name + "_2", pre + "\{half} <= m → " + post + shifted(adjusted, fix), seq([
          use_gen,
          have("integers_unsigned((integers_repr(m) : \{word})) == m",
            seq([@tactics.match_mp_tac(thm("integers_unsigned_repr")), arith])),
          have("!((m : Int) < zdiv(\{modulus}, int_of_num(2)))", arith),
          have("\{signed_m} == m - \{modulus}", @simp.asm_rewrite_tac(@list.List([thm("integers_signed")]))),
          @simp.asm_rewrite_tac(@list.List([thm("integers_mulhs"), add_back, restore])),
        ]))
      }
    }
  }
}
