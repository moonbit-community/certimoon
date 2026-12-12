// CompCert v3.18, backend/SelectDivproof.v, section Z_DIV_MUL.
// See selectdiv.mbt for the license. The two signs share the same
// remainder calculation, with opposite strict endpoints.

///|
fn selectdiv_have(stmt : String, tac : @tactics.Tactic) -> @tactics.Tactic raise {
  @tactics.thenl(@tactics.subgoal_then(@common.tm(stmt), h => @tactics.assume_tac(h)),
    @list.List([tac, @tactics.all_tac]))
}

///|
fn prove_selectdiv_arith() -> Unit raise {
  let tm = @common.tm
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let arith = @int.asm_int_arith_tac
  let have = selectdiv_have
  let zero = "int_of_num(0)"
  let one = "int_of_num(1)"
  let unique = @tactics.prove(tm((
    #|∀ x : Int, ∀ y : Int, ∀ q : Int,
    #|int_of_num(0) < y && int_of_num(0) <= x - q * y && x - q * y < y → zdiv(x, y) == q
  )), seq([
    strip, @simp.asm_simp_tac(@list.List([thm("zdiv_pos")])),
    @tactics.match_mp_tac(@int.thm("INT_DIV_UNIQ")),
    @tactics.exists_tac(tm("(x : Int) - q * y")), arith,
  ]))
  lemma("selectdiv_Zdiv_unique_2", (
    #|∀ x : Int, ∀ y : Int, ∀ q : Int,
    #|int_of_num(0) < y && int_of_num(0) < y * q - x && y * q - x <= y →
    #|  zdiv(x, y) == q - int_of_num(1)
  ), seq([strip, @tactics.match_mp_tac(unique), arith]))
  let ctx = (
    #|∀ w : Int, ∀ d : Int, ∀ m : Int, ∀ l : Int, ∀ n : Int,
    #|int_of_num(0) <= w && int_of_num(0) < d && int_of_num(0) <= l &&
  )
  let scale = "two_p(w + l)"
  let q = "zdiv(n, d)"
  let error = "(m * d - \{scale})"
  let rest = "(n - \{q} * d)"
  let pos = (x : String) => have("\{x} > \{zero}", seq([@tactics.match_mp_tac(thm("two_p_gt_ZERO")), arith]))
  let bound = (goal : String, rule : String) =>
    have(goal, seq([@tactics.match_mp_tac(@int.thm("INT_" + rule)), arith]))
  let floor = @simp.rewrite_rule(@list.List([thm("floor")]))(thm("floor_interval"))
  for neg in [false, true] {
    let (lo, hi, positive, upper) = if neg { ("<", "<=", "LT", "LE") } else { ("<=", "<", "LE", "LT") }
    let premise = ctx + (
      $|\{scale} \{lo} m * d && m * d <= \{scale} + two_p(l) &&
      $|\{zero} \{lo} n && n \{hi} two_p(w) →
    )
    let residual = "(m * n - \{q} * \{scale})"
    // Multiply the residual by d. It is the sum of error * n and
    // scale * rest. Bound each summand, then cancel the positive d.
    let limits = "\{zero} \{lo} \{residual} && \{residual} \{hi} \{scale}"
    let cancel = @tactics.subgoal_then(tm("\{zero} < (d : Int)"), h => {
      let lift = (rel : String) => @equal.gsym(@drule.match_mp(@int.thm("INT_" + rel + "_RMUL_EQ"))(h))
      @tactics.thenl(@tactics.conj_tac, @list.List([positive, upper].map(rel =>
        seq([@simp.pure_once_rewrite_tac(@list.List([lift(rel)])), arith]))))
    })
    let proof = seq([
      @tactics.repeat_tac(@tactics.gen_tac), @tactics.strip_tac,
      pos("two_p(l)"), pos(scale),
      have("\{scale} == two_p(w) * two_p(l)", seq([
        @simp.asm_simp_tac(@list.List([thm("two_p_is_exp")])),
      ])),
      have("\{zero} <= \{rest} && \{rest} <= d - \{one}", seq([
        @tactics.mp_tac(@bool.specl(@list.List([tm("(n : Int)"), tm("(d : Int)")]), floor)), arith,
      ])),
      bound("\{zero} \{lo} \{error} * n", positive + "_MUL"),
      bound("\{error} * n <= two_p(l) * n", "LE_RMUL"),
      bound("two_p(l) * n \{hi} two_p(l) * two_p(w)", upper + "_LMUL"),
      bound("\{zero} <= \{scale} * \{rest}", "LE_MUL"),
      bound("\{scale} * \{rest} <= \{scale} * (d - \{one})", "LE_LMUL"),
      have(limits, seq([cancel, arith])),
    ])
    if neg {
      let z = "zdiv(m * (-n), \{scale})"
      lemma("selectdiv_Zdiv_mul_opp", premise + "\{q} == -\{z} - \{one}", seq([
        proof, have("\{z} == -\{q} - \{one}", seq([
          @tactics.match_mp_tac(thm("selectdiv_Zdiv_unique_2")), arith,
        ])), arith,
      ]))
    } else {
      lemma("selectdiv_Zdiv_mul_pos", premise + "\{q} == zdiv(m * n, \{scale})", seq([
        proof, @tactics.conv_tac(@equal.sym_conv), @tactics.match_mp_tac(unique), arith,
      ]))
    }
  }
  // Z.quot truncates toward zero. For a negative dividend use the
  // strict lower bound on m*d to correct the rounded-down quotient.
  let apply = (name : String, arg : String) => @tactics.mp_tac(@bool.specl(@list.List([
    "(w : Int)", "(d : Int)", "(m : Int)", "(l : Int)", arg,
  ].map(tm)), thm("selectdiv_Zdiv_mul_" + name)))
  lemma("selectdiv_Zquot_mul", ctx + (
    $|\{scale} < m * d && m * d <= \{scale} + two_p(l) &&
    $|-two_p(w) <= n && n < two_p(w) →
    $|zquot(n, d) == zdiv(m * n, \{scale}) + (if n < \{zero} { \{one} } else { \{zero} })
  ), seq([
    @tactics.repeat_tac(@tactics.gen_tac), @tactics.strip_tac,
    have("!((d : Int) < \{zero})", arith), have("abs((d : Int)) == d", arith),
    rw([thm("zquot")]),
    @tactics.thenl(@class.asm_cases_tac(tm("(n : Int) < int_of_num(0)")), @list.List([
      seq([
        have("abs((n : Int)) == -n", arith), apply("opp", "-(n : Int)"),
        @simp.asm_simp_tac(@list.List([@int.thm("INT_NEG_NEG"), thm("zdiv_pos")])), arith,
      ]),
      seq([
        have("abs((n : Int)) == n", arith), apply("pos", "(n : Int)"),
        @simp.asm_simp_tac(@list.List([thm("zdiv_pos")])), arith,
      ]),
    ])),
  ]))
}
