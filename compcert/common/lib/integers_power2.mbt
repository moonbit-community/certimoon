// CompCert v3.18, lib/Integers.v, Make.is_power2 and Int64.is_power2'.
// See integers.mbt. Use Int64's singleton-bit test at both widths.

///|
fn prove_integers_power2() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let numeric = seq([
    rw([@words.thm("DIMINDEX_32"), @words.thm("DIMINDEX_64"), thm("two_power_nat")]),
    @tactics.conv_tac(@calc_num.num_reduce_conv), int_arith(),
  ])
  let repr_range = lemma("integers_two_p_range", (
    $|∀ n : Int, \{z0} <= n && n < \{zwordsize} →
    $|  \{z0} <= two_p(n) && two_p(n) <= \{max_unsigned}
  ), seq([
    @tactics.gen_tac, @tactics.disch_then(h => seq([
      @tactics.mp_tac(@drule.match_mp(thm("two_p_gt_ZERO"))(@bool.conjunct1(h))),
      @tactics.mp_tac(@drule.match_mp(thm("two_p_monotone_strict"))(h)),
      rw([thm("two_power_nat_two_p")]), int_arith(),
    ])),
  ]))
  let some = @ind_types.injectivity("option")
  let none = @ind_types.distinctness("option")
  for long in [false, true] {
    let (word, index, width, name, size) = if long {
      ("Word[64]", "Word[32]", "dimindex((UNIV : (64) -> Bool))", "int64_is_power2'", "int64_iwordsize'")
    } else { (w, w, dim, "integers_is_power2", "integers_iwordsize") }
    let limit = "int_of_num(\{width})"
    let repr = "(integers_repr : (Int) -> \{index})"
    let positions = "z_one_bits(\{width}, integers_unsigned((n : \{word})), int_of_num(0))"
    let recog = def(name, (
      $|∀ n : \{word}, \{name}(n) == (match \{positions} {
      $|  CONS(i, NIL) => SOME(\{repr}(i));
      #|  other => NONE
      #|})
    ))
    let fits = if long {
      @tactics.prove(tm("\{limit} <= two_power_nat(dimindex((UNIV : (32) -> Bool))) - int_of_num(1)"), numeric)
    } else { thm("integers_wordsize_max_unsigned") }
    let size_eq = if long {
      @tactics.prove(tm("integers_unsigned(\{size}) == \{limit}"), seq([
        rw([thm(size), @words.thm("DIMINDEX_64")]), @tactics.match_mp_tac(thm("integers_unsigned_repr")), numeric,
      ]))
    } else { thm("integers_unsigned_repr_wordsize") }
    let ctx = "∀ n : \{word}, ∀ logn : \{index}, \{name}(n) == SOME(logn) → "
    let valid = "int_of_num(0) <= integers_unsigned(logn) && integers_unsigned(logn) < \{limit}"
    let power = "integers_unsigned(n) == two_p(integers_unsigned(logn))"
    let singleton = @drule.match_mp(thm("z_one_bits_singleton"))(
      @bool.ispec(tm("(n : \{word})"), thm("integers_unsigned_range")))
    let inv = @tactics.prove(tm(ctx + power + " && " + valid), seq([
      gens, rw([recog]), @tactics.mp_tac(singleton),
      @tactics.spec_tac(tm(positions), tm("(l : List[Int])")),
      @tactics.thenl(@lists.list_induct_tac, @list.List([
        rw([none]),
        seq([
          @tactics.struct_cases_tac(@bool.ispec(tm("(t : List[Int])"), @ind_types.cases("list"))),
          rw([none, some]),
          @tactics.disch_then(h => @tactics.strip_assume_tac(@simp.rewrite_rule(ths([]))(@bool.spec(tm("(h : Int)"), h)))),
          @tactics.disch_tac, subst_vars(),
          have("integers_unsigned(\{repr}(h)) == h", seq([
            @tactics.match_mp_tac(thm("integers_unsigned_repr")), @tactics.mp_tac(fits), asm_int_arith(),
          ])), asm_rw([]),
        ]),
      ])),
    ]))
    let rng = lemma(name + "_rng", ctx + valid, meson([inv]))
    let _ = lemma(name + "_range", ctx + "integers_ltu(logn, \{size})",
      seq([rw([thm("integers_ltu"), size_eq]), meson([rng])]))
    let _ = lemma(name + "_correct", ctx + power, meson([inv]))
    let complete = lemma(name + "_two_p", (
      $|∀ i : Int, \{z0} <= i && i < \{limit} →
      $|  \{name}((integers_repr(two_p(i)) : \{word})) == SOME(integers_repr(i))
    ), seq([
      strip(), have("integers_unsigned((integers_repr(two_p(i)) : \{word})) == two_p(i)", seq([
        @tactics.match_mp_tac(thm("integers_unsigned_repr")), @tactics.match_mp_tac(repr_range), asm_rw([]),
      ])),
      asm_simp([recog, thm("z_one_bits_two_p"), @int.thm("INT_ADD_LID")]),
    ]))
    if !long {
      let undo = lemma("integers_is_power2_inv", ctx +
        "z_is_power2(integers_unsigned(n)) == SOME(integers_unsigned(logn)) && " + valid, seq([
        gens, @tactics.disch_then(h => {
          let (value, bounds) = @bool.conj_pair(@drule.match_mp(inv)(h))
          let ok = @drule.match_mp(thm("z_is_power2_complete"))(@bool.conjunct1(bounds))
          @tactics.accept_tac(@bool.conj(@simp.rewrite_rule(ths([@equal.sym(value)]))(ok), bounds))
        }),
      ]))
      // The generic word test agrees with Coq's binary-positive test,
      // including its failure case.
      let n = tm("(n : \{w})")
      let bound = @bool.spec(tm(dim), @int.thm("INT_POS"))
      let range = @simp.rewrite_rule(ths([thm("two_power_nat_two_p")]))(
        @bool.ispec(n, thm("integers_unsigned_range")))
      let valid_log = @drule.match_mp(@drule.match_mp(thm("z_is_power2_range"))(bound))(range)
      let failure = meson([undo, none,
        @bool.ispec(tm("integers_is_power2((n : \{w}))"), @ind_types.cases("option"))])
      let success = @tactics.disch_then(h => {
        let value = @bool.conjunct1(@drule.match_mp(thm("z_is_power2_sound"))(h))
        let exact = @drule.match_mp(complete)(@drule.match_mp(valid_log)(h))
        let rewrite = @simp.rewrite_rule(ths([thm("integers_repr_unsigned")]))
        seq([@tactics.subst1_tac(rewrite(@equal.ap_term(tm(repr), value))), @tactics.accept_tac(exact)])
      })
      let agrees = @tactics.prove(tm((
        $|∀ n : \{w}, ∀ result : Option[Int], z_is_power2(integers_unsigned(n)) == result →
        #|  integers_is_power2(n) == (match result {
        #|    SOME(i) => SOME(integers_repr(i));
        #|    NONE => NONE
        #|  })
      )), seq([
        gens, rw([]), @tactics.thenl(
          @tactics.struct_cases_tac(@bool.ispec(tm("(result : Option[Int])"), @ind_types.cases("option"))),
          @list.List([seq([rw([]), failure]), seq([rw([]), success])]),
        ),
      ]))
      let _ = lemma("integers_is_power2_z", (
        $|∀ n : \{w}, integers_is_power2(n) == (match z_is_power2(integers_unsigned(n)) {
        #|  SOME(i) => SOME(integers_repr(i));
        #|  NONE => NONE
        #|})
      ), seq([gens, @tactics.match_mp_tac(agrees), rw([])]))
    }
  }
}
