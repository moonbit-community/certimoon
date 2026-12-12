// CompCert's lib/Integers.v (v3.18), bit-field identities for Int.
// Copyright INRIA. Distributed under the GNU Lesser General Public License,
// version 2.1 or later, and under the INRIA Non-Commercial License Agreement.

///|
fn prove_integers_bitfield() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let dim = @words.thm("DIMINDEX_32")
  let of_num = [@int.thm("INT_OF_NUM_ADD"), @int.thm("INT_OF_NUM_LE"), @int.thm("INT_OF_NUM_LT")]
  let fields = "∀ p : Num, ∀ w : Num, ∀ x : Word[32], "
  let subword = "(word_subword((x : Word[32]), ((p : Num), (w : Num))) : Word[32])"
  let input = "int_of_num(val(word_ushr((x : Word[32]), (p : Num))))"
  let field = "int_of_num(val(\{subword}))"
  let sx = "word_sxfrom(w - 1, \{subword})"
  let sign = "zsign_ext(int_of_num(w), \{input})"
  let modulus = "two_power_nat(w)"
  let modulo = lemma("integers_subword_mod",
    "\{fields} w <= 32 → \{field} == zmod(\{input}, \{modulus})",
    seq([
      gens, strip(),
      @tactics.mp_tac(@bool.spec(tm("(w : Num)"), thm("two_power_nat_pos"))),
      rw([@int.thm("INT_GT")]), @tactics.disch_tac,
      asm_simp([
        @words.thm("VAL_WORD_SUBWORD"), @words.thm("VAL_WORD_USHR"),
        dim, @arith.thm("MIN"), thm("zmod_pos"), thm("two_power_nat"),
        @int.thm("INT_OF_NUM_REM"),
      ]),
    ]))
  let shr_index = lemma("integers_shift_index32",
    "∀ n : Num, n <= 32 → val((integers_repr(int_of_num(n)) : Word[32])) == n",
    seq([
      gens, strip(),
      have("integers_unsigned((integers_repr(int_of_num((n : Num))) : Word[32])) == int_of_num(n)", seq([
        @tactics.match_mp_tac(thm("integers_unsigned_repr")),
        rw([dim, thm("two_power_nat")]),
        @tactics.conv_tac(@calc_num.num_reduce_conv), @tactics.conv_tac(@int.int_reduce_conv),
        @tactics.first_assum(h => {
          let rule = @bool.specl(ths_terms(["(n : Num)", "32"]), @int.thm("INT_OF_NUM_LE"))
          @tactics.mp_tac(@kernel.eq_mp(@equal.sym(rule), h))
        }),
        int_arith(),
      ])),
      @tactics.first_assum(h => {
        let normalized = @simp.rewrite_rule(ths([thm("integers_unsigned"), @int.thm("NUM_OF_INT_OF_NUM")]))(
          @equal.ap_term(tm("num_of_int"), h))
        @tactics.accept_tac(normalized)
      }),
    ]))
  // Narrow the word's signed/unsigned congruence, before using any field facts.
  let narrow = lemma("integers_ival_val_eqmod32",
    "∀ w : Num, ∀ s : Word[32], w <= 32 → eqmod(two_power_nat(w), ival(s), int_of_num(val(s)))",
    seq([
      gens, strip(),
      @tactics.match_mp_tac(@bool.spec(tm("two_power_nat(32)"), thm("eqmod_divides"))),
      @tactics.conj_tac,
      @tactics.first(@list.List([
        @tactics.accept_tac(@simp.rewrite_rule(ths([dim, thm("integers_signed_ival"), thm("integers_unsigned")]))(
          @bool.ispec(tm("(s : Word[32])"), thm("integers_eqm_signed_unsigned")))),
        seq([
          @tactics.exists_tac(tm("two_power_nat(32 - (w : Num))")),
          rw([thm("two_power_nat"), @int.thm("INT_OF_NUM_MUL"), @equal.gsym(@arith.thm("EXP_ADD"))]),
          asm_simp([@arith.thm("SUB_ADD")]),
        ]),
      ])),
    ]))
  let reshape = @tactics.prove(tm("∀ a : Int, ∀ b : Int, ∀ m : Int, ∀ d : Int, (a - b == m * d) == (a == d * m + b)"),
    seq([
      gens, @tactics.mp_tac(@bool.specl(ths_terms(["(d : Int)", "(m : Int)"]), @int.thm("INT_MUL_SYM"))),
      int_arith(),
    ]))
  let congr = @tactics.prove(tm("∀ a : Int, ∀ b : Int, ∀ m : Int, op_eq_eq(a, b, int_mod(m)) == eqmod(m, a, b)"),
    rw([@int.thm("int_congruent"), thm("eqmod"), reshape]))
  let subword_sign = lemma("integers_sxfrom_subword",
    "\{fields} 0 < w → w <= 32 → ival(\{sx}) == \{sign}",
    seq([
      gens, strip(),
      have("1 <= (w : Num)", asm_arith()),
      have("(w : Num) - 1 < 32", asm_arith()),
      have("int_of_num((w : Num) - 1) == int_of_num(w) - int_of_num(1)", asm_simp([@int.thm("INT_OF_NUM_SUB")])),
      have("\{field} == zmod(\{input}, \{modulus})", seq([@tactics.match_mp_tac(modulo), asm_rw([])])),
      have("int_of_num(0) < \{modulus}", @tactics.accept_tac(@simp.rewrite_rule(ths([@int.thm("INT_GT")]))(@bool.spec(tm("(w : Num)"), thm("two_power_nat_pos"))))),
      have("eqmod(\{modulus}, ival(\{subword}), \{field})", seq([@tactics.match_mp_tac(narrow), asm_rw([])])),
      have("eqmod(\{modulus}, \{input}, \{field})", seq([
        @tactics.first_assum(h => {
          guard @basics.aconv(@kernel.concl(h), tm("\{field} == zmod(\{input}, \{modulus})")) else { raise Failure("expected field value") }
          rw([h])
        }),
        @tactics.match_mp_tac(thm("eqmod_mod")), asm_rw([@int.thm("INT_GT")]),
      ])),
      have("eqmod(\{modulus}, \{sign}, \{input})",
        asm_simp([thm("two_power_nat_two_p"), thm("eqmod_Zsign_ext"), @int.thm("INT_POS")])),
      have("eqmod(\{modulus}, ival(\{subword}), \{sign})", seq([
        @tactics.match_mp_tac(thm("eqmod_trans")),
        @tactics.exists_tac(tm(field)), @tactics.conj_tac,
        @tactics.first(@list.List([
          @tactics.first_assum(h => @tactics.accept_tac(h)),
          seq([
            @tactics.match_mp_tac(thm("eqmod_sym")), @tactics.match_mp_tac(thm("eqmod_trans")),
            @tactics.exists_tac(tm(input)), asm_rw([]),
          ]),
        ])),
      ])),
      have("-int_of_num(EXP(2, (w : Num) - 1)) <= \{sign} && \{sign} < int_of_num(EXP(2, w - 1))", @tactics.first_assum(h => {
        let bound = @bool.mp(@bool.specl(ths_terms(["int_of_num((w : Num))", input]), thm("Zsign_ext_range")),
          @kernel.eq_mp(@equal.sym(@bool.specl(ths_terms(["0", "(w : Num)"]), @int.thm("INT_OF_NUM_LT"))), h))
        @tactics.first_assum(pred => {
          guard @basics.aconv(@kernel.concl(pred), tm("int_of_num((w : Num) - 1) == int_of_num(w) - int_of_num(1)")) else { raise Failure("expected width-minus-one") }
          @tactics.accept_tac(@simp.rewrite_rule(ths([@equal.sym(pred), thm("two_p_num")]))(bound))
        })
      })),

      @tactics.first_assum(h => {
        let rule = @bool.specl(ths_terms(["(w : Num) - 1", sign]),
          @bool.ispec(tm(subword), @words.thm("IVAL_WORD_SXFROM_UNIQUE")))
        let rule = @simp.rewrite_rule(ths([dim]))(rule)
        let (l, r) = @kernel.dest_eq(@kernel.concl(@bool.mp(rule, h)))
        let sufficient = @bool.disch(r, @kernel.eq_mp(@equal.sym(@bool.mp(rule, h)), @kernel.assume_rule(r)))
        guard @basics.aconv(l, tm("ival(\{sx}) == \{sign}")) else { raise Failure("expected signed subword") }
        @tactics.match_mp_tac(sufficient)
      }),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("two_power_nat")]))),
      asm_simp([congr, @arith.thm("SUB_ADD"), @int.thm("INT_OF_NUM_POW")]),
    ]))
  for signed in [false, true] {
    let kind = if signed { "signed" } else { "unsigned" }
    let shift = if signed { "shr" } else { "shru" }
    let extract = "integers_\{kind}_bitfield_extract"
    let target = if signed { sx } else { subword }
    let natural = lemma(extract + "_subword32",
      "\{fields} 0 < w → p + w <= 32 → \{extract}(int_of_num(p), int_of_num(w), x) == \{target}",
      seq([
        gens, strip(), have("(p : Num) <= 32", asm_arith()), have("(w : Num) <= 32", asm_arith()),
        have("val((integers_repr(int_of_num((p : Num))) : Word[32])) == p", asm_simp([shr_index])),
        rw([thm(extract), thm("integers_shru_word")]), asm_rw([]),
        if signed {
          seq([
            rw([thm("integers_sign_ext"), thm("integers_unsigned"), thm("integers_repr")]),
            have("ival(\{sx}) == \{sign}", seq([
              @tactics.mp_tac(@bool.specl(ths_terms(["(p : Num)", "(w : Num)", "(x : Word[32])"]), subword_sign)),
              asm_rw([]),
            ])),
            @tactics.first_assum(h => {
              guard @basics.aconv(@kernel.concl(h), tm("ival(\{sx}) == \{sign}")) else { raise Failure("expected signed extraction") }
              rw([@equal.sym(h), @words.thm("IWORD_IVAL")])
            }),
          ])
        } else {
          seq([
            have("\{field} == zmod(\{input}, \{modulus})", seq([@tactics.match_mp_tac(modulo), asm_rw([])])),
            asm_simp([thm("integers_zero_ext"), thm("integers_unsigned"), thm("Zzero_ext_mod"),
              @int.thm("INT_POS"), @equal.gsym(thm("two_power_nat_two_p"))]),
            @tactics.first_assum(h => {
              guard @basics.aconv(@kernel.concl(h), tm("\{field} == zmod(\{input}, \{modulus})")) else { raise Failure("expected field value") }
              rw([@equal.sym(h), @equal.gsym(thm("integers_unsigned")), thm("integers_repr_unsigned")])
            }),
          ])
        },
      ]))
    let words_shift = if signed { "WORD_SXFROM_SUBWORD_AS_ISHR_SHL" } else { "WORD_SUBWORD_AS_USHR_SHL" }
    ignore(lemma(extract + "_by_shifts",
      (
        $|∀ pos : Int, ∀ width : Int, ∀ x : Word[32],
        $|int_of_num(0) <= pos → int_of_num(0) < width → pos + width <= int_of_num(32) →
        $|\{extract}(pos, width, x) ==
        $|integers_\{shift}(integers_shl(x, integers_repr(int_of_num(32) - pos - width)), integers_repr(int_of_num(32) - width))
      ),
      seq([
        gens, strip(), nonneg("pos"), nonneg("width"),
        rw([int_arith_rule("∀ p : Int, ∀ w : Int, int_of_num(32) - p - w == int_of_num(32) - (p + w)")]),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths(of_num))),
        have("num_of_int((width : Int)) <= 32", asm_arith()),
        have("32 - num_of_int((width : Int)) <= 32", asm_arith()),
        have("32 - (num_of_int((pos : Int)) + num_of_int((width : Int))) <= 32", asm_arith()),
        asm_simp(of_num + [@int.thm("INT_OF_NUM_SUB"), shr_index, thm("integers_shl_word"), thm("integers_\{shift}_word"),
          natural, @words.thm(words_shift), dim]),
      ])))
  }
}

///|
fn ths_terms(ss : Array[String]) -> @list.List[@kernel.Term] raise {
  @list.List(ss.map(s => tm(s)))
}

///|
fn prove_integers_bitfield_insert() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let n = "num_of_int((width : Int))"
  let zero_ext_and = lemma("integers_zero_ext_and",
    (
      #|∀ width : Int, ∀ p : Word[32], int_of_num(0) <= width →
      #|integers_zero_ext(width, p) == integers_and(p, integers_repr(two_p(width) - int_of_num(1)))
    ),
    seq([
      gens, strip(), nonneg("width"),
      have("int_of_num(0) < int_of_num(EXP(2, \{n}))", seq([
        @tactics.mp_tac(@bool.spec(tm(n), thm("two_power_nat_pos"))),
        rw([thm("two_power_nat"), @int.thm("INT_GT")]),
      ])),
      have("1 <= EXP(2, \{n})", seq([
        @simp.once_rewrite_tac(ths([@equal.gsym(@int.thm("INT_OF_NUM_LE"))])), asm_int_arith(),
      ])),
      asm_simp([
        thm("integers_zero_ext"), thm("integers_and"), thm("integers_unsigned"),
        thm("Zzero_ext_mod"), @int.thm("INT_POS"), thm("two_p_num"), thm("zmod_pos"),
        thm("integers_repr"), @int.thm("INT_OF_NUM_REM"), @int.thm("INT_OF_NUM_SUB"),
        @equal.gsym(@words.thm("WORD_IWORD")), @bool.conjunct1(@words.thm("WORD_AND_MASK_WORD")),
      ]),
    ]))
  let amount = "(integers_repr((pos : Int)) : Word[32])"
  let mask = "integers_shl(integers_repr(two_p(width) - int_of_num(1)), \{amount})"
  ignore(lemma("integers_bitfield_insert_alternative",
    (
      $|∀ pos : Int, ∀ width : Int, ∀ x : Word[32], ∀ p : Word[32], int_of_num(0) <= width →
      $|integers_bitfield_insert(pos, width, x, p) ==
      $|integers_or(integers_and(integers_shl(p, \{amount}), \{mask}), integers_and(x, integers_not(\{mask})))
    ),
    seq([
      gens, strip(), asm_simp([thm("integers_bitfield_insert"), zero_ext_and, thm("integers_and_shl")]),
    ])))
}
