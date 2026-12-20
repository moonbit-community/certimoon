// CompCert's riscV/Asmgenproof1.v (v3.18), by Xavier Leroy, INRIA, and Prashanth
// Mundkur, SRI International. Copyright INRIA. Distributed under the INRIA
// Non-Commercial License Agreement. Mundkur's contributions are reused and
// adapted under a Contributor License Agreement between SRI and INRIA.

///|
fn prove_asmgen_immediate_sound() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  // No Mach register maps to the temporary register reserved by Asmgen.
  lemma("asmgen_preg_of_not_X31", "∀ r : Mreg, !(asm_preg_of(r) == Asm_IR(Asm_X31))", seq([
    gens, @tactics.disch_then(eq => seq([
      @tactics.mp_tac(@equal.ap_term(@common.tm("asmgen_mreg_of"), eq)),
      rw([thm("asmgen_mreg_of_preg_of"), thm("asmgen_mreg_of"),
        @equal.gsym(@ind_types.distinctness("option"))]),
    ])),
  ]))
  let ireg = "∀ m : Mreg, ∀ r : Asm_ireg, asmgen_ireg_of(m) == OK(r) → "
  lemma("asmgen_ireg_of_not_X31", ireg + "!(Asm_IR(r) == Asm_IR(Asm_X31))",
    seq([gens, @tactics.disch_then(h => rw([
      @equal.sym(cminorgen_apply("asmgen_ireg_of_eq", [h])), thm("asmgen_preg_of_not_X31"),
    ]))]))
  lemma("asmgen_ireg_of_not_X31'", ireg + "!(r == Asm_X31)",
    seq([gens, @tactics.disch_then(h => @tactics.accept_tac(
      @simp.rewrite_rule(@list.List([@ind_types.injectivity("asm_preg")]))(
        cminorgen_apply("asmgen_ireg_of_not_X31", [h]))))]))
  let eq = [thm("integers_eq"), thm("integers_unsigned"), @int.thm("INT_OF_NUM_EQ"), @words.thm("VAL_EQ")]
  lemma("asmgen_make_immed64_sound", (
    #|∀ n : Word[64], match asmgen_make_immed64(n) {
    #|  Asmgen_Imm64_single(imm) => n == imm;
    #|  Asmgen_Imm64_pair(hi, lo) => n ==
    #|    integers_add(integers_sign_ext(int_of_num(32), integers_shl(hi, integers_repr(int_of_num(12)))), lo);
    #|  Asmgen_Imm64_large(imm) => n == imm
    #|}
  ), seq([
    gens, rw([thm("asmgen_make_immed64")] + eq),
    @tactics.repeat_tac(@class.cond_cases_tac), rw([]),
    @tactics.first_assum(h => @tactics.accept_tac(h)),
  ]))
  // Subtract the sign-extended low field. Reducing modulo 2^32 in the
  // subtraction preserves the congruence modulo 2^12.
  let tm = @common.tm
  let arith = selectdiv_arith()
  let x = "(x : Word[32])"
  let lo = "integers_sign_ext(int_of_num(12), \{x})"
  let delta = "integers_sub(\{x}, \{lo})"
  let d = "two_p(int_of_num(12))"
  let modulus = "two_power_nat(dimindex((UNIV : (32) -> Bool)))"
  let diff = "integers_unsigned(\{x}) - integers_unsigned(\{lo})"
  let cancel = @tactics.prove(tm("∀ z : Int, z - z == int_of_num(0)"), @int.int_arith_tac)
  let aligned = @tactics.prove(tm("∀ x : Word[32], eqmod(\{d}, integers_unsigned(\{delta}), int_of_num(0))"),
    seq([
      gens, @tactics.match_mp_tac(thm("eqmod_trans")), @tactics.exists_tac(tm(diff)),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([
          rw([thm("integers_sub")]),
          @tactics.match_mp_tac(@bool.spec(tm(modulus), thm("eqmod_divides"))),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            seq([@tactics.match_mp_tac(thm("eqmod_sym")), @tactics.match_accept_tac(thm("integers_eqm_unsigned_repr"))]),
            seq([@tactics.exists_tac(tm("two_power_nat(20)")), arith]),
          ])),
        ]),
        seq([
          @tactics.match_mp_tac(@simp.rewrite_rule(@list.List([cancel]))(
            kildall_spec_at(thm("eqmod_sub"), [d, "integers_unsigned(\{x})", "integers_unsigned(\{x})",
              "integers_unsigned(\{lo})", "integers_unsigned(\{x})"]))),
          rw([thm("eqmod_refl")]), @tactics.match_mp_tac(thm("integers_eqmod_sign_ext'")), arith,
        ]),
      ])),
    ]))
  // An exact division by 4096 followed by multiplication recovers the
  // upper field, including the wraparound case.
  let recover = @tactics.prove(tm((
    $|∀ z : Int, eqmod(\{d}, z, int_of_num(0)) → zdiv(z, \{d}) * \{d} == z
  )), seq([
    gens, @tactics.disch_then(h => {
      let positive = @tactics.prove(tm("\{d} > int_of_num(0)"), arith)
      let rem = cminorgen_apply("eqmod_mod_eq", [@bool.conj(positive, h)])
      let zero = @tactics.prove(tm("zmod(int_of_num(0), \{d}) == int_of_num(0)"),
        seq([rw([thm("zmod"), thm("zdiv")]), arith]))
      seq([@tactics.mp_tac(@kernel.trans(rem, zero)), rw([thm("zmod")]), arith])
    }),
  ]))
  let shift = "integers_repr(int_of_num(12))"
  let small = @tactics.prove(tm("integers_unsigned((\{shift} : Word[32])) == int_of_num(12)"),
    seq([@tactics.match_mp_tac(thm("integers_unsigned_repr")), arith]))
  let product = @tactics.prove(tm((
    #|∀ a : Int, ∀ b : Int,
    #|  (integers_mul(integers_repr(a), integers_repr(b)) : Word[32]) == integers_repr(a * b)
  )), rw([thm("integers_mul_word"), thm("integers_repr"), @words.thm("IWORD_INT_MUL")]))
  let high = @tactics.prove(tm((
    $|∀ x : Word[32], integers_shl(integers_shru(\{delta}, \{shift}), \{shift}) == \{delta}
  )), seq([
    gens, rw([thm("integers_shl_mul_two_p"), thm("integers_shru"), small, product,
      @drule.match_mp(recover)(@bool.spec(tm(x), aligned)), thm("integers_repr_unsigned")]),
  ]))
  lemma("asmgen_make_immed32_sound", (
    #|∀ n : Word[32], match asmgen_make_immed32(n) {
    #|  Asmgen_Imm32_single(imm) => n == imm;
    #|  Asmgen_Imm32_pair(hi, lo) => n == integers_add(integers_shl(hi, integers_repr(int_of_num(12))), lo)
    #|}
  ), seq([
    gens, rw([thm("asmgen_make_immed32")]), @class.cond_cases_tac, rw([high]),
    rw([thm("integers_add_word"), thm("integers_sub_word")]),
    g => @tactics.accept_tac(@words.word_rule(g.1))(g),
  ]))
}
