// CompCert v3.18, lib/Integers.v, arithmetic with powers of two.
// See integers.mbt. The primed shifts take a 32-bit count for a
// 64-bit operand. The extra divs_pow2' identity is used by Val.divls.

///|
fn prove_integers_pow2_ops() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  for long in [false, true] {
    let (word, count, prefix, suffix) = if long {
      ("Word[64]", "Word[32]", "int64_", "'")
    } else { (w, w, "integers_", "") }
    let recognized = prefix + "is_power2" + suffix
    let correct = thm(recognized + "_correct")
    let ctx = "∀ x : \{word}, ∀ n : \{word}, ∀ logn : \{count}, \{recognized}(n) == SOME(logn) → "
    let shl = prefix + "shl" + suffix
    for (op, shift) in [("mul", "shl"), ("divu", "shru"), ("divs", "shrx")] {
      let name = prefix + shift + suffix
      let _ = lemma(prefix + op + "_pow2" + suffix, ctx +
        "integers_\{op}(x, n) == \{name}(x, logn)", seq([
        gens, @tactics.disch_then(h => {
          let power = @drule.match_mp(correct)(h)
          if op == "divs" {
            // shrx divides by (one << logn), even when n has its
            // sign bit set. SelectDiv guards its use separately.
            rw([thm(name), thm(shl), thm("integers_unsigned_one"),
              @int.thm("INT_MUL_LID"), @equal.sym(power), thm("integers_repr_unsigned")])
          } else {
            rw([thm("integers_" + op), thm(name), power])
          }
        }),
      ]))
    }
    if !long {
      // WORD_AND_MASK_WORD computes the remainder modulo 2^k on val(x).
      let positive = @simp.rewrite_rule(ths([
        thm("two_power_nat"), @int.thm("INT_GT"),
      ]))(thm("two_power_nat_pos"))
      let one_le = @tactics.prove(tm("∀ k : Num, 1 <= EXP(2, k)"), seq([
        @tactics.gen_tac, @tactics.mp_tac(@bool.spec(tm("(k : Num)"), positive)),
        rw([@int.thm("INT_OF_NUM_LT")]), arith(),
      ]))
      let _ = lemma("integers_modu_and", ctx +
        "integers_modu(x, n) == integers_and(x, integers_sub(n, integers_one))", seq([
        gens, @tactics.disch_then(h => rw([
          thm("integers_modu"), thm("integers_sub"), thm("integers_unsigned_one"),
          @drule.match_mp(correct)(h),
        ])),
        asm_simp([
          thm("integers_and"), thm("integers_unsigned"), thm("two_p_num"),
          thm("zmod_pos"), positive, one_le, thm("integers_repr"),
          @int.thm("INT_OF_NUM_REM"), @int.thm("INT_OF_NUM_SUB"),
          @equal.gsym(@words.thm("WORD_IWORD")), @bool.conjunct1(@words.thm("WORD_AND_MASK_WORD")),
        ]),
      ]))
    }
  }
}
