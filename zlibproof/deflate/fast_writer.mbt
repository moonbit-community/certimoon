// Word-level 8-bit drain arithmetic for the 32-bit bit-buffer reservoir.

///|
fn fast_drain() -> Unit raise {
  let a = @arith.thm
  let w = @words.thm
  let n = "(n : Num)"
  let x = "(x : Num)"
  let _ = lemma(
    "enc_drain_i32",
    "∀ n : Num, ∀ x : Num, 8 <= n && n <= 25 && x < EXP(2,n) → " +
    "word_jushr((word(x) : Word[32]),word(8)) == word(DIV(x,256)) && " +
    "(word_zx((word(x) : Word[32])) : Word[8]) == word(x) && DIV(x,256) < EXP(2,n-8)",
    seq([
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      get_fact(
        "enc_field_small",
        [n, x],
        tac=seq([arw([]), @int.asm_arith_tac]),
      ),
      have(
        "EXP(2,\{n}) == EXP(2,n-8)*256",
        seq([
          @tactics.mp_tac(
            @bool.ispecl(@list.List([tm("2"), tm("\{n}-8"), tm("8")]), a("EXP_ADD")),
          ),
          have("(\{n}-8)+8 == n", @int.asm_arith_tac),
          arw([]),
          calc(),
          rw([]),
        ]),
      ),
      rw([w("word_jushr"), w("word_ushr"), w("word_zx"), w("DIMINDEX_32")]),
      val_words_tac(),
      calc(),
      asimp([a("RDIV_LT_EQ"), arith("!(256 == 0)")]),
      @int.asm_arith_tac,
    ]),
  )
}
