// The number of bits left is both the loop variant and the split point
// between the reversed prefix and the remaining low bits of the code.

///|
fn std_reverse_laws() -> Unit raise {
  let w = @words.thm
  let wx = "(x : Word[32])"
  let wy = "(y : Word[32])"
  let add = lemma(
    "enc_shl_plus_word",
    "∀ n : Num, ∀ a : Num, ∀ b : Num, " +
    "word_shl(word_add((word(a) : Word[32]),word(b)),n) == word_add(word_shl(word(a),n),word_shl(word(b),n))",
    rw([
      @equal.gsym(w("WORD_ADD")),
      w("WORD_SHL_WORD"),
      @arith.thm("LEFT_ADD_DISTRIB"),
    ]),
  )
  let distrib = @bool.gen_all(
    @equal.conv_rule(
      @simp.rewrite_conv(ths([w("WORD_VAL")])),
      @bool.ispecl(
        @list.List(["(n : Num)", "val(\{wx})", "val(\{wy})"].map(tm)),
        add,
      ),
    ),
  )
  let next = "word_or(word_and(\{wx},word(1)),word_shl(\{wy},1))"
  let step = @bool.gen_all(
    @words.bitblast_rule(tm("\{next} == word_add(word_and(x,word(1)),word_shl(y,1))")),
  )
  def(
    "enc_remainder",
    "enc_remainder((n : Num),\{wx},\{wy}) == word_add(word(reverse_bits(n,val(x))),word_shl(y,n))",
  )
  let _ = lemma(
    "enc_reverse_move",
    "∀ n : Num, ∀ x : Word[32], ∀ y : Word[32], " +
    "enc_remainder(n,word_jushr(x,word(1)),word_or(word_and(x,word(1)),word_jshl(y,word(1)))) == enc_remainder(SUC(n),x,y)",
    seq([
      rw([
        thm("enc_remainder"),
        w("word_jushr"),
        w("word_jshl"),
        w("DIMINDEX_32"),
        w("VAL_WORD"),
      ]),
      calc(),
      rw([
        step,
        distrib,
        w("WORD_SHL_COMPOSE"),
        w("WORD_ADD_ASSOC"),
        thm("enc_reverse_step"),
        arith("∀ n : Num, 1+n == SUC(n)"),
      ]),
    ]),
  )
  let _ = lemma(
    "enc_reverse_done",
    "∀ x : Word[32], ∀ y : Word[32], enc_remainder(0,x,y) == y",
    rw([
      thm("enc_remainder"),
      thm("reverse_bits"),
      w("WORD_SHL_ZERO"),
      w("WORD_ADD_0"),
    ]),
  )
}
