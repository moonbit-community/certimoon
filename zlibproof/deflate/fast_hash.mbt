// Hash-slot range and stack-witness lemmas for 64 KiB head tables.

///|
fn fast_hash() -> Unit raise {
  let w = @words.thm
  let a = @arith.thm
  let x = "(x : Word[32])"
  let heads = "(heads : Word[32])"
  let hash = "word_jushr(word_mul(\{x},word(506832829)),word(18))"
  let offset = "word_jshl(\{hash},word(2))"
  let slot = "word_add(\{heads},\{offset})"
  let _ = lemma(
    "enc_hash_width",
    "∀ x : Word[32], val(word_jushr(x,word(18))) < 16384",
    seq([
      gen(),
      @tactics.mp_tac(@bool.ispec(tm(x), w("VAL_BOUND"))),
      rw([
        w("word_jushr"),
        w("DIMINDEX_32"),
        w("VAL_WORD_USHR"),
        w("VAL_WORD"),
      ]),
      calc(),
      asimp([a("RDIV_LT_EQ"), arith("!(262144 == 0)")]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "enc_hash_address",
    "∀ heads : Word[32], ∀ x : Word[32], val(heads)+65536 <= 4294967296 → " +
    "val(\{slot}) == val(heads)+4*val(\{hash}) && val(\{hash}) < 16384 && val(\{slot})+4 <= val(heads)+65536",
    seq([
      strip(),
      @tactics.assume_tac(
        at("enc_hash_width", ["word_mul(\{x},word(506832829))"]),
      ),
      have(
        "\{offset} == word(4*val(\{hash}))",
        seq([
          @tactics.mp_tac(@bool.ispec(tm(hash), w("WORD_VAL"))),
          rw([w("word_jshl"), w("VAL_WORD"), w("DIMINDEX_32")]),
          calc(),
          rw([]),
          @tactics.disch_then(
            t => @simp.once_rewrite_tac(ths([@equal.gsym(t)])),
          ),
          rw([w("WORD_SHL_WORD"), w("WORD_VAL")]),
          calc(),
          rw([]),
        ]),
      ),
      get_fact("enc_dest", [heads, "4*val(\{hash})"]),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn fast_candidate() -> Unit raise {
  let _ = lemma(
    "enc_empty_stack",
    "∃ vs : List[Value], NIL == vs",
    seq([exs(["(NIL : List[Value])"]), rw([])]),
  )
}
