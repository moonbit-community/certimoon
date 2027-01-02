// RFC 1952 framing return-code projections and small word lemmas shared across
// the 7 `#hol.wat` source inline-WAT kernels.

///|
fn header_rules() -> Unit raise {
  def_q(
    "gindex",
    @quote.q(
      "gindex((i : Num)) == (if i == 0 { word(4294967295) } else { word(i) } : Word[32])",
    ),
  )
  def_q(
    "ggate",
    @quote.q(
      "ggate((nw : Word[32]), (nt : Word[32])) == (if val(nw) < 4096 || val(nt) < 8192 { word(4294967292) } else { word(0) } : Word[32])",
    ),
  )
  prim_q(
    "gheader",
    @quote.q(
      (
        #|gheader(Ok(xs,p)) == (word(p) : Word[32]) &&
        #|gheader(Invalid) == word(4294967295) &&
        #|gheader(ChecksumMismatch) == word(4294967289) &&
        #|gheader(OutputFull) == word(4294967294) &&
        #|gheader(Exhausted) == word(4294967295) &&
        #|gheader(UnsupportedDictionary) == word(4294967295) &&
        #|gheader(NeedDictionary(id)) == word(4294967295) &&
        #|gheader(WrongDictionary(id)) == word(4294967295)
      ),
    ),
    on="decodeResult",
  )
  prim_q(
    "gret",
    @quote.q(
      (
        #|gret(Ok(xs,p)) == (word(LENGTH(xs)) : Word[32]) &&
        #|gret(Invalid) == word(4294967295) &&
        #|gret(ChecksumMismatch) == word(4294967289) &&
        #|gret(OutputFull) == word(4294967294) &&
        #|gret(Exhausted) == word(4294967295) &&
        #|gret(UnsupportedDictionary) == word(4294967293) &&
        #|gret(NeedDictionary(id)) == word(4294967291) &&
        #|gret(WrongDictionary(id)) == word(4294967290)
      ),
    ),
    on="decodeResult",
  )
  let _ = lemma_q(
    "gzero",
    @quote.q(
      "∀ k : Num, k < 4294967296 → (((word(k) : Word[32]) == word(0)) == (k == 0))",
    ),
    seq([
      strip(),
      rw([@equal.gsym(@words.thm("VAL_EQ_0"))]),
      val_words_tac(),
      rw([]),
    ]),
  )
  let _ = lemma_q(
    "gor_zero",
    @quote.q(
      "∀ p : Bool, ∀ q : Bool, (word_or(wasm_bool(p),wasm_bool(q)) == word(0)) == (!p && !q)",
    ),
    seq([
      gen(),
      @class.bool_cases_tac(@kernel.mk_var("p", @kernel.bool_ty)),
      @class.bool_cases_tac(@kernel.mk_var("q", @kernel.bool_ty)),
      rw([@wasm.thm("wasm_bool")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
    ]),
  )
  let _ = lemma_q(
    "gbyte_test",
    @quote.q(
      "∀ x : Word[8], ∀ k : Num, k < 4294967296 → (((word_zx(x) : Word[32]) == word(k)) == (val(x) == k))",
    ),
    seq([
      strip(),
      rw([@equal.gsym(@words.thm("VAL_EQ")), thm("val_byte_zx")]),
      val_words_tac(),
      rw([]),
    ]),
  )
}
