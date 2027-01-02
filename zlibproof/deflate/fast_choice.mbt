// Capacity bound and block-header bit-packing lemmas for Fast mode.

///|
fn fast_choice_rules() -> Unit raise {
  let a = @arith.thm
  let needed = "FST(fast_cost(last,r,n,b))"
  let cost = ["(last : Bool)", "(r : Num)", "0", "1", "(n : Num)", "(b : Num)"]
  let _ = lemma(
    "enc_cost_word",
    "∀ n : Num, ∀ r : Num, ∀ b : Num, ∀ last : Bool, " +
    "n <= 32768 && r < 8 → \{needed} < 4294967296",
    seq([
      strip(),
      @tactics.mp_tac(at("fast_cost_bound", cost)),
      @int.asm_arith_tac,
    ]),
  )
  let x = "(x : Num)"
  let r = "(r : Num)"
  let last = "(last : Bool)"
  let fixed = "(fixed : Bool)"
  let tag = "(if \{last} { 1 } else { 0 })+2*(if \{fixed} { 1 } else { 0 })"
  let bits = "\{x}+EXP(2,\{r})*(\{tag})"
  let low = "word_add(wasm_bool(last),word_jshl(wasm_bool(fixed),word(1)))"
  let joined = "word_or(word(x),word_jshl(\{low},word(r)))"
  let _ = lemma(
    "enc_tag_bits",
    "∀ x : Num, ∀ r : Num, ∀ last : Bool, ∀ fixed : Bool, " +
    "r < 8 && x < EXP(2,r) → \{joined} == (word(\{bits}) : Word[32]) && \{bits} < EXP(2,r+3)",
    seq([
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      have(
        "\{tag} < EXP(2,3)",
        seq([
          @class.asm_cases_tac(tm(last)),
          @class.asm_cases_tac(tm(fixed)),
          arw([]),
          calc(),
          rw([]),
        ]),
      ),
      get_fact(
        "enc_append_i32",
        [r, "3", x, tag],
        tac=seq([arw([]), @int.asm_arith_tac]),
      ),
      get_fact("append_bits_bound", [r, "3", x, tag], tac=arw([])),
      have(
        "\{low} == (word(\{tag}) : Word[32])",
        seq([
          @class.asm_cases_tac(tm(last)),
          @class.asm_cases_tac(tm(fixed)),
          arw([@wasm.thm("wasm_bool"), a("MULT_CLAUSES")]),
          calc(),
          @tactics.conv_tac(@words.word_reduce_conv),
          rw([]),
        ]),
      ),
      both([thm("append_bits"), @pair.thm("FST")]),
      arw([]),
    ]),
  )
}
