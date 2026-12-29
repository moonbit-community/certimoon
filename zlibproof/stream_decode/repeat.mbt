// Relate both arithmetic branches of expand to read_run. The bit reader
// has already consumed the extra bits when expand is called.

///|
fn sd_repeat_rules() -> Unit raise {
  let data = "(input : \{bs})"
  let q = "(q : Num)"
  let c = "(s : Num)"
  let fields = "sd_repeat_bits(\{c})"
  def(
    "sd_repeat_bits",
    "sd_repeat_bits(\{c}) == (if s < 16 { 0 } else if s == 16 { 2 } else if s == 17 { 3 } else { 7 })",
  )
  let extra = "word(le_bits(\{data},\{q},\{fields}))"
  let count = "sd_repeat_count(word(\{c}),\{extra})"
  let value = "sd_repeat_byte(word(\{c}),\{word("prev")})"
  let nconv = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let words = @tactics.conv_tac(@words.word_reduce_conv)
  let plus = lemma(
    "sd_repeat_add",
    "∀ input : \{bs}, ∀ q : Num, ∀ k : Num, ∀ base : Num, k <= 7 && base <= 11 → " +
    "val((word_add(word(le_bits(input,q,k)),word(base)) : Word[32])) == base+le_bits(input,q,k)",
    seq([
      strip,
      @tactics.mp_tac(at("le_bits_bound", ["(k : Num)", data, q])),
      @logic.have(
        "EXP(2,(k : Num)) <= EXP(2,7)",
        seq([rw([@arith.thm("LE_EXP")]), @int.asm_arith_tac]),
      ),
      rw([@equal.gsym(@words.thm("WORD_ADD"))]),
      @tactics.disch_tac,
      @tactics.undisch_tac(tm("EXP(2,(k : Num)) <= EXP(2,7)")),
      nconv,
      @tactics.disch_tac,
      sd_fact(
        "sd_val_word",
        ["le_bits(\{data},\{q},(k : Num))+(base : Num)"],
        @int.asm_arith_tac,
      ),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_repeat_correct",
    "∀ input : \{bs}, ∀ lens : \{sd_ns}, ∀ q : Num, ∀ prev : Word[32], ∀ s : Num, s < 19 → " +
    "!(q == 0) && (s == 16 → !(LENGTH(lens) == 0) && val(prev) == LAST(lens)) && (16 <= s → in_bits(input,q,\{fields})) → " +
    "read_run(input,lens,(s,q)) == (q+\{fields},val(\{count}),val(\{value}))",
    seq([
      @tactics.gen_tac,
      @tactics.gen_tac,
      @tactics.gen_tac,
      @tactics.gen_tac,
      @tactics.conv_tac(@calc_num.expand_cases_conv),
      rw([
        thm("sd_repeat_bits"),
        thm("read_run"),
        @pair.thm("FST"),
        @pair.thm("SND"),
        thm("length_run"),
        thm("sd_repeat_count"),
        thm("sd_repeat_byte"),
        thm("wasm_bool_zero"),
      ]),
      nconv,
      words,
      rw([@arith.thm("ADD_CLAUSES")]),
      nconv,
      @tactics.repeat_tac(@tactics.conj_tac),
      strip,
      arw([]),
      @simp.asm_simp_tac(
        ths([
          plus,
          arith("2 <= 7"),
          arith("3 <= 7"),
          arith("7 <= 7"),
          arith("3 <= 11"),
          arith("11 <= 11"),
        ]),
      ),
      words,
      arw([]),
    ]),
    kind="theorem",
  )
}
