// The two copy instructions share one source interval. Expose its
// bytes once and put back exactly the prefix and suffix of each region.

///|
fn sd_store_span() -> Unit raise {
  let addr = word("addr")
  let off = word("off")
  let at_ = word("idx")
  let d = "val(word_add(\{addr},word_add(\{off},\{at_})))"
  let n = "(n : Num)"
  let a = "val(\{addr})"
  let i = "val(\{off})+val(\{at_})"
  let _ = lemma(
    "sd_store_span",
    "∀ addr : Word[32], ∀ off : Word[32], ∀ idx : Word[32], ∀ n : Num, ∀ size : Num, ∀ ms : Num, " +
    "0 < n && val(addr)+size <= 4294967296 && val(addr)+size <= ms && val(off)+val(idx)+n <= size → " +
    "\{d} == \{a}+(\{i}) && \{a}+(\{i})+\{n} <= 4294967296 && \{a}+(\{i})+\{n} <= ms",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact("val_add_nowrap", [off, at_], @int.asm_arith_tac),
      sd_fact(
        "val_add_nowrap",
        [addr, "word_add(\{off},\{at_})"],
        @int.asm_arith_tac,
      ),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_store_ring_span() -> Unit raise {
  let p = word("p")
  let pos = word("c60")
  let delta = "word_sub(\{pos},word(4294959104))"
  let d = "val(word_add(\{p},\{delta}))"
  let a = "val(\{p})+8192+val(\{pos})"
  let _ = lemma(
    "sd_store_ring_span",
    "∀ p : Word[32], ∀ c60 : Word[32], ∀ n : Num, ∀ ms : Num, " +
    "0 < n && val(p)+40960 <= 4294967296 && val(p)+40960 <= ms && val(c60)+n <= 32768 → " +
    "\{d} == \{a} && \{a}+n <= 4294967296 && \{a}+n <= ms",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @logic.have(
        "val(\{delta}) == val(\{pos})+8192",
        seq([
          rw([@words.thm("VAL_WORD_SUB_CASES"), @words.thm("DIMINDEX_32")]),
          @tactics.conv_tac(@words.word_reduce_conv),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          @class.cond_cases_tac,
          @int.asm_arith_tac,
        ]),
      ),
      sd_fact("val_add_nowrap", [p, delta], @int.asm_arith_tac),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_store_slices() -> Array[(String, String, String)] {
  let x = (v : String) => "val(\{word(v)})"
  [
    (x("dst"), sd_dst_image("(y : \{bs})"), "\{x("off")}+\{x("c4")}"),
    ("\{x("p")}+8192", "(ring : \{bs})", x("c60")),
    (x("src"), "(input : \{bs})", "\{x("i")}+\{x("c0")}"),
  ]
}

///|
fn sd_stored_side(a : String, xs : String, i : String, k : String) -> String {
  "star(pts(\{a},take(\{i},\{xs})),pts(\{a}+(\{i})+\{k},drop(\{k},drop(\{i},\{xs}))))"
}
