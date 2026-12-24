// The conditional at index 13 compares the signed dictionary length
// with the window size. Its subtraction discards only the old prefix.

///|
let sd_dict_len : String = word("word(LENGTH(\{sd_bulk_ys}))")

///|
let sd_dict_test = "wasm_bool(word_igt(\{sd_dict_len},word(32768)))"

///|
let sd_dict_k : String = word(
  "if \{sd_dict_test} == word(0) { \{sd_dict_len} } else { word(32768) }",
)

///|
let sd_dict_base = "word_sub(\{sd_dict_len},\{sd_dict_k})"

///|
let sd_dict_pos = "word_and(\{sd_dict_k},word(32767))"

///|
let sd_dict_args : Array[String] = [
  word("p"),
  word("word(8192)"),
  word("dict"),
  word(sd_dict_base),
  sd_dict_k,
]

///|
let sd_dict_limit : String = "40960 <= LENGTH(\{sd_xs}) && val(\{word("p")})+LENGTH(xs) <= 4294967296 && " +
  "LENGTH(\{sd_bulk_ys}) < 2147483648 && val(\{word("dict")})+LENGTH(ys) <= 4294967296"

///|
let sd_dict_ms = "val(\{word("p")})+LENGTH(\{sd_xs}) <= ms && val(\{word("dict")})+LENGTH(\{sd_bulk_ys}) <= ms"

///|
fn sd_dict_after(xs : String) -> String {
  sd_bulk_contents(
    xs,
    "8192",
    sd_bulk_ys,
    "val(\{sd_dict_base})",
    "val(\{sd_dict_k})",
  )
}

///|
fn sd_dict_rules() -> Unit raise {
  let ys = sd_bulk_ys
  let n = "LENGTH(\{ys})"
  let k = "ring_len(\{n})"
  let base = "val(\{sd_dict_base})"
  let count = "val(\{sd_dict_k})"
  let _ = lemma(
    "sd_dict_count",
    "∀ ys : \{bs}, \{n} < 2147483648 → \{sd_dict_k} == word(\{k})",
    seq([
      strip,
      sd_fact("sd_ival_word", [n], arw([])),
      arw([thm("wasm_bool_zero"), @words.thm("WORD_IGT"), thm("ring_len")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([])])),
      @logic.have("\{n} == 32768", @int.asm_arith_tac),
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_dict_span",
    "∀ ys : \{bs}, \{n} < 2147483648 → \{base} == \{n}-\{k} && \{count} == \{k} && " +
    "\{sd_dict_pos} == word(ring_start(ys)) && \{base}+\{count} == LENGTH(ys) && \{count} <= 32768",
    seq([
      gen,
      @tactics.disch_tac,
      sd_fact("sd_dict_count", [ys], arw([])),
      @tactics.mp_tac(at("sd_seed_length", [ys])),
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      sd_fact("sd_val_word", [n], @int.asm_arith_tac),
      sd_fact("sd_val_word", [k], @int.asm_arith_tac),
      sd_fact("val_sub_nowrap", [sd_dict_len, word("word(\{k})")], arw([])),
      arw([thm("sd_seed_mask")]),
    ]),
    kind="theorem",
  )
  let p = word("p")
  let src = word("dict")
  let a = "val(word_add(\{p},word(8192)))"
  let b = "val(word_add(\{src},\{sd_dict_base}))"
  let _ = lemma(
    "sd_dict_bounds",
    "∀ p : Word[32], ∀ dict : Word[32], ∀ xs : \{bs}, ∀ ys : \{bs}, ∀ ms : Num, " +
    "\{sd_dict_limit} && \{sd_dict_ms} → 8192+\{count} <= LENGTH(xs) && val(p)+8192 < 4294967296 && " +
    "\{base}+\{count} <= LENGTH(ys) && val(dict)+\{base} < 4294967296 && " +
    "\{a}+\{count} <= ms && \{b}+\{count} <= ms",
    seq([
      gen,
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      sd_fact("sd_dict_span", [ys], arw([])),
      @tactics.mp_tac(@bool.ispec(tm(src), @words.thm("VAL_BOUND"))),
      rw([@words.thm("DIMINDEX_32")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.disch_tac,
      @logic.have(
        "val(\{src})+\{base} < 4294967296",
        seq([arw([thm("ring_len")]), @class.cond_cases_tac, @int.asm_arith_tac]),
      ),
      sd_fact("val_add_nowrap", [src, word(sd_dict_base)], arw([])),
      sd_fact(
        "val_add_nowrap",
        [p, word("word(8192)")],
        seq([@tactics.conv_tac(@words.word_reduce_conv), @int.asm_arith_tac]),
      ),
      @tactics.rule_assum_tac(
        @simp.rewrite_rule(
          ths([@words.word_reduce_conv(tm("val((word(8192) : Word[32]))"))]),
        ),
      ),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "sd_dict_written",
    "∀ xs : \{bs}, ∀ ys : \{bs}, 40960 <= LENGTH(xs) && LENGTH(ys) < 2147483648 → LENGTH(\{sd_dict_after(sd_xs)}) == LENGTH(xs)",
    seq([
      strip,
      sd_fact("sd_dict_span", [ys], arw([])),
      @tactics.match_mp_tac(thm("sd_patch_length")),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          @int.asm_arith_tac,
          seq([
            @tactics.match_mp_tac(thm("bulk_slice_length")),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )
}

///|
fn sd_dict_image() -> Unit raise {
  let l = @lists.thm
  let ys = sd_bulk_ys
  let n = "LENGTH(\{ys})"
  let k = "ring_len(\{n})"
  let src = "drop(\{n}-\{k},\{ys})"
  let tail = "(tail : \{bs})"
  let init = "APPEND(sd_initial,\{tail})"
  let _ = lemma(
    "sd_slice_skip",
    "∀ xs : \{bs}, ∀ ys : \{bs}, ∀ n : Num, " +
    "take(LENGTH(xs)+n,APPEND(xs,ys)) == APPEND(xs,take(n,ys)) && drop(LENGTH(xs)+n,APPEND(xs,ys)) == drop(n,ys)",
    seq([
      @lists.list_induct_tac,
      arw([
        l("LENGTH"),
        l("APPEND"),
        @arith.thm("ADD_CLAUSES"),
        @wasm.thm("take"),
        @wasm.thm("drop"),
      ]),
    ]),
  )
  let _ = lemma(
    "sd_dictionary_image",
    "∀ tail : \{bs}, ∀ ys : \{bs}, LENGTH(ys) < 2147483648 → " +
    "\{sd_dict_after(init)} == APPEND(sd_initial,sd_seed_scratch(tail,ys))",
    seq([
      strip,
      sd_fact("sd_dict_span", [ys], arw([])),
      @tactics.mp_tac(at("sd_seed_length", [ys])),
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      @logic.have(
        "LENGTH(\{src}) == \{k}",
        seq([rw([thm("length_drop")]), @int.asm_arith_tac]),
      ),
      @tactics.mp_tac(at("store_slice", [src, "(NIL : \{bs})"])),
      @tactics.mp_tac(at("sd_slice_skip", ["sd_initial", tail, "7936"])),
      rw([thm("sd_initial_length"), arith("256+7936 == 8192"), l("APPEND_NIL")]),
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      arw([thm("sd_seed_scratch"), @equal.gsym(l("APPEND_ASSOC"))]),
      strip,
      arw([]),
    ]),
    kind="theorem",
  )
  let updated = sd_dict_written().replace_all(old=sd_xs, new=sd_cleared(init))
  let image = "sd_write(sd_write(\{updated},20,\{word("eof")}),12,word(2))"
  let _ = lemma(
    "sd_dictionary_residual",
    "∀ tail : \{bs}, ∀ ys : \{bs}, ∀ eof : Word[32], 40704 <= LENGTH(tail) && LENGTH(ys) < 2147483648 → " +
    "sd_residual(\{image},dec_start(ys),ys,NIL,NIL)",
    seq([
      strip,
      sd_fact("sd_seeded_start", [tail, ys, word("eof")], arw([])),
      @simp.asm_simp_tac(
        ths([
          thm("sd_start_zero_0"),
          thm("sd_start_zero_4"),
          thm("sd_dictionary_image"),
        ]),
      ),
      sd_fact("sd_dict_span", [ys], arw([])),
      sd_fact("sd_dict_count", [ys], arw([])),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_seed_view")]))),
      arw([thm("sd_start_zero_0"), thm("sd_start_zero_4"), thm("sd_seed_mask")]),
    ]),
    kind="theorem",
  )
}
