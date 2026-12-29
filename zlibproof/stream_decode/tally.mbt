// Counts include the unused zero widths. After the count pass, slot
// zero is free for the depth bound used by the search loop.

///|
let sd_rows = "(rows : \{bs})"

///|
let sd_lens = "(lens : \{sd_ns})"

///|
let sd_depth = "(depth : Num)"

///|
let sd_row_vars = "∀ rows : \{bs}, ∀ lens : \{sd_ns}, ∀ depth : Num, "

///|
fn sd_tally_rules() -> Unit raise {
  let rows = sd_rows
  let xs = sd_lens
  let depth = sd_depth
  let t = "(t : Num)"
  let d = "(d : Num)"
  let j = "(j : Num)"
  let i = "(i : Num)"
  let w = word("w")
  let x = word("x")
  let l = @lists.thm
  let nums = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let start = "APPEND(REPLICATE(64,(word(0) : Word[8])),drop(64,\{rows}))"
  let _ = lemma(
    "sd_clear_octet",
    "∀ rows : \{bs}, ∀ i : Num, i < 64 → zbyte(\{start},i) == 0",
    seq([
      strip,
      arw([thm("zbyte"), l("EL_APPEND"), l("LENGTH_REPLICATE")]),
      @simp.asm_simp_tac(ths([thm("sd_zero_byte"), @words.thm("VAL_WORD_0")])),
    ]),
  )
  let _ = lemma(
    "sd_clear_word",
    "∀ rows : \{bs}, ∀ i : Num, i+4 <= 64 → sd_at(\{start},i) == 0",
    seq([
      strip,
      @logic.have(
        "\{i} < 64 && i+1 < 64 && i+2 < 64 && i+2+1 < 64",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      @simp.asm_simp_tac(ths([thm("sd_at_octets"), thm("sd_clear_octet")])),
      nums,
    ]),
  )
  let _ = lemma(
    "sd_word_index",
    "∀ rows : \{bs}, ∀ i : Num, ∀ j : Num, ∀ x : Word[32], 4*i+4 <= LENGTH(rows) && 4*j+4 <= LENGTH(rows) → " +
    "sd_at(sd_write(rows,4*i,x),4*j) == (if i == j { val(x) } else { sd_at(rows,4*j) })",
    seq([
      strip,
      @tactics.thenl(
        @class.cond_cases_tac,
        @list.List([
          seq([
            @tactics.mp_tac(at("sd_write_view", [rows, "4*\{i}", x])),
            arw([]),
            @int.asm_arith_tac,
          ]),
          seq([
            @tactics.match_mp_tac(thm("sd_write_other32")),
            arw([]),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )
  def(
    "sd_tally",
    "sd_tally(\{rows},\{xs},\{depth},\{t}) == (∀ d : Num, d <= depth → sd_at(rows,4*d) == sd_freq(widths_take(t,lens),d))",
  )
  let _ = lemma(
    "sd_tally_initial",
    sd_row_vars +
    "depth <= 15 && 64 <= LENGTH(rows) → LENGTH(\{start}) == LENGTH(rows) && sd_tally(\{start},lens,depth,0)",
    seq([
      rw([
        thm("sd_tally"),
        thm("sd_freq"),
        thm("widths_take"),
        l("FILTER"),
        l("LENGTH"),
        l("LENGTH_APPEND"),
        l("LENGTH_REPLICATE"),
        thm("length_drop"),
      ]),
      strip,
      @tactics.try_tac(@tactics.match_mp_tac(thm("sd_clear_word"))),
      @int.asm_arith_tac,
    ]),
  )
  let here = "sd_freq(widths_take(\{t},\{xs}),\{d})"
  let next = "sd_write(\{rows},4*\{d},word(\{here}+1))"
  let _ = lemma(
    "sd_tally_next",
    sd_row_vars +
    "∀ t : Num, ∀ d : Num, depth <= 15 && 64 <= LENGTH(rows) && LENGTH(lens) <= 288 && " +
    "t < LENGTH(lens) && EL(t,lens) == d && d <= depth && sd_tally(rows,lens,depth,t) → " +
    "LENGTH(\{next}) == LENGTH(rows) && sd_tally(\{next},lens,depth,t+1)",
    seq([
      gen,
      @tactics.disch_then(a => @tactics.strip_assume_tac(a)),
      sd_fact("sd_split_widths", [t, xs], @int.asm_arith_tac),
      sd_fact("sd_split_next", [t, xs], arw([])),
      @tactics.strip_assume_tac(
        at("sd_freq_bound", ["widths_take(\{t},\{xs})", d]),
      ),
      sd_fact("sd_val_word", ["\{here}+1"], @int.asm_arith_tac),
      sd_fact(
        "sd_write_view",
        [rows, "4*\{d}", word("word(\{here}+1)")],
        @int.asm_arith_tac,
      ),
      @tactics.undisch_tac(tm("sd_tally(\{rows},\{xs},\{depth},\{t})")),
      rw([thm("sd_tally")]),
      @tactics.disch_tac,
      @tactics.conj_tac,
      @tactics.try_tac(@logic.solve(arw([]))),
      @tactics.x_gen_tac(tm(j)),
      @tactics.disch_tac,
      sd_fact(
        "sd_word_index",
        [rows, d, j, word("word(\{here}+1)")],
        @int.asm_arith_tac,
      ),
      arw([thm("sd_freq_snoc")]),
      @simp.asm_simp_tac(ths([])),
    ]),
  )
  let stride = "val(word_jshl(\{w},word(2)))+0"
  let upd = "sd_write(\{rows},\{stride},word_add(word(sd_at(rows,\{stride})),word(1)))"
  let _ = lemma(
    "sd_tally_store",
    sd_row_vars +
    "∀ t : Num, ∀ w : Word[32], depth <= 15 && 64 <= LENGTH(rows) && LENGTH(lens) <= 288 && " +
    "t < LENGTH(lens) && val(w) == EL(t,lens) && val(w) <= depth && sd_tally(rows,lens,depth,t) → " +
    "LENGTH(\{upd}) == LENGTH(rows) && sd_tally(\{upd},lens,depth,t+1)",
    seq([
      strip,
      sd_fact("sd_row_stride_2", [w], @int.asm_arith_tac),
      @logic.have(
        "sd_at(\{rows},4*val(\{w})) == sd_freq(widths_take(\{t},\{xs}),val(\{w}))",
        seq([
          @tactics.undisch_tac(tm("sd_tally(\{rows},\{xs},\{depth},\{t})")),
          rw([thm("sd_tally")]),
          @tactics.disch_then(a => @tactics.match_mp_tac(a)),
          arw([]),
        ]),
      ),
      @tactics.mp_tac(at("sd_tally_next", [rows, xs, depth, t, "val(\{w})"])),
      sd_both([@arith.thm("ADD_CLAUSES"), @words.thm("WORD_ADD")]),
      @tactics.undisch_tac(
        tm(
          "sd_at(\{rows},4*val(\{w})) == sd_freq(widths_take(\{t},\{xs}),val(\{w}))",
        ),
      ),
      arw([]),
      @tactics.disch_tac,
      arw([]),
      @meson.meson_tac(ths([])),
    ]),
  )
}
