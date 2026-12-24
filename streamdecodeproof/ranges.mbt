// The second pass builds the first-code and cumulative-rank rows.
// A rank is still the end of its bucket until the final scatter pass.

///|
fn sd_range_rules() -> Unit raise {
  let xs = sd_lens
  let rows = sd_rows
  let depth = sd_depth
  let d = "(d : Num)"
  let j = "(j : Num)"
  let guard_ = "1 <= \{d} && \{d} <= \{depth} && depth <= 15 && 192 <= LENGTH(\{rows}) && LENGTH(\{xs}) <= 288"
  let left = "sd_write(\{rows},4*\{d}+64,word(first(\{xs},\{d})))"
  let both = "sd_write(\{left},4*\{d}+128,word(sd_rank_start(\{xs},\{d}+1)))"
  def(
    "sd_ranges",
    "sd_ranges(\{rows},\{xs},\{depth},(t : Num)) == " +
    "((∀ j : Num, 1 <= j && j <= depth → sd_at(rows,4*j) == count(lens,j)) && " +
    "(∀ j : Num, 1 <= j && j <= t → sd_at(rows,4*j+64) == first(lens,j) && sd_at(rows,4*j+128) == sd_rank_start(lens,j+1)))",
  )
  let _ = lemma(
    "sd_range_initial",
    sd_row_vars +
    "sd_tally(rows,lens,depth,LENGTH(lens)) → sd_ranges(rows,lens,depth,0)",
    seq([
      rw([
        thm("sd_tally"),
        thm("sd_ranges"),
        thm("sd_split_end"),
        arith("∀ j : Num, !(1 <= j && j <= 0)"),
      ]),
      strip,
      @logic.have("0 < \{j}", @int.asm_arith_tac),
      @simp.asm_simp_tac(ths([thm("sd_freq_pos")])),
    ]),
  )
  let _ = lemma(
    "sd_range_pair",
    sd_row_vars +
    "∀ d : Num, \{guard_} → " +
    "LENGTH(\{both}) == LENGTH(rows) && sd_at(\{both},4*d+64) == first(lens,d) && sd_at(\{both},4*d+128) == sd_rank_start(lens,d+1)",
    seq([
      gen,
      @tactics.disch_then(a => @tactics.strip_assume_tac(a)),
      sd_fact("sd_code_bound", [xs, d], @int.asm_arith_tac),
      @tactics.assume_tac(at("sd_rank_bound", [xs, "\{d}+1"])),
      sd_fact("sd_val_word", ["first(\{xs},\{d})"], @int.asm_arith_tac),
      sd_fact(
        "sd_val_word",
        ["sd_rank_start(\{xs},\{d}+1)"],
        @int.asm_arith_tac,
      ),
      sd_fact(
        "sd_write_view",
        [rows, "4*\{d}+64", word("word(first(\{xs},\{d}))")],
        @int.asm_arith_tac,
      ),
      sd_fact(
        "sd_write_view",
        [left, "4*\{d}+128", word("word(sd_rank_start(\{xs},\{d}+1))")],
        @int.asm_arith_tac,
      ),
      sd_fact(
        "sd_write_other32",
        [
          left,
          "4*\{d}+128",
          word("word(sd_rank_start(\{xs},\{d}+1))"),
          "4*\{d}+64",
        ],
        @int.asm_arith_tac,
      ),
      arw([]),
    ]),
  )
  let step = "sd_ranges(rows,lens,depth,d-1)"
  for offset in [0, 64, 128] {
    let cell = if offset == 0 { "4*\{j}" } else { "4*\{j}+\{offset}" }
    let before = if offset == 0 { "j <= depth" } else { "j < d" }
    let _ = lemma(
      "sd_range_keep_\{offset}",
      sd_row_vars +
      "∀ d : Num, ∀ j : Num, \{guard_} && 1 <= j && \{before} → " +
      "sd_at(\{both},\{cell}) == sd_at(rows,\{cell})",
      seq([
        strip,
        sd_fact(
          "sd_write_view",
          [rows, "4*\{d}+64", word("word(first(\{xs},\{d}))")],
          @int.asm_arith_tac,
        ),
        sd_fact(
          "sd_write_other32",
          [rows, "4*\{d}+64", word("word(first(\{xs},\{d}))"), cell],
          @int.asm_arith_tac,
        ),
        sd_fact(
          "sd_write_other32",
          [left, "4*\{d}+128", word("word(sd_rank_start(\{xs},\{d}+1))"), cell],
          @int.asm_arith_tac,
        ),
        arw([]),
      ]),
    )
  }
  let _ = lemma(
    "sd_range_next",
    sd_row_vars +
    "∀ d : Num, \{guard_} && \{step} → LENGTH(\{both}) == LENGTH(rows) && sd_ranges(\{both},lens,depth,d)",
    seq([
      gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      sd_fact("sd_range_pair", [rows, xs, depth, d], arw([])),
      arw([]),
      @tactics.undisch_tac(tm("sd_ranges(\{rows},\{xs},\{depth},\{d}-1)")),
      rw([thm("sd_ranges")]),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            strip,
            sd_fact("sd_range_keep_0", [rows, xs, depth, d, j], arw([])),
            arw([]),
            @tactics.first_assum(@tactics.match_mp_tac),
            arw([]),
          ]),
          seq([
            @tactics.x_gen_tac(tm(j)),
            @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
            @class.asm_cases_tac(tm("\{j} == \{d}")),
            arw([]),
            sd_fact(
              "sd_range_keep_64",
              [rows, xs, depth, d, j],
              @int.asm_arith_tac,
            ),
            sd_fact(
              "sd_range_keep_128",
              [rows, xs, depth, d, j],
              @int.asm_arith_tac,
            ),
            arw([]),
            @tactics.first_assum(@tactics.match_mp_tac),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )
}

///|
fn sd_range_words() -> Unit raise {
  let w = @words.thm
  let xs = sd_lens
  let rows = sd_rows
  let depth = sd_depth
  let d = "(d : Num)"
  let t = "\{d}+1"
  let prev = "word(code_space(\{xs},\{d}))"
  let first = "word_jshl(\{prev},word(1))"
  let left = "sd_write(\{rows},4*(\{t})+64,\{first})"
  let freq = "word(sd_at(\{left},4*(\{t})+0))"
  let sum = "word_add(word(sd_rank_start(\{xs},\{t})),\{freq})"
  let occupied = "word_add(\{first},\{freq})"
  let both = "sd_write(\{left},4*(\{t})+128,\{sum})"
  let _ = lemma(
    "sd_first_shift",
    "∀ lens : \{sd_ns}, ∀ d : Num, (\{first} : Word[32]) == word(first(lens,d+1))",
    seq([
      rw([
        thm("code_space"),
        w("word_jshl"),
        w("VAL_WORD_1"),
        w("DIMINDEX_32"),
        w("WORD_SHL_WORD"),
        arith("∀ d : Num, d+1 == SUC(d)"),
        thm("first"),
      ]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
  let _ = lemma(
    "sd_rank_zero",
    "∀ lens : \{sd_ns}, sd_rank_start(lens,0+1) == 0 && code_space(lens,0) == 0",
    seq([
      rw([
        thm("sd_rank_step"),
        thm("code_space"),
        thm("first"),
        thm("count"),
        thm("sd_rank_start"),
        arith("∀ x : Num, !(x < 0)"),
        @arith.thm("ADD_CLAUSES"),
      ]),
      @lists.list_induct_tac,
      arw([@lists.thm("FILTER"), @lists.thm("LENGTH")]),
    ]),
  )
  let _ = lemma(
    "sd_range_store",
    sd_row_vars +
    "∀ d : Num, d < depth && depth <= 15 && 192 <= LENGTH(rows) && LENGTH(lens) <= 288 && sd_ranges(rows,lens,depth,d) → " +
    "LENGTH(\{both}) == LENGTH(rows) && (\{sum} : Word[32]) == word(sd_rank_start(lens,d+1+1)) && " +
    "(\{occupied} : Word[32]) == word(code_space(lens,d+1)) && sd_ranges(\{both},lens,depth,d+1)",
    seq([
      gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      sd_fact(
        "sd_range_next",
        [rows, xs, depth, t],
        seq([arw([arith("∀ x : Num, x+1-1 == x")]), @int.asm_arith_tac]),
      ),
      @logic.have(
        "sd_at(\{rows},4*(\{t})) == count(\{xs},\{t})",
        seq([
          @tactics.undisch_tac(tm("sd_ranges(\{rows},\{xs},\{depth},\{d})")),
          rw([thm("sd_ranges")]),
          @tactics.disch_then(u => @tactics.match_mp_tac(@bool.conjunct1(u))),
          @int.asm_arith_tac,
        ]),
      ),
      sd_fact(
        "sd_write_other32",
        [rows, "4*(\{t})+64", word(first), "4*(\{t})"],
        @int.asm_arith_tac,
      ),
      @logic.have(
        "\{freq} == (word(count(\{xs},\{t})) : Word[32])",
        arw([@arith.thm("ADD_CLAUSES")]),
      ),
      @logic.have(
        "(\{sum} : Word[32]) == word(sd_rank_start(\{xs},\{t}+1))",
        seq([
          @tactics.mp_tac(at("sd_rank_step", [xs, t])),
          @tactics.disch_tac,
          arw([]),
          rw([@equal.gsym(w("WORD_ADD"))]),
        ]),
      ),
      arw([]),
      arw([thm("sd_first_shift")]),
      rw([thm("code_space"), @equal.gsym(w("WORD_ADD"))]),
    ]),
  )
}
