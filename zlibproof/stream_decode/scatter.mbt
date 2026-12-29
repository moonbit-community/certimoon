// A cursor at depth d is the base rank plus the number of d's still
// present in the unprocessed prefix. All higher slots are already final.

///|
fn sd_scatter_rules() -> Unit raise {
  let rows = sd_rows
  let xs = sd_lens
  let depth = sd_depth
  let j = "(j : Num)"
  let t = "(t : Num)"
  let prefix = "sd_freq(widths_take(\{t},\{xs}),\{j})"
  let start = "sd_rank_start(\{xs},\{j})"
  let max_ = "sd_search_limit(\{xs},\{depth})"
  let out = "sd_write(\{rows},0,word(\{max_}))"
  let count = "count(\{xs},\{j})"
  let row = (s : String) => {
    "sd_at(\{s},4*j) == \{count} && sd_at(\{s},4*j+64) == first(lens,j) && sd_at(\{s},4*j+128) == \{start}+\{prefix} && " +
    "(∀ k : Num, \{prefix} <= k && k < \{count} → le_bits(\{s},8*(192+2*(\{start}+k)),16) == symbol_at(lens,j,k,0))"
  }
  def("sd_bucket", "sd_bucket(\{rows},\{xs},\{t},\{j}) == (\{row(rows)})")
  def(
    "sd_scatter",
    "sd_scatter(\{rows},\{xs},\{depth},\{t}) == (sd_at(rows,0) == \{max_} && " +
    "(∀ j : Num, 1 <= j && j <= depth → sd_bucket(rows,lens,t,j)))",
  )
  let _ = lemma(
    "sd_scatter_end",
    sd_row_vars +
    "sd_scatter(rows,lens,depth,0) → sd_canonical(rows,0,lens,depth)",
    seq([
      rw([
        thm("sd_scatter"),
        thm("sd_bucket"),
        thm("sd_canonical"),
        thm("sd_freq"),
        thm("widths_take"),
        @lists.thm("FILTER"),
        @lists.thm("LENGTH"),
        @arith.thm("LE_0"),
        @arith.thm("ADD_CLAUSES"),
        arith("∀ j : Num, 64+4*j == 4*j+64 && 128+4*j == 4*j+128"),
      ]),
    ]),
  )
  let _ = lemma(
    "sd_scatter_begin",
    sd_row_vars +
    "1 <= depth && depth <= 15 && 192 <= LENGTH(rows) && sd_ranges(rows,lens,depth,depth) → " +
    "LENGTH(\{out}) == LENGTH(rows) && sd_scatter(\{out},lens,depth,LENGTH(lens))",
    seq([
      rw([thm("sd_ranges")]),
      gen,
      @tactics.disch_then(a => @tactics.strip_assume_tac(a)),
      sd_fact("sd_limit_bound", [xs, depth], arw([])),
      sd_fact("sd_val_word", [max_], @int.asm_arith_tac),
      sd_fact(
        "sd_write_view",
        [rows, "0", word("word(\{max_})")],
        @int.asm_arith_tac,
      ),
      arw([thm("sd_scatter")]),
      @tactics.x_gen_tac(tm(j)),
      @tactics.disch_then(a => @tactics.strip_assume_tac(a)),
      sd_fact("sd_freq_pos", [xs, j], @int.asm_arith_tac),
      @tactics.assume_tac(at("sd_rank_step", [xs, j])),
      sd_fact(
        "sd_write_other32",
        [rows, "0", word("word(\{max_})"), "4*\{j}"],
        @int.asm_arith_tac,
      ),
      sd_fact(
        "sd_write_other32",
        [rows, "0", word("word(\{max_})"), "4*\{j}+64"],
        @int.asm_arith_tac,
      ),
      sd_fact(
        "sd_write_other32",
        [rows, "0", word("word(\{max_})"), "4*\{j}+128"],
        @int.asm_arith_tac,
      ),
      @simp.asm_simp_tac(
        ths([
          thm("sd_bucket"),
          thm("sd_split_end"),
          arith("∀ x : Num, ∀ y : Num, !(x <= y && y < x)"),
        ]),
      ),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_scatter_empty",
    sd_row_vars +
    "ALL((x : Num) => x == 0,lens) && sd_scatter(rows,lens,depth,LENGTH(lens)) → sd_canonical(rows,0,lens,depth)",
    seq([
      gen,
      @tactics.disch_then(a => @tactics.strip_assume_tac(a)),
      @tactics.match_mp_tac(thm("sd_scatter_end")),
      @tactics.undisch_tac(
        tm("sd_scatter(\{rows},\{xs},\{depth},LENGTH(lens))"),
      ),
      rw([thm("sd_scatter")]),
      @tactics.disch_then(a => @tactics.strip_assume_tac(a)),
      arw([]),
      @tactics.x_gen_tac(tm(j)),
      @tactics.disch_then(a => @tactics.strip_assume_tac(a)),
      @logic.have(
        "sd_bucket(\{rows},\{xs},LENGTH(lens),\{j})",
        seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])]),
      ),
      sd_fact(
        "sd_count_absent",
        [xs, j, "0"],
        seq([
          arw([arith("∀ x : Num, (x <= 0) == (x == 0)")]),
          @int.asm_arith_tac,
        ]),
      ),
      sd_fact("sd_freq_pos", [xs, j], @int.asm_arith_tac),
      @tactics.undisch_tac(tm("sd_bucket(\{rows},\{xs},LENGTH(lens),\{j})")),
      arw([
        thm("sd_bucket"),
        thm("sd_split_end"),
        thm("widths_take"),
        arith("∀ k : Num, !(k < 0)"),
      ]),
      rw([thm("sd_freq"), @lists.thm("FILTER"), @lists.thm("LENGTH")]),
    ]),
  )
  let _ = lemma(
    "sd_slot_injective",
    "∀ lens : \{sd_ns}, ∀ j : Num, ∀ d : Num, ∀ k : Num, ∀ i : Num, k < count(lens,j) && i < count(lens,d) && " +
    "sd_rank_start(lens,j)+k == sd_rank_start(lens,d)+i → j == d && k == i",
    seq([
      gen,
      @tactics.mp_tac(at("sd_rank_order", [xs, j, "(d : Num)"])),
      @tactics.mp_tac(at("sd_rank_order", [xs, "(d : Num)", j])),
      @class.asm_cases_tac(tm("\{j} == (d : Num)")),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
}
