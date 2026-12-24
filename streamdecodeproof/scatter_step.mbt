// The element at i has exactly the rank of the prefix strictly before i.
// Therefore it is safe to fill that slot while preserving the suffix.

///|
fn sd_scatter_step() -> Unit raise {
  let rows = sd_rows
  let xs = sd_lens
  let depth = sd_depth
  let i = "(i : Num)"
  let d = "(d : Num)"
  let j = "(j : Num)"
  let k = "(k : Num)"
  let x = word("x")
  let freq = (d : String) => "sd_freq(widths_take(\{i},\{xs}),\{d})"
  let rank = "sd_rank_start(\{xs},\{d})+\{freq(d)}"
  let q = "sd_rank_start(\{xs},\{j})+\{k}"
  let next = "sd_place(\{rows},\{d},\{rank},\{x})"
  let args = [rows, d, rank, x]
  let vars = sd_row_vars + "∀ i : Num, ∀ d : Num, ∀ x : Word[32], "
  let hyp = "i < LENGTH(lens) && LENGTH(lens) <= 288 && 192+2*LENGTH(lens) <= LENGTH(rows) && " +
    "1 <= d && d <= depth && depth <= 15 && EL(i,lens) == d && val(x) == i"
  let cut = "sd_freq(widths_take(\{i}+1,\{xs}),\{j})"
  let _ = lemma(
    "sd_cut_step",
    "∀ lens : \{sd_ns}, ∀ i : Num, ∀ d : Num, ∀ j : Num, i < LENGTH(lens) && EL(i,lens) == d → " +
    "\{cut} == (if d == j { \{freq(j)}+1 } else { \{freq(j)} })",
    seq([
      strip,
      sd_fact("sd_split_next", [i, xs], arw([])),
      arw([thm("sd_freq_snoc")]),
    ]),
  )
  let _ = lemma(
    "sd_slot_bounds",
    "∀ lens : \{sd_ns}, ∀ i : Num, ∀ d : Num, i < LENGTH(lens) && 1 <= d && EL(i,lens) == d → " +
    "\{freq(d)} < count(lens,d) && \{rank} < LENGTH(lens) && symbol_at(lens,d,\{freq(d)},0) == i",
    seq([
      gen,
      @tactics.disch_then(a => @tactics.strip_assume_tac(a)),
      sd_fact("sd_freq_pos", [xs, d], @int.asm_arith_tac),
      @tactics.assume_tac(at("sd_rank_bound", [xs, d])),
      @tactics.mp_tac(at("sd_scatter_rank", [i, xs])),
      arw([]),
      @tactics.disch_then(a => @tactics.strip_assume_tac(a)),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
  let slot = sd_fact("sd_slot_bounds", [xs, i, d], arw([]))
  let _ = lemma(
    "sd_bucket_next",
    vars +
    "∀ j : Num, \{hyp} && 1 <= j && j <= depth && sd_bucket(rows,lens,i+1,j) → sd_bucket(\{next},lens,i,j)",
    seq([
      gen,
      @tactics.disch_then(a => @tactics.strip_assume_tac(a)),
      slot,
      sd_fact("sd_place_row", args + [j], @int.asm_arith_tac),
      sd_fact("sd_cut_step", [xs, i, d, j], arw([])),
      @tactics.undisch_tac(tm("sd_bucket(\{rows},\{xs},\{i}+1,\{j})")),
      rw([thm("sd_bucket")]),
      @tactics.disch_then(a => @tactics.strip_assume_tac(a)),
      arw([]),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([@class.cond_cases_tac, arw([])]),
          seq([
            @tactics.x_gen_tac(tm(k)),
            @tactics.disch_then(a => @tactics.strip_assume_tac(a)),
            @tactics.assume_tac(at("sd_rank_bound", [xs, j])),
            sd_fact("sd_place_slot", args + [q], @int.asm_arith_tac),
            arw([]),
            @tactics.thenl(
              @class.cond_cases_tac,
              @list.List([
                seq([
                  sd_fact("sd_slot_injective", [xs, j, d, k, freq(d)], arw([])),
                  arw([]),
                ]),
                seq([
                  @tactics.first_assum(@tactics.match_mp_tac),
                  arw([]),
                  @class.cond_cases_tac,
                  arw([]),
                  @logic.subst_only("d"),
                  @int.asm_arith_tac,
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_scatter_next",
    vars +
    "\{hyp} && sd_scatter(rows,lens,depth,i+1) → " +
    "LENGTH(\{next}) == LENGTH(rows) && sd_scatter(\{next},lens,depth,i)",
    seq([
      rw([thm("sd_scatter")]),
      gen,
      @tactics.disch_then(a => @tactics.strip_assume_tac(a)),
      slot,
      sd_fact("sd_place_view", args, @int.asm_arith_tac),
      sd_fact("sd_place_other", args + ["0"], @int.asm_arith_tac),
      arw([]),
      strip,
      @tactics.match_mp_tac(at("sd_bucket_next", [rows, xs, depth, i, d, x, j])),
      @simp.asm_simp_tac(ths([])),
    ]),
  )
  let _ = lemma(
    "sd_scatter_skip",
    sd_row_vars +
    "∀ i : Num, i < LENGTH(lens) && EL(i,lens) == 0 && sd_scatter(rows,lens,depth,i+1) → sd_scatter(rows,lens,depth,i)",
    seq([
      rw([thm("sd_scatter")]),
      gen,
      @tactics.disch_then(a => @tactics.strip_assume_tac(a)),
      arw([]),
      @tactics.x_gen_tac(tm(j)),
      @tactics.disch_then(a => @tactics.strip_assume_tac(a)),
      @logic.have(
        "sd_bucket(\{rows},\{xs},\{i}+1,\{j})",
        seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])]),
      ),
      @logic.have("!(0 == \{j})", @int.asm_arith_tac),
      sd_fact("sd_cut_step", [xs, i, "0", j], arw([])),
      @tactics.undisch_tac(tm("sd_bucket(\{rows},\{xs},\{i}+1,\{j})")),
      arw([thm("sd_bucket")]),
    ]),
  )
}

///|
fn sd_scatter_words() -> Unit raise {
  let rows = sd_rows
  let xs = sd_lens
  let depth = sd_depth
  let w = word("w")
  let x = word("x")
  let d = "val(\{w})"
  let i = "val(\{x})"
  let freq = "sd_freq(widths_take(\{i},\{xs}),\{d})"
  let rank = "sd_rank_start(\{xs},\{d})+\{freq}"
  let off = "val(word_jshl(\{w},word(2)))+128"
  let slot = "word_sub(word(sd_at(\{rows},\{off})),word(1))"
  let dest = "val(word_jshl((\{slot} : Word[32]),word(1)))+192"
  let result = "sd_write16(sd_write(\{rows},\{off},\{slot}),\{dest},\{x})"
  let _ = lemma(
    "sd_scatter_store",
    sd_row_vars +
    "∀ x : Word[32], ∀ w : Word[32], " +
    "val(x) < LENGTH(lens) && LENGTH(lens) <= 288 && 192+2*LENGTH(lens) <= LENGTH(rows) && " +
    "1 <= val(w) && val(w) <= depth && depth <= 15 && EL(val(x),lens) == val(w) && sd_scatter(rows,lens,depth,val(x)+1) → " +
    "\{dest}+2 <= LENGTH(rows) && LENGTH(\{result}) == LENGTH(rows) && sd_scatter(\{result},lens,depth,val(x))",
    seq([
      gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      sd_fact("sd_slot_bounds", [xs, i, d], arw([])),
      sd_fact("sd_scatter_next", [rows, xs, depth, i, d, x], arw([])),
      sd_fact("sd_row_stride_2", [w], @int.asm_arith_tac),
      @logic.have(
        "sd_bucket(\{rows},\{xs},\{i}+1,\{d})",
        seq([
          @tactics.undisch_tac(tm("sd_scatter(\{rows},\{xs},\{depth},\{i}+1)")),
          rw([thm("sd_scatter")]),
          strip,
          @tactics.first_assum(@tactics.match_mp_tac),
          arw([]),
        ]),
      ),
      sd_fact("sd_cut_step", [xs, i, d, d], arw([])),
      @logic.have(
        "sd_at(\{rows},\{off}) == (\{rank})+1",
        seq([
          @tactics.undisch_tac(tm("sd_bucket(\{rows},\{xs},\{i}+1,\{d})")),
          arw([thm("sd_bucket"), @arith.thm("ADD_ASSOC")]),
          strip,
          arw([]),
        ]),
      ),
      @logic.have(
        "(\{slot} : Word[32]) == word(\{rank})",
        seq([
          arw([@words.thm("WORD_ADD")]),
          @tactics.match_accept_tac(
            @words.word_rule(
              tm("word_sub(word_add((y : Word[32]),word(1)),word(1)) == y"),
            ),
          ),
        ]),
      ),
      @logic.have(
        "val((\{slot} : Word[32])) == \{rank}",
        seq([
          arw([]),
          @tactics.match_mp_tac(thm("sd_val_word")),
          @int.asm_arith_tac,
        ]),
      ),
      sd_fact("sd_row_stride_1", [word(slot)], @int.asm_arith_tac),
      sd_both([thm("sd_place")]),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
}
