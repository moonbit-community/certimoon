// The canonical decoder only needs first+count at the current depth
// and the inverse rank on success. Generate those facts from the runs
// of widths, without expanding a 288-element list in every token VC.

///|
fn fixed_tables() -> Unit raise {
  let rep = @lists.thm("REPLICATE")
  let app = @lists.thm("APPEND")
  let _ = lemma(
    "zfilter_run",
    "∀ n : Num, ∀ x : Num, ∀ d : Num, LENGTH(FILTER((y : Num) => y == d, REPLICATE(n,x))) == (if x == d { n } else { 0 })",
    seq([
      @nums.induct_tac,
      gen(),
      @class.asm_cases_tac(tm("(x : Num) == (d : Num)")),
      arw([rep, @lists.thm("FILTER"), @lists.thm("LENGTH")]),
    ]),
  )
  let _ = lemma(
    "zsymbol_run",
    "∀ n : Num, ∀ x : Num, ∀ xs : \{ns}, ∀ d : Num, ∀ j : Num, ∀ i : Num, symbol_at(APPEND(REPLICATE(n,x),xs),d,j,i) == (if x == d && j<n { i+j } else { symbol_at(xs,d,if x == d { j-n } else { j },i+n) })",
    seq([
      @nums.induct_tac,
      gen(),
      rw([
        rep,
        app,
        thm("symbol_at"),
        @arith.thm("ADD_CLAUSES"),
        @arith.thm("SUB_0"),
        arith("∀ j : Num, !(j<0)"),
      ]),
      @class.asm_cases_tac(tm("(x : Num) == (d : Num)")),
      arw([
        arith("∀ i : Num, ∀ n : Num, i+1+n == SUC(i+n)"),
        arith("∀ j : Num, ∀ n : Num, j-1-n == j-SUC(n)"),
      ]),
      @tactics.struct_cases_tac(
        @bool.spec(tm("(j : Num)"), @nums.thm("num_CASES")),
      ),
      arw([
        @nums.thm("NOT_SUC"),
        arith("∀ n : Num, 0<SUC(n)"),
        arith("∀ j : Num, ∀ n : Num, (SUC(j)<SUC(n)) == (j<n)"),
        @arith.thm("ADD_CLAUSES"),
        arith("∀ j : Num, SUC(j)-1 == j"),
        arith("∀ j : Num, ∀ n : Num, SUC(j)-SUC(n) == j-n"),
        arith("∀ i : Num, ∀ n : Num, i+1+n == SUC(i+n)"),
      ]),
    ]),
  )
  let _ = lemma(
    "zsymbol_tail",
    "∀ n : Num, ∀ x : Num, ∀ d : Num, ∀ j : Num, ∀ i : Num, symbol_at(REPLICATE(n,x),d,j,i) == (if x == d && j<n { i+j } else { i+n })",
    seq([
      gen(),
      @tactics.mp_tac(
        at("zsymbol_run", [
          "(n : Num)",
          "(x : Num)",
          "(NIL : \{ns})",
          "(d : Num)",
          "(j : Num)",
          "(i : Num)",
        ]),
      ),
      rw([@lists.thm("APPEND_NIL"), thm("symbol_at")]),
    ]),
  )
  let next = lemma(
    "zfirst_next",
    "∀ lens : \{ns}, ∀ d : Num, first(lens,d+1) == 2*(first(lens,d)+count(lens,d))",
    rw([@equal.gsym(@arith.thm("ADD1")), thm("first")]),
  )
  for
    (name, lens, width) in [
      ("lit", "fixed_litlen_lengths", 9),
      ("dist", "fixed_dist_lengths", 5),
    ] {
    let limit = if name == "lit" {
      "if d < 7 { 0 } else if d == 7 { 24 } else if d == 8 { 200 } else { 512 }"
    } else {
      "if d < 5 { 0 } else { 32 }"
    }
    let sym = if name == "lit" {
      "if d == 7 { c+256 } else if c < 192 { c-48 } else if d == 8 { c+88 } else { c-256 }"
    } else {
      "c"
    }
    def("z\{name}_limit", "z\{name}_limit(d) == (\{limit})")
    def("z\{name}_symbol", "z\{name}_symbol((d : Num),(c : Num)) == (\{sym})")
    let eqs = [thm("first")]
    for k in 0..<=width {
      if k > 0 {
        let r = @bool.ispecl(@list.List([tm(lens), tm("\{k-1}")]), next)
        eqs.push(@equal.conv_rule(@calc_num.num_reduce_conv, r))
      }
    }
    let _ = lemma(
      "z\{name}_table",
      "∀ d : Num, d < \{width+1} → first(\{lens},d)+count(\{lens},d) == z\{name}_limit(d) && (∀ c : Num, first(\{lens},d) <= c && c < z\{name}_limit(d) → symbol_at(\{lens},d,c-first(\{lens},d),0) == z\{name}_symbol(d,c))",
      seq([
        @tactics.conv_tac(@calc_num.expand_cases_conv),
        rw(eqs),
        rw([
          thm("count"),
          thm(lens),
          @lists.thm("FILTER_APPEND"),
          @lists.thm("LENGTH_APPEND"),
          thm("zfilter_run"),
          thm("zsymbol_run"),
          thm("zsymbol_tail"),
          thm("z\{name}_symbol"),
          thm("z\{name}_limit"),
        ]),
        calc(),
        rw([]),
        calc(),
        rw([]),
        strip(),
        @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([])])),
        @int.asm_arith_tac,
      ]),
    )
  }
}

///|
fn canonical_rules() -> Unit raise {
  let vars = "∀ input : \{bs}, ∀ p : Num, ∀ lens : \{ns}, ∀ d : Num, ∀ c : Num, "
  def(
    "zsearch", "zsearch(input,p,lens,d,c) == huff_search(15-d,input,p,lens,d+1,c)",
  )
  let next = "2*c+stream_bit(input,p)"
  let _ = lemma(
    "zsearch_step",
    vars +
    "d < 15 → zsearch(input,p,lens,d,c) == (if !(p+1 <= 8*LENGTH(input)) { (0,0) } else { if first(lens,d+1) <= \{next} && \{next} < first(lens,d+1)+count(lens,d+1) { (symbol_at(lens,d+1,\{next}-first(lens,d+1),0),p+1) } else { zsearch(input,p+1,lens,d+1,\{next}) } })",
    seq([
      strip(),
      have("15-(d : Num) == SUC(15-(d+1))", @int.asm_arith_tac),
      arw([thm("zsearch"), thm("huff_search"), thm("in_bits")]),
    ]),
  )
  let _ = lemma(
    "zsearch_start",
    "∀ input : \{bs}, ∀ p : Num, ∀ lens : \{ns}, decode_symbol(input,p,lens,15) == zsearch(input,p,lens,0,0) && first(lens,1) == 0",
    seq([
      rw([
        thm("decode_symbol"),
        thm("zsearch"),
        @arith.thm("SUB_0"),
        @arith.thm("ADD_CLAUSES"),
      ]),
      gen(),
      @tactics.mp_tac(at("zfirst_next", ["(lens : \{ns})", "0"])),
      calc(),
      rw([thm("first"), thm("count")]),
      calc(),
      rw([]),
    ]),
  )
  let _ = lemma(
    "zsearch_ranges",
    vars +
    "d < 9 && c < EXP(2,d) && first(lens,d+1) <= 2*c → \{next} < EXP(2,d+1) && \{next} < 512 && first(lens,d+1) <= \{next}",
    seq([
      strip(),
      have(
        "EXP(2,(d : Num)) <= EXP(2,8)",
        seq([rw([@arith.thm("LE_EXP")]), @int.asm_arith_tac]),
      ),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      calc(),
      @tactics.mp_tac(at("stream_bit_bound", ["(input : \{bs})", "(p : Num)"])),
      rw([@equal.gsym(@arith.thm("ADD1")), @arith.thm("EXP")]),
      @int.asm_arith_tac,
    ]),
  )
  let threshold = "zpick(zpick(word(24),zpick(word(200),word(512), (word(d) : Word[32]) == word(8)), (word(d) : Word[32]) == word(7)),word(0),word_uge((word(d) : Word[32]),word(7)))"
  let _ = lemma(
    "zlit_threshold",
    "∀ d : Num, d < 10 → \{threshold} == word(zlit_limit(d)) && zlit_limit(d) <= 512",
    seq([
      @tactics.conv_tac(@calc_num.expand_cases_conv),
      rw([thm("zpick"), thm("zlit_limit")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      calc(),
      rw([]),
    ]),
  )
  let x = "(word(c) : Word[32])"
  let y = "(word(d) : Word[32])"
  let sym = "zpick(word_add(\{x},word(256)),zpick(word_sub(\{x},word(48)),zpick(word_add(\{x},word(88)),word_sub(\{x},word(256)),\{y} == word(8)),word_ult(\{x},word(192))),\{y} == word(7))"
  let _ = lemma(
    "zlit_rank",
    "∀ d : Num, ∀ c : Num, d < 10 && c < 512 && first(fixed_litlen_lengths,d) <= c && c < zlit_limit(d) → \{sym} == word(zlit_symbol(d,c)) && zlit_symbol(d,c)<288",
    seq([
      strip(),
      have(
        "(d : Num) == 7 || d == 8 || d == 9",
        seq([
          both([thm("zlit_limit")]),
          @class.asm_cases_tac(tm("(d : Num) < 7")),
          both([]),
          @int.asm_arith_tac,
        ]),
      ),
      @tactics.pop_assum(t => @tactics.strip_assume_tac(t)),
      @logic.subst_only("d"),
      @tactics.mp_tac(at("zlit_table", ["7"])),
      @tactics.mp_tac(at("zlit_table", ["8"])),
      calc(),
      rw([thm("zlit_limit")]),
      calc(),
      rw([]),
      strip(),
      @tactics.mp_tac(at("zfirst_next", ["fixed_litlen_lengths", "7"])),
      @tactics.mp_tac(at("zfirst_next", ["fixed_litlen_lengths", "8"])),
      arw([]),
      calc(),
      strip(),
      both([
        thm("zlit_limit"),
        thm("zlit_symbol"),
        thm("zpick"),
        thm("val_ult"),
        @equal.gsym(@words.thm("WORD_ADD")),
      ]),
      @tactics.conv_tac(@words.word_reduce_conv),
      calc(),
      val_words_tac(),
      arw([]),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([])])),
      @tactics.try_tac(solve(@int.asm_arith_tac)),
      @tactics.try_tac(
        solve(
          seq([@tactics.match_mp_tac(thm("zword_sub")), @int.asm_arith_tac]),
        ),
      ),
    ]),
  )
}
