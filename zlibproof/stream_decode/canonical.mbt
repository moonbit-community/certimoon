// Codes are assigned in increasing width, then in symbol order.
// A wrapped subtraction on a code below the first code cannot be a hit.

///|
fn sd_code_rows() -> Unit raise {
  let xs = "(xs : \{sd_ns})"
  let d = "(d : Num)"
  let l = @lists.thm
  let a = @arith.thm
  let w = @words.thm
  let calc = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let all = "∀ xs : \{sd_ns}, ∀ d : Num, "
  let cons = [l("LENGTH"), l("FILTER"), a("ADD_CLAUSES")]
  let _ = lemma(
    "sd_rank_bound",
    all + "sd_rank_start(xs,d)+count(xs,d) <= LENGTH(xs)",
    seq([
      rw([thm("count"), thm("sd_rank_start")]),
      @lists.list_induct_tac,
      gen,
      @tactics.try_tac(
        @tactics.first_x_assum(t => @tactics.mp_tac(@bool.spec(tm(d), t))),
      ),
      rw(cons),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw(cons)])),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_first_bound",
    "∀ d : Num, ∀ xs : \{sd_ns}, LENGTH(xs) <= 288 → first(xs,d)+576 <= 576*EXP(2,d)",
    seq([
      @nums.induct_tac,
      gen,
      rw([thm("first"), a("EXP")]),
      @tactics.try_tac(@logic.solve(@int.arith_tac)),
      @tactics.first_assum(t => @tactics.mp_tac(@bool.spec(tm(xs), t))),
      @tactics.mp_tac(at("sd_rank_bound", [xs, d])),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_code_bound",
    all +
    "d <= 15 && LENGTH(xs) <= 288 → first(xs,d)+count(xs,d) < 4294967296",
    seq([
      strip,
      @logic.have(
        "EXP(2,\{d}) <= EXP(2,15)",
        seq([rw([a("LE_EXP")]), @int.asm_arith_tac]),
      ),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      calc,
      @tactics.mp_tac(at("sd_first_bound", [d, xs])),
      @tactics.mp_tac(at("sd_rank_bound", [xs, d])),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_sub_range",
    "∀ code : Word[32], ∀ base : Num, ∀ n : Num, base+n < 4294967296 → " +
    "(word_ult(word_sub(code,word(base)),word(n)) == (base <= val(code) && val(code) < base+n))",
    seq([
      strip,
      @logic.have(
        "(base : Num) < 4294967296 && (n : Num) < 4294967296", @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      @simp.asm_simp_tac(
        ths([
          thm("val_ult"),
          w("VAL_WORD_SUB_CASES"),
          w("DIMINDEX_32"),
          thm("sd_val_word"),
        ]),
      ),
      calc,
      @class.cond_cases_tac,
      @int.asm_arith_tac,
    ]),
  )
  for shift in [1, 2] {
    let _ = lemma(
      "sd_row_stride_\{shift}",
      "∀ j : Word[32], val(j) <= 288 → val(word_jshl(j,word(\{shift}))) == \{1<<shift}*val(j)",
      seq([
        strip,
        @tactics.mp_tac(at("val_jshl", [word("j"), word("word(\{shift})")])),
        @tactics.conv_tac(@words.word_reduce_conv),
        calc,
        rw([]),
        @tactics.disch_tac,
        arw([]),
        @tactics.match_mp_tac(a("MOD_LT")),
        @int.asm_arith_tac,
      ]),
    )
  }
  let _ = lemma(
    "sd_rank_word",
    "∀ code : Word[32], ∀ base : Num, ∀ n : Num, ∀ start : Num, ∀ cap : Word[32], " +
    "base+n < 4294967296 && start+n <= val(cap) && val(cap) <= 288 && base <= val(code) && val(code) < base+n → " +
    "(!word_uge(word_add(word_sub(code,word(base)),word(start)),cap) && " +
    "val(word_jshl(word_add(word_sub(code,word(base)),word(start)),word(1)))+192 == 192+2*(start+(val(code)-base)))",
    seq([
      gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @logic.have(
        "(base : Num) < 4294967296 && (start : Num) < 4294967296 && " +
        "val((code : Word[32]))-base+start < 4294967296 && val(code)-base+start <= 288",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      sd_fact(
        "sd_row_stride_1",
        [
          word(
            "word_add(word_sub((code : Word[32]),word((base : Num))),word((start : Num)))",
          ),
        ],
        @simp.asm_simp_tac(
          ths([thm("val_add_nowrap"), thm("val_sub_nowrap"), thm("sd_val_word")]),
        ),
      ),
      @logic.split_conjs(),
      @simp.asm_simp_tac(
        ths([
          thm("val_uge"),
          thm("sd_row_stride_1"),
          thm("val_add_nowrap"),
          thm("val_sub_nowrap"),
          thm("sd_val_word"),
        ]),
      ),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_lookup_correct() -> Unit raise {
  let rows = "(rows : \{bs})"
  let xs = "(lens : \{sd_ns})"
  let limit = "(limit : Num)"
  let g = word("g")
  let d = "val(\{g})"
  let cap = word("cap")
  let code = word("a")
  let c = "val(\{code})"
  let base = "first(\{xs},\{d})"
  let n = "count(\{xs},\{d})"
  let start = "sd_rank_start(\{xs},\{d})"
  let hit = "\{base} <= \{c} && \{c} < \{base}+\{n}"
  let bounds = "1 <= val(g) && val(g) <= limit && limit <= 15 && LENGTH(lens) <= val(cap) && val(cap) <= 288"
  let row_args = "∀ rows : \{bs}, ∀ lens : \{sd_ns}, ∀ limit : Num, ∀ g : Word[32], "
  let _ = lemma(
    "sd_row_values",
    row_args +
    "sd_canonical(rows,0,lens,limit) && 1 <= val(g) && val(g) <= limit && limit <= 15 → " +
    "sd_at(rows,val(word_jshl(g,word(2)))+0) == count(lens,val(g)) && " +
    "sd_at(rows,val(word_jshl(g,word(2)))+64) == first(lens,val(g)) && " +
    "sd_at(rows,val(word_jshl(g,word(2)))+128) == sd_rank_start(lens,val(g)) && " +
    "(∀ k : Num, k < count(lens,val(g)) → le_bits(rows,8*(192+2*(sd_rank_start(lens,val(g))+k)),16) == symbol_at(lens,val(g),k,0))",
    seq([
      gen,
      rw([thm("sd_canonical"), @arith.thm("ADD_CLAUSES")]),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      sd_fact("sd_row_stride_2", [g], @int.asm_arith_tac),
      arw([arith("∀ j : Num, 4*j+64 == 64+4*j && 4*j+128 == 128+4*j")]),
      @tactics.first_assum(@tactics.match_mp_tac),
      arw([]),
    ]),
  )
  let rest = "∀ rest : (Word[32],Word[32],Word[32],Word[32],Word[32],Word[32]), "
  let _ = lemma(
    "sd_lookup_correct",
    row_args +
    "∀ cap : Word[32], ∀ u : Word[32], ∀ r : Word[32], ∀ w : Word[32], ∀ a : Word[32], " +
    rest +
    "sd_canonical(rows,0,lens,limit) && \{bounds} → " +
    "sd_lookup(rows,cap,u,r,w,a,g,rest) == (if \{hit} { (u,r,w,a,g,word(symbol_at(lens,val(g),val(a)-first(lens,val(g)),0))) } else { rest })",
    seq([
      strip,
      sd_fact("sd_row_values", [rows, xs, limit, g], arw([])),
      @tactics.assume_tac(at("sd_rank_bound", [xs, d])),
      sd_fact("sd_code_bound", [xs, d], @int.asm_arith_tac),
      sd_fact("sd_sub_range", [code, base, n], arw([])),
      arw([thm("sd_lookup")]),
      @class.cond_cases_tac,
      arw([]),
      @logic.split_conjs(),
      sd_fact("sd_rank_word", [code, base, n, start, cap], @int.asm_arith_tac),
      @logic.have("\{c}-\{base} < \{n}", @int.asm_arith_tac),
      @simp.asm_simp_tac(ths([])),
    ]),
    kind="theorem",
  )
}
