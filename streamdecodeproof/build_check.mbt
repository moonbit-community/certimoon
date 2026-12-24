// The builder tests for exact Kraft equality. The distance alphabet
// may be empty, and either data alphabet may have a one-bit singleton.

///|
let sd_total_codes = "sd_rank_start(\{sd_lens},val(\{word("lim")})+1)"

///|
let sd_occupied = "code_space(\{sd_lens},val(\{word("lim")}))"

///|
fn sd_build_acceptance() -> Unit raise {
  let xs = sd_lens
  let d = sd_depth
  let a = word("allow")
  let tot = "sd_rank_start(\{xs},\{d}+1)"
  let occ = "code_space(\{xs},\{d})"
  let fit = "0 < depth && depth <= 15 && ALL((v : Num) => v <= depth,lens) && LENGTH(lens) <= 288"
  let _ = lemma(
    "sd_accept_decision",
    "∀ lens : \{sd_ns}, ∀ depth : Num, ∀ allow : Word[32], \{fit} → " +
    "(sd_accept(lens,depth,allow) == (\{occ} == EXP(2,depth) || " +
    "(allow == word(1) && \{tot} == 0) || (!(depth == 7) && \{tot} == 1 && count(lens,1) == 1)))",
    seq([
      strip,
      sd_fact("sd_rank_start_full", [xs, d], arw([])),
      sd_fact("sd_rank_start_single", [xs, d], arw([])),
      arw([thm("sd_accept"), thm("tree_complete"), thm("tree_singleton")]),
      @tactics.repeat_tac(
        @tactics.first_x_assum(t => {
          guard @basics.is_eq(@kernel.concl(t)) &&
            @logic.head_name(@equal.rhs(@kernel.concl(t))) == "ALL" else {
            return @tactics.no_tac
          }
          rw([@equal.gsym(t)])
        }),
      ),
      rw([
        arith(
          "∀ x : Num, ∀ y : Num, (x == y && y == 1) == (x == 1 && y == 1)",
        ),
      ]),
      @meson.meson_tac(ths([])),
    ]),
    kind="theorem",
  )
  let lim = word("lim")
  let val = "val(\{lim})"
  let total = sd_total_codes
  let l = @words.thm
  let calc = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let wc = @tactics.conv_tac(@words.word_reduce_conv)
  let _ = lemma(
    "sd_build_limit",
    "∀ lens : \{sd_ns}, ∀ lim : Word[32], 1 <= val(lim) && LENGTH(lens) <= 288 → " +
    "(if wasm_bool(word_ule((word(\{total}) : Word[32]),word(1))) == (word(0) : Word[32]) { lim } else { word(\{total}) }) == word(sd_search_limit(lens,val(lim)))",
    seq([
      strip,
      @tactics.assume_tac(at("sd_rank_bound", [xs, "\{val}+1"])),
      sd_fact("sd_val_word", [total], @int.asm_arith_tac),
      arw([
        thm("sd_search_limit"),
        thm("wasm_bool_zero"),
        thm("val_ule"),
        l("VAL_WORD_1"),
        l("WORD_VAL"),
      ]),
      @class.cond_cases_tac,
      arw([l("WORD_VAL")]),
    ]),
  )
  let _ = lemma(
    "sd_build_full",
    "∀ lens : \{sd_ns}, ∀ lim : Word[32], val(lim) <= 15 && LENGTH(lens) <= 288 → " +
    "((word(\{sd_occupied}) == word_jshl(word(1),lim)) == (\{sd_occupied} == EXP(2,val(lim))))",
    seq([
      strip,
      sd_fact("sd_code_bound", [xs, val], arw([])),
      @logic.have(
        "\{sd_occupied} < 4294967296",
        seq([rw([thm("code_space")]), arw([])]),
      ),
      @logic.have(
        "EXP(2,\{val}) <= EXP(2,15)",
        seq([rw([@arith.thm("LE_EXP")]), @int.asm_arith_tac]),
      ),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      calc,
      @tactics.disch_tac,
      sd_fact("val_jshl", [word("word(1)"), lim], @int.asm_arith_tac),
      sd_fact("sd_val_word", [sd_occupied], arw([])),
      arw([
        @equal.gsym(l("VAL_EQ")),
        l("VAL_WORD_1"),
        @arith.thm("MULT_CLAUSES"),
      ]),
      @logic.have("EXP(2,\{val}) < 4294967296", @int.asm_arith_tac),
      @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
    ]),
  )
  let _ = lemma(
    "sd_build_empty",
    "∀ lens : \{sd_ns}, ∀ lim : Word[32], ∀ allow : Word[32], LENGTH(lens) <= 288 && val(allow) <= 1 → " +
    "(word_and(allow,wasm_bool((word(\{total}) : Word[32]) == word(0))) == word(0)) == !(allow == word(1) && \{total} == 0)",
    seq([
      strip,
      @tactics.assume_tac(at("sd_rank_bound", [xs, "\{val}+1"])),
      sd_fact("sd_val_word", [total], @int.asm_arith_tac),
      @logic.have(
        "\{a} == word(0) || allow == word(1)",
        seq([
          rw([@equal.gsym(l("VAL_EQ")), l("VAL_WORD_0"), l("VAL_WORD_1")]),
          @int.asm_arith_tac,
        ]),
      ),
      @tactics.pop_assum(t => @tactics.strip_assume_tac(t)),
      arw([@equal.gsym(l("VAL_EQ")), l("VAL_WORD_0"), @wasm.thm("wasm_bool")]),
      @class.cond_cases_tac,
      wc,
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_marked(extra : String) -> String {
  sd_bstate(
    ["b"],
    [
      "lim",
      "b",
      "n",
      "word(\{sd_total_codes})",
      "word(\{sd_occupied})",
      "word(0)",
    ],
    "sd_scatter(rows,lens,val(lim),LENGTH(lens)) && \{extra}",
  )
}

///|
fn sd_build_mark(f : Contract) -> Piece raise {
  let body = tm(f.goal())
  let code = ops(f)
  let rule = at("sd_table_store32", [
    "(v : List[Value])",
    "(l : List[Value])",
    word("p"),
    word("word(0)"),
    sd_rows,
    "(al : Num)",
    "0",
    "(fp : \{rty})",
    word("x"),
  ])
  @logic.record(
    "sd_table_mark",
    @bool.gen_all(
      @simp.rewrite_rule(
        ths([
          @words.thm("WORD_ADD_0"),
          @words.thm("VAL_WORD_0"),
          @arith.thm("ADD_CLAUSES"),
        ]),
      )(rule),
    ),
  )
  let count = at("sd_table_load32", [
    "(v : List[Value])",
    "(l : List[Value])",
    word("p"),
    word("word(0)"),
    sd_rows,
    "(al : Num)",
    "4",
    "(fp : \{rty})",
  ])
  @logic.record(
    "sd_table_count_one",
    @bool.gen_all(
      @simp.rewrite_rule(
        ths([
          @words.thm("WORD_ADD_0"),
          @words.thm("VAL_WORD_0"),
          @arith.thm("ADD_CLAUSES"),
        ]),
      )(count),
    ),
  )
  scalar_piece(
    "build_mark",
    body,
    tm(sd_range_inv("true", exit_=true)),
    code[15:23].to_owned(),
    tm(sd_marked("true")),
    extra_rules=["sd_table_mark"],
    vcs=[
      @int.asm_arith_tac,
      seq([
        sd_witness([
          "sd_write(\{sd_rows},0,word(sd_search_limit(\{sd_lens},val(\{word("lim")}))))",
        ]),
        sd_fact("sd_build_limit", [sd_lens, word("lim")], arw([])),
        sd_fact(
          "sd_scatter_begin",
          [sd_rows, sd_lens, "val(\{word("lim")})"],
          seq([arw([]), @int.asm_arith_tac]),
        ),
        @tactics.first_x_assum(t => {
          if @logic.head_name(@kernel.concl(t)) == "star" {
            @tactics.mp_tac(t)
          } else {
            @tactics.no_tac
          }
        }),
        arw([]),
      ]),
    ],
  )
}

///|
fn sd_one_code_test(rows : String) -> String {
  let first = "wasm_bool(!((word(\{sd_total_codes}) : Word[32]) == word(1)))"
  let second = "wasm_bool(!((word(sd_at(\{rows},4)) : Word[32]) == word(1)))"
  "word_or(word_or(\{first},\{second}),wasm_bool(\{word("lim")} == word(7))) == word(0)"
}

///|
fn sd_one_code() -> Unit raise {
  let xs = sd_lens
  let lim = word("lim")
  let _ = lemma(
    "sd_one_code",
    "∀ rows : \{bs}, ∀ lens : \{sd_ns}, ∀ lim : Word[32], 1 <= val(lim) && LENGTH(lens) <= 288 && " +
    "sd_scatter(rows,lens,val(lim),LENGTH(lens)) → ((\{sd_one_code_test(sd_rows)}) == (!(val(lim) == 7) && \{sd_total_codes} == 1 && count(lens,1) == 1))",
    seq([
      rw([thm("sd_scatter")]),
      gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @logic.have(
        "sd_bucket(\{sd_rows},\{xs},LENGTH(lens),1)",
        seq([
          @tactics.first_assum(@tactics.match_mp_tac),
          arw([arith("1 <= 1")]),
        ]),
      ),
      @tactics.undisch_tac(tm("sd_bucket(\{sd_rows},\{xs},LENGTH(lens),1)")),
      rw([thm("sd_bucket")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @tactics.assume_tac(at("sd_rank_bound", [xs, "val(\{lim})+1"])),
      sd_fact("sd_val_word", [sd_total_codes], @int.asm_arith_tac),
      rw([thm("sd_bool_or"), thm("wasm_bool_zero")]),
      rw([@equal.gsym(@words.thm("VAL_EQ")), thm("sd_cell_val")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
}
