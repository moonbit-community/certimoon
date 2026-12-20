// Binary verification of the compiled MoonBit `binary_search` function.
//
// Everything in this file is test-only (`*_test.mbt` + `for "test"` imports):
// `moon build binverify/bsearch --target wasm --release` never compiles, links, or runs
// HOL Light or CertiMoon. The Wasm code terms are loaded directly from
// `bsearch_code_test.mbt` (extracted from `_build/wasm/release/.../binverify/bsearch/bsearch.wasm`)
// through `@wasm.code_of_wat` and `@logic.program`.

///|
using @logic {
  body_post,
  body_pre,
  call_post,
  call_pre,
  def,
  fprop,
  have,
  heap,
  lemma,
  program,
  record,
  rty,
  sassn,
  section,
  seq,
  solve,
  subst_vars,
  sym_prove,
  thm,
  ths,
  tm,
  w32,
  w8,
}

///|
let bsearch_theory_ref : Ref[@logic.Extension?] = Ref::{ val: None }

///|
fn bsearch_extension() -> @logic.Extension raise {
  match bsearch_theory_ref.val {
    Some(ext) => ext
    None => {
      let ext = @logic.extend_theory(
        "bsearch",
        fn() raise { build_bsearch_theory() },
        title="Compiled MoonBit Binary Search",
      )
      bsearch_theory_ref.val = Some(ext)
      ext
    }
  }
}

///|
/// Pure Wasm-independent word arithmetic and binary-search specification lemmas.
fn prove_bsearch_spec() -> Unit raise {
  let w = w32
  let lw = "List[\{w}]"

  def(
    "bsearch_sorted",
    "bsearch_sorted((xs : \{lw})) == (∀ i : Num, ∀ j : Num, i < j && j < LENGTH(xs) → word_ule(EL(i, xs), EL(j, xs)))",
  )
  def(
    "bsearch_post",
    "bsearch_post((xs : \{lw}), (target : \{w}), (r : \{w})) == ((r == word(4294967295) && (∀ j : Num, j < LENGTH(xs) → !(EL(j, xs) == target))) || (val(r) < LENGTH(xs) && EL(val(r), xs) == target))",
  )

  let val_word = [@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]

  // Signed 32-bit word operations agree with unsigned `val` on [0, 2^31).
  let _ = lemma(
    "bsearch_ival_nonneg",
    "∀ x : \{w}, val(x) < 2147483648 → ival(x) == int_of_num(val(x))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.rewrite_tac(ths([@words.thm("ival"), @words.thm("DIMINDEX_32")])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.rewrite_tac(ths([@int.thm("INT_OF_NUM_LT")])),
      have("!(2147483648 <= val((x : \{w})))", @int.asm_arith_tac),
      have("val((x : \{w})) < 2147483648", @int.asm_arith_tac),
      @simp.asm_rewrite_tac(ths([])),
    ]),
  )

  let _ = lemma(
    "bsearch_word_ilt_nonneg",
    "∀ x : \{w}, ∀ y : \{w}, val(x) < 2147483648 && val(y) < 2147483648 → (word_ilt(x, y) == (val(x) < val(y)))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.rewrite_tac(ths([@words.thm("word_ilt"), @words.thm("irelational2")])),
      have("ival((x : \{w})) == int_of_num(val(x))", seq([@tactics.match_mp_tac(thm("bsearch_ival_nonneg")), @int.asm_arith_tac])),
      have("ival((y : \{w})) == int_of_num(val(y))", seq([@tactics.match_mp_tac(thm("bsearch_ival_nonneg")), @int.asm_arith_tac])),
      @simp.asm_rewrite_tac(ths([@int.thm("INT_OF_NUM_LT")])),
    ]),
  )

  let _ = lemma(
    "bsearch_word_ile_nonneg",
    "∀ x : \{w}, ∀ y : \{w}, val(x) < 2147483648 && val(y) < 2147483648 → (word_ile(x, y) == (val(x) <= val(y)))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.rewrite_tac(ths([@words.thm("word_ile"), @words.thm("irelational2")])),
      have("ival((x : \{w})) == int_of_num(val(x))", seq([@tactics.match_mp_tac(thm("bsearch_ival_nonneg")), @int.asm_arith_tac])),
      have("ival((y : \{w})) == int_of_num(val(y))", seq([@tactics.match_mp_tac(thm("bsearch_ival_nonneg")), @int.asm_arith_tac])),
      @simp.asm_rewrite_tac(ths([@int.thm("INT_OF_NUM_LE")])),
    ]),
  )

  let _ = lemma(
    "bsearch_word_ige_nonneg",
    "∀ x : \{w}, ∀ y : \{w}, val(x) < 2147483648 && val(y) < 2147483648 → (word_ige(x, y) == (val(y) <= val(x)))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.rewrite_tac(ths([@words.thm("word_ige"), @words.thm("irelational2")])),
      have("ival((x : \{w})) == int_of_num(val(x))", seq([@tactics.match_mp_tac(thm("bsearch_ival_nonneg")), @int.asm_arith_tac])),
      have("ival((y : \{w})) == int_of_num(val(y))", seq([@tactics.match_mp_tac(thm("bsearch_ival_nonneg")), @int.asm_arith_tac])),
      @simp.asm_rewrite_tac(ths([@int.thm("INT_OF_NUM_GE"), @int.thm("INT_OF_NUM_LE")])),
      @int.arith_tac,
    ]),
  )

  // Signed >= is converse of signed <=.
  let _ = lemma(
    "bsearch_ige_ile",
    "∀ a : \{w}, ∀ b : \{w}, word_ige(a, b) == word_ile(b, a)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(ths([@words.thm("word_ige"), @words.thm("word_ile"), @words.thm("irelational2"), @int.thm("INT_GE")])),
    ]),
  )

  // Shifting left by 2 equals multiplying by 4 on 32-bit words.
  let _ = lemma(
    "bsearch_jshl_2",
    "∀ x : \{w}, word_jshl(x, word(2)) == word_mul(x, word(4))",
    seq([
      @tactics.gen_tac,
      @simp.rewrite_tac(
        ths([
          @equal.gsym(@words.thm("VAL_EQ")),
          @words.thm("word_jshl"),
          @words.thm("VAL_WORD_SHL"),
          @words.thm("VAL_WORD_MUL"),
        ] + val_word),
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.rewrite_tac(ths([@arith.thm("MULT_SYM")])),
    ]),
  )

  // Arithmetic right shift by 1 on a non-negative 32-bit word is division by 2.
  let _ = lemma(
    "bsearch_jshr_1_nonneg",
    "∀ x : \{w}, val(x) < 2147483648 → val(word_jshr(x, word(1))) == DIV(val(x), 2)",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.rewrite_tac(ths([@words.thm("word_jshr"), @words.thm("DIMINDEX_32"), @words.thm("VAL_WORD")])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.rewrite_tac(ths([@words.thm("word_ishr")])),
      have("ival((x : \{w})) == int_of_num(val(x))", seq([@tactics.match_mp_tac(thm("bsearch_ival_nonneg")), @int.asm_arith_tac])),
      @simp.asm_rewrite_tac(ths([@int.thm("INT_OF_NUM_POW")])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.rewrite_tac(ths([@int.thm("INT_OF_NUM_DIV"), @equal.gsym(@words.thm("WORD_IWORD")), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.match_mp_tac(@arith.thm("MOD_LT")),
      have("DIV(val((x : \{w})), 2) <= val(x)", seq([@tactics.mp_tac(@bool.ispecl(@list.List([tm("val((x : \{w}))"), tm("2")]), @arith.thm("DIV_LE"))), @int.arith_tac])),
      @int.asm_arith_tac,
    ]),
  )

  // Midpoint calculation: for 0 <= lo < hi < 2^31, mid = lo + ((hi - lo) >>_s 1)
  // satisfies lo <= mid < hi and mid == word(val(lo) + DIV(val(hi) - val(lo), 2)).
  let _ = lemma(
    "bsearch_mid_bounds",
    "∀ lo : \{w}, ∀ hi : \{w}, val(lo) < val(hi) && val(hi) < 2147483648 → val(word_add(lo, word_jshr(word_sub(hi, lo), word(1)))) == val(lo) + DIV(val(hi) - val(lo), 2) && val(lo) <= val(word_add(lo, word_jshr(word_sub(hi, lo), word(1)))) && val(word_add(lo, word_jshr(word_sub(hi, lo), word(1)))) < val(hi)",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      have(
        "val(word_sub((hi : \{w}), (lo : \{w}))) == val(hi) - val(lo)",
        seq([
          @simp.rewrite_tac(ths([@words.thm("VAL_WORD_SUB_CASES")])),
          have("val((lo : \{w})) <= val((hi : \{w}))", @int.asm_arith_tac),
          @simp.asm_rewrite_tac(ths([])),
        ]),
      ),
      have(
        "val(word_jshr(word_sub((hi : \{w}), (lo : \{w})), word(1))) == DIV(val(hi) - val(lo), 2)",
        seq([
          have("val(word_sub((hi : \{w}), (lo : \{w}))) < 2147483648", @int.asm_arith_tac),
          @tactics.mp_tac(@bool.ispec(tm("word_sub((hi : \{w}), (lo : \{w}))"), thm("bsearch_jshr_1_nonneg"))),
          @simp.asm_rewrite_tac(ths([])),
        ]),
      ),
      have(
        "2 * DIV(val((hi : \{w})) - val((lo : \{w})), 2) <= val(hi) - val(lo)",
        seq([
          @tactics.mp_tac(@bool.ispecl(@list.List([tm("val((hi : \{w})) - val((lo : \{w}))"), tm("2")]), @arith.thm("DIVISION"))),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          @int.arith_tac,
        ]),
      ),
      have(
        "val(word_add((lo : \{w}), word_jshr(word_sub((hi : \{w}), lo), word(1)))) == val(lo) + DIV(val(hi) - val(lo), 2)",
        seq([
          @simp.rewrite_tac(ths([@words.thm("VAL_WORD_ADD"), @words.thm("DIMINDEX_32")])),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          @simp.asm_rewrite_tac(ths([])),
          @tactics.match_mp_tac(@arith.thm("MOD_LT")),
          @int.asm_arith_tac,
        ]),
      ),
      @simp.asm_rewrite_tac(ths([])),
      @int.asm_arith_tac,
    ]),
  )

  // Pure binary search narrowing lemmas (completely independent of Wasm).
  let _ = lemma(
    "bsearch_narrow_right",
    "∀ xs : \{lw}, ∀ target : \{w}, ∀ mid : Num, bsearch_sorted(xs) && mid < LENGTH(xs) && word_ult(EL(mid, xs), target) → (∀ j : Num, j < mid + 1 → !(EL(j, xs) == target))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.thenl(
        @class.asm_cases_tac(tm("(j : Num) == (mid : Num)")),
        @list.List([
          seq([
            subst_vars(),
            @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@words.thm("WORD_ULT"), @equal.gsym(@words.thm("VAL_EQ"))]))),
            @int.asm_arith_tac,
          ]),
          seq([
            have("(j : Num) < (mid : Num)", @int.asm_arith_tac),
            have(
              "word_ule(EL((j : Num), (xs : \{lw})), EL((mid : Num), xs))",
              seq([
                @tactics.undisch_then(tm("bsearch_sorted((xs : \{lw}))"), th => @tactics.mp_tac(th)),
                @simp.rewrite_tac(ths([thm("bsearch_sorted")])),
                @tactics.disch_then(th => @tactics.match_mp_tac(th)),
                @simp.asm_rewrite_tac(ths([])),
              ]),
            ),
            @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@words.thm("WORD_ULE"), @words.thm("WORD_ULT"), @equal.gsym(@words.thm("VAL_EQ"))]))),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )

  let _ = lemma(
    "bsearch_narrow_left",
    "∀ xs : \{lw}, ∀ target : \{w}, ∀ mid : Num, bsearch_sorted(xs) && mid < LENGTH(xs) && !(EL(mid, xs) == target) && !(word_ult(EL(mid, xs), target)) → (∀ j : Num, mid <= j && j < LENGTH(xs) → !(EL(j, xs) == target))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.thenl(
        @class.asm_cases_tac(tm("(j : Num) == (mid : Num)")),
        @list.List([
          seq([subst_vars(), @tactics.rule_assum_tac(@simp.rewrite_rule(ths([]))), @simp.asm_rewrite_tac(ths([]))]),
          seq([
            have("(mid : Num) < (j : Num)", @int.asm_arith_tac),
            have(
              "word_ule(EL((mid : Num), (xs : \{lw})), EL((j : Num), xs))",
              seq([
                @tactics.undisch_then(tm("bsearch_sorted((xs : \{lw}))"), th => @tactics.mp_tac(th)),
                @simp.rewrite_tac(ths([thm("bsearch_sorted")])),
                @tactics.disch_then(th => @tactics.match_mp_tac(th)),
                @simp.asm_rewrite_tac(ths([])),
              ]),
            ),
            @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@words.thm("WORD_ULE"), @words.thm("WORD_ULT"), @equal.gsym(@words.thm("VAL_EQ"))]))),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )
}

///|
/// Build a list of `n` locals where `bound` maps selected slot indices to
/// expressions and every remaining slot is `s(k)` for a single scratch map
/// `s : (Num) -> Value` (avoiding deep nested existential unwinding).
fn locals_with_scratch(
  n : Int,
  bound : Map[Int, String],
  scratch_var? : String = "s",
) -> String {
  let slots = []
  for k in 0..<n {
    match bound.get(k) {
      Some(expr) => slots.push(expr)
      None => slots.push("\{scratch_var}(\{k})")
    }
  }
  "[" + slots.join(", ") + "]"
}

///|
/// Build a `(k : Num) -> Value` function matching concrete values at scratch
/// local indices `start..start+vals.length()-1`.
fn scratch_fn(start : Int, vals : Array[String]) -> String {
  let mut body = vals[vals.length() - 1]
  for idx = vals.length() - 2; idx >= 0; idx = idx - 1 {
    let k = start + idx
    body = "if k == \{k} { \{vals[idx]} } else { \{body} }"
  }
  "(k : Num) => \{body}"
}

///|
/// Register the three extracted Wasm programs from `bsearch_code_test.mbt`
/// and prove their module specification and closed adequacy theorem.
fn prove_bsearch_module() -> Unit raise {
  let w = w32
  let lw = "List[\{w}]"
  let i = (x : String) => "V_num(ConstInt32(\{x}))"
  let i32 = "T_num(T_i32)"
  let z = i("word(0)")

  // Parse the extracted WAT directly into HOL terms and register as named programs.
  let len_code = program(
    "bsearch_array_length_code",
    @term_syntax.print_term(@wasm.code_of_wat(bsearch_func_0_wat)),
  )
  let range_code = program(
    "bsearch_check_range_code",
    @term_syntax.print_term(@wasm.code_of_wat(bsearch_func_1_wat)),
  )
  let search_code = program(
    "bsearch_code",
    @term_syntax.print_term(@wasm.code_of_wat(bsearch_func_2_wat)),
  )

  // Function specs for the 3-function compiled module:
  //   0: array_length(p) -> n   (reads word at p - 4)
  //   1: check_range(idx, lo, hi) -> ()   (non-trapping when lo <=_s idx <=_s hi)
  //   2: binary_search(p, target) -> r    (reads MoonBit FixedArray[UInt] at p)
  let p_len = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => args == [\{i("(p : \{w})")}] && star(pts(val(word_sub(p, word(4))), serialise_i32((n : \{w}))), (R : \{rty})(gs, ms), h)"
  let q_len = "(res : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => res == [\{i("(n : \{w})")}] && star(pts(val(word_sub((p : \{w}), word(4))), serialise_i32(n)), (R : \{rty})(gs, ms), h)"

  let p_range = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => args == [\{i("(idx : \{w})")}, \{i("(lo : \{w})")}, \{i("(hi : \{w})")}] && word_ige(idx, lo) && word_ile(idx, hi) && (R : \{rty})(gs, ms, h)"
  let q_range = "(res : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => res == NIL && (R : \{rty})(gs, ms, h)"

  let arr_mem = (p : String, xs : String, fp : String, h : String) =>
    "star(arr(val(\{p}), \{xs}), star(pts(val(word_sub(\{p}, word(4))), serialise_i32(word(LENGTH(\{xs})))), \{fp}(gs, ms)), \{h})"
  let arr_region = (p : String, xs : String, fp : String) =>
    "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => \{arr_mem(p, xs, fp, "h")}"

  // Specialized array load rule for MoonBit's `p + (j << 2)` addressing on
  // `[len @ p-4 | arr(p, xs) | fp]`, derived directly from `st_arr_load_at`.
  let eta_region = "(gs : List[Value]) => (ms : Num) => star(arr(val(P), xs), star(pts(val(word_sub(P, word(4))), serialise_i32(word(LENGTH(xs)))), fp(gs, ms)))"
  let _ = lemma(
    "st_bsearch_arr_load",
    "∀ v : List[Value], ∀ l : List[Value], ∀ P : \{w}, ∀ xs : \{lw}, ∀ fp : \{rty}, ∀ J : \{w}, ∀ al : Num, val(P) + 4 * LENGTH(xs) < 4294967296 && val(J) < LENGTH(xs) → sl_triple(st(APPEND(v, [\{i("word_add(P, word_jshl(J, word(2)))")}]), l, \{eta_region}), [Load(T_i32, NONE, al, 0)], st(APPEND(v, [\{i("EL(val(J), xs)")}]), l, \{eta_region}))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.rewrite_tac(ths([thm("bsearch_jshl_2")])),
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List(
            [
              "(v : List[Value])",
              "(l : List[Value])",
              "(P : \{w})",
              "(xs : \{lw})",
              "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => star(pts(val(word_sub((P : \{w}), word(4))), serialise_i32(word(LENGTH((xs : \{lw}))))), (fp : \{rty})(gs, ms), h)",
              "(J : \{w})",
              "(al : Num)",
            ].map(tm),
          ),
          thm("st_arr_load_at"),
        ),
      ),
      @simp.asm_rewrite_tac(ths([@class.thm("ETA_AX")])),
    ]),
  )

  let p_search = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => args == [\{i("(p : \{w})")}, \{i("(target : \{w})")}] && 4 <= val(p) && val(p) + 4 * LENGTH((xs : \{lw})) < 4294967296 && bsearch_sorted(xs) && \{arr_mem("p", "xs", "(fp : \{rty})", "h")}"
  let q_search = "(res : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => (∃ r : \{w}, res == [\{i("r")}] && bsearch_post((xs : \{lw}), (target : \{w}), r)) && \{arr_mem("(p : \{w})", "xs", "(fp : \{rty})", "h")}"

  def(
    "bsearch_spec",
    "bsearch_spec((inst : Inst), (a : Num), (P : \{fprop}), (Q : \{fprop})) == (" +
    "(a == sfunc_ind(inst, 0) && (∃ p : \{w}, ∃ n : \{w}, ∃ R : \{rty}, P == (\{p_len}) && Q == (\{q_len}))) || " +
    "(a == sfunc_ind(inst, 1) && (∃ idx : \{w}, ∃ lo : \{w}, ∃ hi : \{w}, ∃ R : \{rty}, P == (\{p_range}) && Q == (\{q_range}))) || " +
    "(a == sfunc_ind(inst, 2) && (∃ p : \{w}, ∃ target : \{w}, ∃ xs : \{lw}, ∃ fp : \{rty}, P == (\{p_search}) && Q == (\{q_search}))))",
  )

  let len_call = lemma(
    "bsearch_len_call",
    "∀ inst : Inst, ∀ p : \{w}, ∀ n : \{w}, ∀ R : \{rty}, bsearch_spec(inst, sfunc_ind(inst, 0), \{p_len}, \{q_len})",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(ths([thm("bsearch_spec")])),
      @tactics.disj1_tac,
      @tactics.exists_tac(tm("(p : \{w})")),
      @tactics.exists_tac(tm("(n : \{w})")),
      @tactics.exists_tac(tm("(R : \{rty})")),
      @simp.rewrite_tac(ths([])),
    ]),
  )

  let range_call = lemma(
    "bsearch_range_call",
    "∀ inst : Inst, ∀ idx : \{w}, ∀ lo : \{w}, ∀ hi : \{w}, ∀ R : \{rty}, bsearch_spec(inst, sfunc_ind(inst, 1), \{p_range}, \{q_range})",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(ths([thm("bsearch_spec")])),
      @tactics.disj2_tac,
      @tactics.disj1_tac,
      @tactics.exists_tac(tm("(idx : \{w})")),
      @tactics.exists_tac(tm("(lo : \{w})")),
      @tactics.exists_tac(tm("(hi : \{w})")),
      @tactics.exists_tac(tm("(R : \{rty})")),
      @simp.rewrite_tac(ths([])),
    ]),
  )

  let search_call = lemma(
    "bsearch_search_call",
    "∀ inst : Inst, ∀ p : \{w}, ∀ target : \{w}, ∀ xs : \{lw}, ∀ fp : \{rty}, bsearch_spec(inst, sfunc_ind(inst, 2), \{p_search}, \{q_search})",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(ths([thm("bsearch_spec")])),
      @tactics.disj2_tac,
      @tactics.disj2_tac,
      @tactics.exists_tac(tm("(p : \{w})")),
      @tactics.exists_tac(tm("(target : \{w})")),
      @tactics.exists_tac(tm("(xs : \{lw})")),
      @tactics.exists_tac(tm("(fp : \{rty})")),
      @simp.rewrite_tac(ths([])),
    ]),
  )

  // 1. Verify func 0: array_length(p) = load32(p - 4)
  let pb0 = body_pre("(\{p_len})", "args", "NIL")
  let qb0 = body_post("(\{q_len})")
  let len_body = sym_prove(
    "bsearch_array_length_body",
    "∀ fs : List[Cl], ∀ tabs : List[(Tab_t, List[V_ref])], ∀ inst : Inst, ∀ p : \{w}, ∀ n : \{w}, ∀ R : \{rty}, ∀ args : List[Value], sl_triple_g(bsearch_spec(inst), fs, tabs, inst, \{qb0}, \{pb0}, \{len_code}, \{qb0}, [\{qb0}])",
    [],
    [],
    rules=["st_const", "st_binop", "st_local_get", "st_cell_load"],
    kind="lemma",
  )

  // 2. Verify func 1: check_range(idx, lo, hi)
  // Both `else { unreachable }` branches are closed automatically by `sym_prove`'s
  // `contra_tac` from `word_ige(idx, lo) && word_ile(idx, hi)`.
  let pb1 = body_pre("(\{p_range})", "args", "NIL")
  let qb1 = body_post("(\{q_range})")
  let range_body = sym_prove(
    "bsearch_check_range_body",
    "∀ fs : List[Cl], ∀ tabs : List[(Tab_t, List[V_ref])], ∀ inst : Inst, ∀ idx : \{w}, ∀ lo : \{w}, ∀ hi : \{w}, ∀ R : \{rty}, ∀ args : List[Value], sl_triple_g(bsearch_spec(inst), fs, tabs, inst, \{qb1}, \{pb1}, \{range_code}, \{qb1}, [\{qb1}])",
    [],
    [],
    rules=["st_local_get", "st_relop"],
    kind="lemma",
  )

  // 3. Verify func 2: binary_search(p, target)
  let zeros13 = "[" + Array::make(13, z).join(", ") + "]"
  let pb2 = body_pre("(\{p_search})", "args", zeros13)
  let qb2 = body_post("(\{q_search})")

  // Loop invariant: locals 0 (p), 1 (target), 13 (lo), 14 (hi) are constrained;
  // scratch locals 2..12 are abstracted by a single function `s : (Num) -> Value`
  // so compiler scratch slots do not cause deep nested existentials.
  let scratch_slots = locals_with_scratch(15, {
    0: i("p"),
    1: i("target"),
    13: i("lo"),
    14: i("hi"),
  })
  let scratch_slots1 = locals_with_scratch(
    15,
    { 0: i("p"), 1: i("target"), 13: i("lo1"), 14: i("hi1") },
    scratch_var="s1",
  )
  let range_absent =
    "(∀ j : Num, j < val(lo) → !(EL(j, xs) == target)) && (∀ j : Num, val(hi) <= j && j < LENGTH(xs) → !(EL(j, xs) == target))"
  let inv =
    "(lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "∃ lo : \{w}, ∃ hi : \{w}, ∃ s : (Num) -> Value, " +
    "lc == \{scratch_slots} && " +
    "val(lo) <= val(hi) && val(hi) <= LENGTH((xs : \{lw})) && " +
    "\{range_absent} && " +
    "\{arr_mem("(p : \{w})", "xs", "(fp : \{rty})", "h")}"

  // After the loop exits normally (because lo < hi was false): lo == hi, so target is absent.
  let after_loop =
    "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "∃ lc_end : List[Value], vs == NIL && lc == lc_end && " +
    "(∀ j : Num, j < LENGTH((xs : \{lw})) → !(EL(j, xs) == (target : \{w}))) && " +
    "\{arr_mem("(p : \{w})", "xs", "(fp : \{rty})", "h")}"

  // After the inner `if (v == target) { return mid } else { update lo/hi }` before `br 1`:
  // the loop invariant holds again.
  let after_eq_if =
    "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "vs == NIL && (" +
    "∃ lo1 : \{w}, ∃ hi1 : \{w}, ∃ s1 : (Num) -> Value, " +
    "lc == \{scratch_slots1} && " +
    "val(lo1) <= val(hi1) && val(hi1) <= LENGTH((xs : \{lw})) && " +
    "(∀ j : Num, j < val(lo1) → !(EL(j, xs) == (target : \{w}))) && " +
    "(∀ j : Num, val(hi1) <= j && j < LENGTH(xs) → !(EL(j, xs) == target)) && " +
    "\{arr_mem("(p : \{w})", "xs", "(fp : \{rty})", "h")})"

  let r_arr_fp = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => star(arr(val((p : \{w})), (xs : \{lw})), (fp : \{rty})(gs, ms), h)"
  let r_full = arr_region("(p : \{w})", "(xs : \{lw})", "(fp : \{rty})")
  let mid_expr = "word_add((lo : \{w}), word_jshr(word_sub((hi : \{w}), lo), word(1)))"
  let len_w = "word(LENGTH((xs : \{lw})))"

  let star_rearrange = seq([
    @tactics.repeat_tac(@tactics.strip_tac),
    @simp.once_rewrite_tac(ths([thm("star_left_comm")])),
    @simp.asm_rewrite_tac(ths([])),
  ])

  let length_lt_half = have(
    "LENGTH((xs : \{lw})) < 2147483648",
    @int.asm_arith_tac,
  )
  let val_len_eq = have(
    "val((word(LENGTH((xs : \{lw}))) : \{w})) == LENGTH(xs)",
    seq([
      @simp.rewrite_tac(ths([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.match_mp_tac(@arith.thm("MOD_LT")),
      @int.asm_arith_tac,
    ]),
  )
  let mid_facts = seq([
    have("val((lo : \{w})) < 2147483648 && val((hi : \{w})) < 2147483648", @int.asm_arith_tac),
    have(
      "val((lo : \{w})) < val((hi : \{w}))",
      seq([
        @tactics.mp_tac(@bool.ispecl(@list.List([tm("(lo : \{w})"), tm("(hi : \{w})")]), thm("bsearch_word_ilt_nonneg"))),
        @simp.asm_rewrite_tac(ths([])),
      ]),
    ),
    have(
      "val(\{mid_expr}) == val((lo : \{w})) + DIV(val((hi : \{w})) - val(lo), 2) && val(lo) <= val(\{mid_expr}) && val(\{mid_expr}) < val(hi)",
      seq([
        @tactics.match_mp_tac(thm("bsearch_mid_bounds")),
        @int.asm_arith_tac,
      ]),
    ),
  ])

  let search_body = sym_prove(
    "bsearch_body",
    "∀ fs : List[Cl], ∀ tabs : List[(Tab_t, List[V_ref])], ∀ inst : Inst, ∀ p : \{w}, ∀ target : \{w}, ∀ xs : \{lw}, ∀ fp : \{rty}, ∀ args : List[Value], sl_triple_g(bsearch_spec(inst), fs, tabs, inst, \{qb2}, \{pb2}, \{search_code}, \{qb2}, [\{qb2}])",
    [inv],
    [
      // VC 1: pre-loop `call 0` (array_length) heap rearrangement
      star_rearrange,
      // VC 2: loop entry invariant (lo = 0, hi = word(LENGTH(xs)) already unwound)
      seq([
        @tactics.exists_tac(tm("(k : Num) => \{z}")),
        @tactics.conv_tac(@equal.top_depth_conv(@equal.beta_conv)),
        val_len_eq,
        @simp.asm_rewrite_tac(ths([@words.thm("VAL_WORD_0")])),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            solve(@int.asm_arith_tac),
            solve(seq([@tactics.repeat_tac(@tactics.strip_tac), @int.asm_arith_tac])),
            solve(star_rearrange),
          ]),
        ),
      ]),
      // VC 3: in-loop `call 0` (array_length) heap rearrangement
      star_rearrange,
      // VC 4: in-loop `call 1` (check_range(mid, 0, len - 1)) precondition
      seq([
        length_lt_half,
        val_len_eq,
        mid_facts,
        have(
          "val(word_sub((\{len_w} : \{w}), word(1))) == LENGTH((xs : \{lw})) - 1",
          seq([
            @simp.rewrite_tac(ths([@words.thm("VAL_WORD_SUB_CASES"), @words.thm("VAL_WORD_1")])),
            @simp.asm_rewrite_tac(ths([])),
            have("1 <= LENGTH((xs : \{lw}))", @int.asm_arith_tac),
            @simp.asm_rewrite_tac(ths([])),
          ]),
        ),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            seq([
              have(
                "word_ige(\{mid_expr}, word(0)) == (val((word(0) : \{w})) <= val(\{mid_expr}))",
                seq([
                  @tactics.match_mp_tac(thm("bsearch_word_ige_nonneg")),
                  @simp.rewrite_tac(ths([@words.thm("VAL_WORD_0")])),
                  @int.asm_arith_tac,
                ]),
              ),
              @simp.asm_rewrite_tac(ths([@words.thm("VAL_WORD_0")])),
              @int.asm_arith_tac,
            ]),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                seq([
                  have(
                    "word_ile(\{mid_expr}, word_sub((\{len_w} : \{w}), word(1))) == (val(\{mid_expr}) <= val(word_sub((\{len_w} : \{w}), word(1))))",
                    seq([
                      @tactics.match_mp_tac(thm("bsearch_word_ile_nonneg")),
                      @int.asm_arith_tac,
                    ]),
                  ),
                  @simp.asm_rewrite_tac(ths([])),
                  @int.asm_arith_tac,
                ]),
                star_rearrange,
              ]),
            ),
          ]),
        ),
      ]),
      // VC 5: in-loop `i32.load` array bounds side condition
      seq([
        length_lt_half,
        mid_facts,
        @int.asm_arith_tac,
      ]),
      // VC 6: `if (v == target) { return mid }` return postcondition
      seq([
        length_lt_half,
        mid_facts,
        @tactics.exists_tac(tm("(NIL : List[Value])")),
        @tactics.exists_tac(tm("[\{i(mid_expr)}]")),
        @simp.rewrite_tac(ths([@lists.thm("APPEND")])),
        @tactics.exists_tac(tm(mid_expr)),
        @simp.rewrite_tac(ths([thm("bsearch_post")])),
        @tactics.disj2_tac,
        @simp.asm_rewrite_tac(ths([])),
        @int.asm_arith_tac,
      ]),
      // VC 7: `v < target` -> lo := mid + 1 preserves after_eq_if
      seq([
        length_lt_half,
        mid_facts,
        @tactics.exists_tac(
          tm(
            scratch_fn(2, [
              i(mid_expr),
              i("EL(val(\{mid_expr}), (xs : \{lw}))"),
              i("(lo : \{w})"),
              i("(hi : \{w})"),
              i("(lo : \{w})"),
              i("word_jshr(word_sub((hi : \{w}), (lo : \{w})), word(1))"),
              i("word_sub((hi : \{w}), (lo : \{w}))"),
              i("(hi : \{w})"),
              i("(lo : \{w})"),
              i("(p : \{w})"),
              i(mid_expr),
            ]),
          ),
        ),
        @tactics.conv_tac(@equal.top_depth_conv(@equal.beta_conv)),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @simp.rewrite_tac(ths([])),
        have(
          "val(word_add(\{mid_expr}, word(1))) == val(\{mid_expr}) + 1",
          seq([
            @tactics.mp_tac(
              @bool.ispecl(
                @list.List([tm(mid_expr), tm("(word(1) : \{w})")]),
                @words.thm("VAL_WORD_ADD"),
              ),
            ),
            @simp.rewrite_tac(ths([@words.thm("VAL_WORD_1"), @words.thm("DIMINDEX_32")])),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.disch_then(th => @simp.rewrite_tac(ths([th]))),
            @tactics.match_mp_tac(@arith.thm("MOD_LT")),
            @int.asm_arith_tac,
          ]),
        ),
        @tactics.pop_assum(th => @simp.rewrite_tac(ths([th]))),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            @int.asm_arith_tac,
            seq([
              @tactics.match_mp_tac(thm("bsearch_narrow_right")),
              @simp.asm_rewrite_tac(ths([])),
              @int.asm_arith_tac,
            ]),
          ]),
        ),
      ]),
      // VC 8: `v > target` -> hi := mid preserves after_eq_if
      seq([
        length_lt_half,
        mid_facts,
        @tactics.exists_tac(
          tm(
            scratch_fn(2, [
              i(mid_expr),
              i("EL(val(\{mid_expr}), (xs : \{lw}))"),
              i("(lo : \{w})"),
              i("(hi : \{w})"),
              i("(lo : \{w})"),
              i("word_jshr(word_sub((hi : \{w}), (lo : \{w})), word(1))"),
              i("word_sub((hi : \{w}), (lo : \{w}))"),
              i("(hi : \{w})"),
              i("(lo : \{w})"),
              i("(p : \{w})"),
              i(mid_expr),
            ]),
          ),
        ),
        @tactics.conv_tac(@equal.top_depth_conv(@equal.beta_conv)),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @simp.rewrite_tac(ths([])),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            @int.asm_arith_tac,
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                @int.asm_arith_tac,
                seq([
                  @tactics.match_mp_tac(thm("bsearch_narrow_left")),
                  @simp.asm_rewrite_tac(ths([])),
                  @int.asm_arith_tac,
                ]),
              ]),
            ),
          ]),
        ),
      ]),
      // VC 9: `br 1` back to loop header from after_eq_if
      seq([
        @tactics.exists_tac(tm("(s1 : (Num) -> Value)")),
        @simp.rewrite_tac(ths([])),
      ]),
      // VC 10: loop exit (`!(lo <_s hi)`) implies after_loop (target absent everywhere)
      seq([
        length_lt_half,
        have(
          "val((lo : \{w})) == val((hi : \{w}))",
          seq([
            @tactics.mp_tac(@bool.ispecl(@list.List([tm("(lo : \{w})"), tm("(hi : \{w})")]), thm("bsearch_word_ilt_nonneg"))),
            have("val((lo : \{w})) < 2147483648 && val((hi : \{w})) < 2147483648", @int.asm_arith_tac),
            @simp.asm_rewrite_tac(ths([])),
            @int.asm_arith_tac,
          ]),
        ),
        @simp.asm_rewrite_tac(ths([])),
        @tactics.repeat_tac(@tactics.strip_tac),
        @tactics.thenl(
          @class.asm_cases_tac(tm("(j : Num) < val((lo : \{w}))")),
          @list.List([
            @meson.asm_meson_tac(ths([])),
            seq([
              have("val((hi : \{w})) <= (j : Num)", @int.asm_arith_tac),
              @meson.asm_meson_tac(ths([])),
            ]),
          ]),
        ),
      ]),
      // VC 11: post-loop `i32.const 4294967295` meets qb2
      seq([
        @simp.rewrite_tac(ths([thm("bsearch_post")])),
        @tactics.disj1_tac,
        @simp.asm_rewrite_tac(ths([])),
      ]),
    ],
    afters=[after_loop, after_eq_if],
    specs=[len_call, range_call],
    calls=[
      (0, ["(inst : Inst)", "(p : \{w})", "(\{len_w} : \{w})", r_arr_fp]),
      (0, ["(inst : Inst)", "(p : \{w})", "(\{len_w} : \{w})", r_arr_fp]),
      (1, ["(inst : Inst)", mid_expr, "(word(0) : \{w})", "word_sub((\{len_w} : \{w}), word(1))", r_full]),
    ],
    rules=[
      "st_const", "st_binop", "st_relop", "st_local_get", "st_local_set", "st_local_tee",
      "st_bsearch_arr_load",
    ],
    rws=[thm("bsearch_jshl_2")],
    kind="lemma",
  )

  // 4. Combine all 3 verified function bodies via sl_funs_g
  let tf0 = "Tf([\{i32}], [\{i32}])"
  let tf1 = "Tf([\{i32}, \{i32}, \{i32}], (NIL : List[Valtype]))"
  let tf2 = "Tf([\{i32}, \{i32}], [\{i32}])"
  let locals13_tys = "[" + Array::make(13, i32).join(", ") + "]"
  let natives =
    "EL(sfunc_ind(inst, 0), fs) == Func_native(inst, \{tf0}, (NIL : List[Valtype]), \{len_code}) && " +
    "EL(sfunc_ind(inst, 1), fs) == Func_native(inst, \{tf1}, (NIL : List[Valtype]), \{range_code}) && " +
    "EL(sfunc_ind(inst, 2), fs) == Func_native(inst, \{tf2}, \{locals13_tys}, \{search_code})"

  let zeros_rws = [
    @wasm.thm("n_zeros"),
    @lists.thm("MAP"),
    @wasm.thm("bitzero"),
    @wasm.thm("bitzero_num"),
    @wasm.thm("those"),
    @wasm.thm("map_option"),
  ]
  let witnesses = (t1 : String, t2 : String, ts : String, code : String, zs : String) =>
    seq([t1, t2, ts, code, zs].map(t => @tactics.exists_tac(tm(t))))
  let parts = (body : @kernel.Thm, vars : Array[String]) =>
    seq([
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(@tactics.first_assum(th => @tactics.accept_tac(th))),
          solve(
            seq([
              @tactics.x_gen_tac(tm("(args : List[Value])")),
              @tactics.accept_tac(
                @bool.ispecl(
                  @list.List(
                    (["(fs : List[Cl])", "(tabs : List[(Tab_t, List[V_ref])])", "(inst : Inst)"] + vars + ["(args : List[Value])"]).map(tm),
                  ),
                  body,
                ),
              ),
            ]),
          ),
          solve(
            seq([
              @simp.rewrite_tac(ths(zeros_rws)),
              @tactics.repeat_tac(
                seq([
                  @tactics.conv_tac(@equal.changed_conv(@equal.top_depth_conv(x => @ind_types.match_conv(x)))),
                  @simp.rewrite_tac(ths(zeros_rws)),
                ]),
              ),
            ]),
          ),
          solve(
            seq([
              @tactics.repeat_tac(@tactics.gen_tac),
              @simp.rewrite_tac(ths([])),
              @tactics.repeat_tac(@tactics.strip_tac),
              @simp.asm_rewrite_tac(ths([@lists.thm("LENGTH")])),
            ]),
          ),
        ]),
      ),
    ])

  let specs_th = lemma(
    "bsearch_module_specs",
    "∀ fs : List[Cl], ∀ tabs : List[(Tab_t, List[V_ref])], ∀ inst : Inst, \{natives} → (∀ n : Num, specs_ok(n, bsearch_spec(inst), fs, tabs, inst))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.match_mp_tac(thm("sl_funs_g")),
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(ths([thm("bsearch_spec")])),
      @tactics.thenl(
        @tactics.repeat_tac(@tactics.strip_tac),
        @list.List([
          seq([
            subst_vars(),
            witnesses("[\{i32}]", "[\{i32}]", "(NIL : List[Valtype])", len_code, "(NIL : List[Value])"),
            parts(len_body, ["(p : \{w})", "(n : \{w})", "(R : \{rty})"]),
          ]),
          seq([
            subst_vars(),
            witnesses("[\{i32}, \{i32}, \{i32}]", "(NIL : List[Valtype])", "(NIL : List[Valtype])", range_code, "(NIL : List[Value])"),
            parts(range_body, ["(idx : \{w})", "(lo : \{w})", "(hi : \{w})", "(R : \{rty})"]),
          ]),
          seq([
            subst_vars(),
            witnesses("[\{i32}, \{i32}]", "[\{i32}]", locals13_tys, search_code, zeros13),
            parts(search_body, ["(p : \{w})", "(target : \{w})", "(xs : \{lw})", "(fp : \{rty})"]),
          ]),
        ]),
      ),
    ]),
  )

  // 5. Module triple for calling exported `binary_search` (`call 2`)
  let pre_m = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => vs == APPEND(vs0, [\{i("p")}, \{i("target")}]) && lc == lc0 && \{arr_mem("p", "xs", "fp", "h")}"
  let post_m = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => (∃ r : \{w}, vs == APPEND(vs0, [\{i("r")}]) && bsearch_post(xs, target, r)) && lc == lc0 && \{arr_mem("p", "xs", "fp", "h")}"

  let simple = seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @simp.rewrite_tac(ths([])),
    @tactics.repeat_tac(@tactics.strip_tac),
    subst_vars(),
    @tactics.try_tac(@tactics.exists_tac(tm("[\{i("(p : \{w})")}, \{i("(target : \{w})")}]"))),
    @tactics.try_tac(@tactics.exists_tac(tm("(r : \{w})"))),
    @simp.asm_rewrite_tac(ths([])),
  ])
  let call_th = @tactics.prove(
    tm(
      "∀ fs : List[Cl], ∀ tabs : List[(Tab_t, List[V_ref])], ∀ inst : Inst, ∀ p : \{w}, ∀ target : \{w}, ∀ xs : \{lw}, ∀ fp : \{rty}, ∀ vs0 : List[Value], ∀ lc0 : List[Value], \{natives} && 4 <= val(p) && val(p) + 4 * LENGTH(xs) < 4294967296 && bsearch_sorted(xs) → sl_triple_m(fs, tabs, inst, \{pre_m}, [Call(2)], \{post_m}, NIL)",
    ),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.match_mp_tac(thm("sl_triple_m_of_g")),
      @tactics.exists_tac(tm("bsearch_spec((inst : Inst))")),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([@tactics.match_mp_tac(specs_th), @simp.asm_rewrite_tac(ths([]))]),
          seq([
            @tactics.match_mp_tac(thm("sl_conseq_g")),
            @tactics.exists_tac(tm(call_pre("(\{p_search})", "vs0", "lc0"))),
            @tactics.exists_tac(tm(call_post("(\{q_search})", "vs0", "lc0"))),
            @tactics.exists_tac(tm("(NIL : List[\{sassn}])")),
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first(
              @list.List([
                solve(seq([@tactics.match_mp_tac(thm("sl_call_g")), @tactics.match_accept_tac(search_call)])),
                solve(simple),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )
  record("bsearch_call", call_th, kind="example")

  // 6. Closed adequacy theorem over `reduce_trans`, with no separation-logic assertions.
  prove_bsearch_closed(call_th, natives)
}

///|
/// `bsearch_closed`: closed run-level theorem about the compiled MoonBit
/// `binary_search` export (`call 2`). States directly on Wasm memory bytes
/// `before ++ serialise_i32(word(LENGTH(xs))) ++ words_bytes(xs) ++ after`
/// that every reachable state either can take another step or terminates with
/// `r` on the stack satisfying `bsearch_post(xs, target, r)` and the entire
/// memory, globals, functions, tables, and caller locals preserved.
fn prove_bsearch_closed(call_th : @kernel.Thm, natives : String) -> Unit raise {
  let w = w32
  let lw = "List[\{w}]"
  let bytes = "List[\{w8}]"
  let i = (x : String) => "V_num(ConstInt32(\{x}))"
  let m0 = "EL((j : Num), s_mems((s : Wstore)))"
  let mem_ty = "(Limit_t, List[\{w8}])"
  let rest = "star(pts(0, (before : \{bytes})), pts(val((p : \{w})) + 4 * LENGTH((xs : \{lw})), (after : \{bytes})))"
  let fp = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => gs == gvals((s : Wstore), (f : Wframe)) && ms == mem_length(\{m0}) && \{rest}(h)"

  let triple = @bool.ispecl(
    @list.List(
      [
        "(fs : List[Cl])",
        "s_tabs((s : Wstore))",
        "(inst : Inst)",
        "(p : \{w})",
        "(target : \{w})",
        "(xs : \{lw})",
        fp,
        "(vs0 : List[Value])",
        "f_locs((f : Wframe))",
      ].map(tm),
    ),
    call_th,
  )
  let triple = @equal.conv_rule(@equal.try_conv(@equal.redepth_conv(@equal.beta_conv)), triple)
  let args = @basics.strip_comb(@basics.dest_imp(@kernel.concl(triple)).1).1.to_array()
  let stack = "APPEND((vs0 : List[Value]), [\{i("(p : \{w})")}, \{i("(target : \{w})")}])"
  let adequate = @equal.conv_rule(
    @equal.try_conv(@equal.redepth_conv(@equal.beta_conv)),
    @bool.ispecl(
      @list.List(
        [
          tm("(fs : List[Cl])"),
          tm("s_tabs((s : Wstore))"),
          tm("(inst : Inst)"),
          args[3],
          tm("[Call(2)]"),
          args[5],
          tm("(j : Num)"),
          tm("(s : Wstore)"),
          tm("(f : Wframe)"),
          tm(stack),
          tm("(s2 : Wstore)"),
          tm("(f2 : Wframe)"),
          tm("(es2 : List[Einstr])"),
        ],
      ),
      thm("sl_triple_m_adequate_whole"),
    ),
  )

  let all_words = "CONS(word(LENGTH((xs : \{lw}))), xs)"
  let layout = "APPEND((before : \{bytes}), APPEND(serialise_i32(word(LENGTH((xs : \{lw})))), APPEND(words_bytes(xs), (after : \{bytes}))))"

  let mem_layout = lemma(
    "bsearch_mem_layout",
    "∀ p : \{w}, ∀ xs : \{lw}, ∀ before : \{bytes}, ∀ after : \{bytes}, ∀ m : \{mem_ty}, 4 <= val(p) && LENGTH(before) + 4 == val(p) → (star(arr(val(p), xs), star(pts(val(word_sub(p, word(4))), serialise_i32(word(LENGTH(xs)))), \{rest}), heap_of(m)) == (SND(m) == \{layout}))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      have(
        "val(word_sub((p : \{w}), word(4))) == val(p) - 4",
        seq([
          @simp.rewrite_tac(ths([@words.thm("VAL_WORD_SUB_CASES"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")])),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          @simp.asm_rewrite_tac(ths([])),
        ]),
      ),
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List(
            [
              "val(word_sub((p : \{w}), word(4)))",
              "LENGTH(\{all_words})",
              "(before : \{bytes})",
              all_words,
              "(after : \{bytes})",
              "(m : \{mem_ty})",
            ].map(tm),
          ),
          thm("arr_in_mem"),
        ),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([@simp.rewrite_tac(ths([])), @int.asm_arith_tac]),
          seq([
            @simp.rewrite_tac(ths([thm("arr_cons"), thm("star_assoc"), thm("words_bytes"), @lists.thm("APPEND_ASSOC"), @lists.thm("LENGTH")])),
            have("(val((p : \{w})) - 4) + 4 == val(p)", @int.asm_arith_tac),
            have("(val((p : \{w})) - 4) + 4 * SUC(LENGTH((xs : \{lw}))) == val(p) + 4 * LENGTH(xs)", @int.asm_arith_tac),
            @simp.asm_rewrite_tac(ths([])),
            @tactics.disch_then(th => seq([
              @tactics.conv_tac(@equal.land_conv(@simp.once_rewrite_conv(ths([thm("star_left_comm")])))),
              @tactics.accept_tac(th),
            ])),
          ]),
        ]),
      ),
    ]),
  )

  let _ = lemma(
    "bsearch_closed",
    "∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num, ∀ p : \{w}, ∀ target : \{w}, ∀ xs : \{lw}, ∀ before : \{bytes}, ∀ after : \{bytes}, ∀ vs0 : List[Value], ∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr], \{natives} && s_funcs(s) == fs && f_inst(f) == inst && smem_ind(inst) == SOME(j) && j < LENGTH(s_mems(s)) && globs_ok(s, f) && 4 <= val(p) && val(p) + 4 * LENGTH(xs) < 4294967296 && bsearch_sorted(xs) && SND(EL(j, s_mems(s))) == \{layout} && LENGTH(before) + 4 == val(p) && reduce_trans((s, f, APPEND(MAP(v_to_e, \{stack}), [Basic(Call(2))])), (s2, f2, es2)) → (∃ r : \{w}, bsearch_post(xs, target, r) && es2 == MAP(v_to_e, APPEND(vs0, [\{i("r")}])) && s_funcs(s2) == fs && s_tabs(s2) == s_tabs(s) && f_inst(f2) == inst && f_locs(f2) == f_locs(f) && gvals(s2, f2) == gvals(s, f) && SND(EL(j, s_mems(s2))) == \{layout}) || (∃ s3 : Wstore, ∃ f3 : Wframe, ∃ es3 : List[Einstr], reduce(s2, f2, es2, s3, f3, es3))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      have(
        "∀ m : \{mem_ty}, star(arr(val((p : \{w})), (xs : \{lw})), star(pts(val(word_sub(p, word(4))), serialise_i32(word(LENGTH(xs)))), \{rest}), heap_of(m)) == (SND(m) == \{layout})",
        seq([
          @tactics.gen_tac,
          @tactics.match_mp_tac(mem_layout),
          @simp.asm_rewrite_tac(ths([])),
        ]),
      ),
      @tactics.mp_tac(triple),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@simp.asm_rewrite_tac(ths([])), @tactics.disch_tac]),
      ),
      @tactics.mp_tac(adequate),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first(
              @list.List([
                solve(@simp.asm_rewrite_tac(ths([@lists.thm("MAP")]))),
                solve(
                  seq([
                    @simp.rewrite_tac(ths([@equal.gsym(thm("star_assoc")), thm("star_pure_r"), @class.thm("ETA_AX")])),
                    @simp.asm_rewrite_tac(ths([thm("star_assoc")])),
                  ]),
                ),
              ]),
            ),
          ]),
          @tactics.thenl(
            @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
            @list.List([
              seq([
                @tactics.rule_assum_tac(
                  @simp.rewrite_rule(ths([@equal.gsym(thm("star_assoc")), thm("star_pure_r"), @class.thm("ETA_AX")])),
                ),
                @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("star_assoc")]))),
                @tactics.repeat_tac(
                  @tactics.first_x_assum(th =>
                    if @basics.is_conj(@kernel.concl(th)) {
                      @tactics.strip_assume_tac(th)
                    } else {
                      @tactics.no_tac
                    }
                  ),
                ),
                @tactics.disj1_tac,
                @tactics.exists_tac(tm("(r : \{w})")),
                @simp.asm_rewrite_tac(ths([])),
                @tactics.mp_tac(
                  @bool.ispecl(
                    @list.List(
                      [
                        "(p : \{w})",
                        "(xs : \{lw})",
                        "(before : \{bytes})",
                        "(after : \{bytes})",
                        "EL((j : Num), s_mems((s2 : Wstore)))",
                      ].map(tm),
                    ),
                    mem_layout,
                  ),
                ),
                @simp.asm_rewrite_tac(ths([])),
              ]),
              seq([
                @tactics.disj2_tac,
                @tactics.exists_tac(tm("(s3 : Wstore)")),
                @tactics.exists_tac(tm("(f3 : Wframe)")),
                @tactics.exists_tac(tm("(es3 : List[Einstr])")),
                @tactics.first_assum(th => @tactics.accept_tac(th)),
              ]),
            ]),
          ),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

///|
fn build_bsearch_theory() -> Unit raise {
  section("Specification and signed-word arithmetic (bsearch_proof_test.mbt)")
  prove_bsearch_spec()
  section("Compiled MoonBit binary_search module and closed theorem (bsearch_proof_test.mbt)")
  prove_bsearch_module()
}

///|
test "bsearch proofs are closed, axiom-clean, and preserve core logic listing" {
  @logic.load()
  let core = @logic.listing_json()
  let ext = bsearch_extension()
  @testkit.check_axioms()
  assert_eq(@logic.listing_json(), core)
  assert_eq(bsearch_export_name, "binary_search")
  assert_eq(bsearch_export_index, 2)
  assert_eq(bsearch_func_indices, [0, 1, 2])
  assert_eq(bsearch_memory_min, 1)
  assert_true(bsearch_memory_max is None)
  assert_eq(bsearch_data_0_offset, 10000)
  assert_eq(bsearch_data_0_bytes.length(), 24)
  assert_eq(bsearch_func_0_params, ["i32"])
  assert_eq(bsearch_func_0_results, ["i32"])
  assert_eq(bsearch_func_0_locals.length(), 0)
  assert_eq(bsearch_func_1_params, ["i32", "i32", "i32"])
  assert_eq(bsearch_func_1_results.length(), 0)
  assert_eq(bsearch_func_1_locals.length(), 0)
  assert_eq(bsearch_func_2_params, ["i32", "i32"])
  assert_eq(bsearch_func_2_results, ["i32"])
  assert_eq(bsearch_func_2_locals.length(), 13)
  for name in ext.names() {
    assert_true(@kernel.hyp(@logic.thm(name)).is_empty(), msg=name)
  }
}

///|
/// Non-vacuity check: execute the actual compiled 3-function Wasm module in the
/// HOL Light kernel evaluator (`@wasm.run`) on concrete memories (both found
/// and not-found) and verify every hypothesis of `bsearch_closed` is jointly
/// satisfiable.
test "bsearch_closed non-vacuity on concrete hit and miss runs" {
  let _ = bsearch_extension()
  @testkit.check_axioms()
  let i32 = "T_num(T_i32)"
  let inst = "Inst(NIL, [0, 1, 2], NIL, [0], NIL, NIL, NIL)"
  let locals13 = "[" + Array::make(13, i32).join(", ") + "]"
  let body0 = @term_syntax.print_term(@wasm.code_of_wat(bsearch_func_0_wat))
  let body1 = @term_syntax.print_term(@wasm.code_of_wat(bsearch_func_1_wat))
  let body2 = @term_syntax.print_term(@wasm.code_of_wat(bsearch_func_2_wat))
  let fs = "[" +
    "Func_native(\{inst}, Tf([\{i32}], [\{i32}]), NIL, \{body0}), " +
    "Func_native(\{inst}, Tf([\{i32}, \{i32}, \{i32}], NIL), NIL, \{body1}), " +
    "Func_native(\{inst}, Tf([\{i32}, \{i32}], [\{i32}]), \{locals13}, \{body2})]"

  // Memory layout: 4-byte padding (before) + length header (3) at addr 4 +
  // elements [10, 20, 30] at addr 8..20 + 2-byte suffix (after).
  let byte = (n : Int) => "(word(\{n}) : Word[8])"
  let before = "[\{byte(0xAA)}, \{byte(0xBB)}, \{byte(0xCC)}, \{byte(0xDD)}]"
  let after = "[\{byte(0xEE)}, \{byte(0xFF)}]"
  let xs = "[(word(10) : Word[32]), (word(20) : Word[32]), (word(30) : Word[32])]"
  let mem_bytes = "[" +
    [
      0xAA, 0xBB, 0xCC, 0xDD,
      3, 0, 0, 0,
      10, 0, 0, 0,
      20, 0, 0, 0,
      30, 0, 0, 0,
      0xEE, 0xFF,
    ]
    .map(byte)
    .join(", ") +
    "]"
  let store = "Wstore(\{fs}, NIL, [(Limit_t(0, NONE), \{mem_bytes})], NIL, NIL, NIL)"
  let frame = "Wframe([V_num(ConstInt32(word(77)))], \{inst})"
  let conv = @wasm.compute_conv(
    [
      thm("words_bytes"),
      thm("globs_ok"),
      thm("gvals"),
      @bool.conjunct1(@arith.thm("LT")),
    ] +
    @logic.program_defs(),
  )
  let sorted_th = @tactics.prove(
    tm("bsearch_sorted(\{xs})"),
    seq([
      @simp.rewrite_tac(ths([thm("bsearch_sorted"), @lists.thm("LENGTH")])),
      @tactics.repeat_tac(@tactics.strip_tac),
      have("(i : Num) == 0 || i == 1", @int.asm_arith_tac),
      have("(j : Num) == 1 || j == 2", @int.asm_arith_tac),
      @tactics.undisch_tac(tm("(i : Num) == 0 || i == 1")),
      @tactics.undisch_tac(tm("(j : Num) == 1 || j == 2")),
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.first(
        @list.List([
          solve(@int.asm_arith_tac),
          solve(
            seq([
              subst_vars(),
              @simp.rewrite_tac(
                ths([
                  @int.arith_rule(tm("1 == SUC(0)")),
                  @int.arith_rule(tm("2 == SUC(SUC(0))")),
                  @lists.thm("EL"),
                  @lists.thm("HD"),
                  @lists.thm("TL"),
                ]),
              ),
              @simp.rewrite_tac(
                ths([
                  @words.thm("WORD_ULE"),
                  @words.thm("VAL_WORD"),
                  @words.thm("DIMINDEX_32"),
                ]),
              ),
              @tactics.conv_tac(@calc_num.num_reduce_conv),
              @simp.rewrite_tac(ths([])),
            ]),
          ),
        ]),
      ),
    ]),
  )

  for tc in [(20, "1"), (25, "4294967295")] {
    let (target_n, expected_r) = tc
    let start_cfg = tm(
      "(\{store}, \{frame}, [Basic(EConstNum(ConstInt32(word(8)))), Basic(EConstNum(ConstInt32(word(\{target_n})))), Basic(Call(2))])",
    )
    let run = @wasm.run(start_cfg)
    assert_true(@kernel.hyp(run).is_empty())
    let end_cfg = @kernel.rand(@kernel.concl(run))
    let expected_end = tm(
      "(\{store}, \{frame}, [Basic(EConstNum(ConstInt32(word(\{expected_r}))))])",
    )
    assert_true(
      @basics.aconv(end_cfg, expected_end),
      msg="target=\{target_n}: got " + @term_syntax.print_term(end_cfg),
    )

    // Instantiate `bsearch_closed` on this exact concrete run and discharge
    // every single hypothesis in the HOL Light kernel.
    let inst_closed = @bool.ispecl(
      @list.List(
        [
          fs,
          inst,
          store,
          frame,
          "0",
          "(word(8) : Word[32])",
          "(word(\{target_n}) : Word[32])",
          xs,
          before,
          after,
          "(NIL : List[Value])",
          store,
          frame,
          "[Basic(EConstNum(ConstInt32(word(\{expected_r}))))]",
        ].map(tm),
      ),
      thm("bsearch_closed"),
    )
    let (hyps_tm, _) = @basics.dest_imp(@kernel.concl(inst_closed))
    let parts = []
    let mut cur = hyps_tm
    while @basics.is_conj(cur) {
      let (a, b) = @basics.dest_conj(cur)
      parts.push(a)
      cur = b
    }
    parts.push(cur)
    let proved = []
    for k, h in parts {
      if k == parts.length() - 1 {
        // Re-associate APPEND(MAP(v_to_e, APPEND(NIL, [8, target])), [Call(2)]) to match `run`.
        let eq_cfg = @kernel.eq_mp(
          @equal.sym(
            @simp.rewrite_conv(
              ths([@lists.thm("APPEND"), @lists.thm("MAP"), @wasm.thm("v_to_e")]),
            )(h),
          ),
          run,
        )
        proved.push(eq_cfg)
      } else if @basics.aconv(h, @kernel.concl(sorted_th)) {
        proved.push(sorted_th)
      } else {
        proved.push(@bool.eqt_elim(conv(h)))
      }
    }
    let mut all_hyps = proved[proved.length() - 1]
    for idx = proved.length() - 2; idx >= 0; idx = idx - 1 {
      all_hyps = @bool.conj(proved[idx], all_hyps)
    }
    let derived = @bool.mp(inst_closed, all_hyps)
    assert_true(@kernel.hyp(derived).is_empty())
  }
}

///|
test "the bsearch theory listing" (t : @test.Test) {
  t.write(bsearch_extension().listing())
  t.snapshot(filename="theory.md")
}

///|
test "the bsearch theory as data" (t : @test.Test) {
  t.write(bsearch_extension().listing_json())
  t.snapshot(filename="theory.json")
}

///|
test "what each bsearch theorem depends on" (t : @test.Test) {
  t.write(bsearch_extension().dependencies())
  t.snapshot(filename="dependencies.md")
}
