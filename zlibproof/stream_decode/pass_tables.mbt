// A table lies wholly in the scratch area, including its last packed
// symbol. Rebase loads to the slice borrowed by a native helper.

///|
fn sd_subslice() -> Unit raise {
  let xs = sd_xs
  let a = "(a : Num)"
  let n = "(n : Num)"
  let i = "(i : Num)"
  let k = "(k : Num)"
  let sub = "take(\{n},drop(\{a},\{xs}))"
  let _ = lemma(
    "sd_subslice",
    "∀ xs : \{bs}, ∀ a : Num, ∀ n : Num, ∀ i : Num, ∀ k : Num, a+n <= LENGTH(xs) && i+k <= n → " +
    "take(k,drop(i,\{sub})) == take(k,drop(a+i,xs))",
    seq([
      strip,
      sd_fact("bulk_slice_length", [xs, a, n], arw([])),
      @logic.have(
        "\{i}+\{k} <= LENGTH(\{sub}) && \{a}+i+k <= LENGTH(xs)",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      @simp.pure_once_rewrite_tac(ths([@lists.thm("LIST_EQ")])),
      @simp.asm_simp_tac(ths([thm("bulk_slice_length")])),
      strip,
      @logic.have("\{i}+(n' : Num) < \{n}", @int.asm_arith_tac),
      @simp.asm_simp_tac(ths([thm("sd_slice_byte"), @arith.thm("ADD_ASSOC")])),
    ]),
  )
}

///|
fn sd_scratch_loads() -> Unit raise {
  let xs = sd_xs
  let a = "(a : Num)"
  let n = "(n : Num)"
  let i = "(i : Num)"
  let sub = "take(\{n},drop(\{a},\{xs}))"
  let _ = lemma(
    "sd_scratch_loads",
    "∀ xs : \{bs}, ∀ a : Num, ∀ n : Num, ∀ i : Num, a+n <= LENGTH(xs) → " +
    "(i+4 <= n → sd_at(\{sub},i) == sd_at(xs,a+i)) && (i+2 <= n → le_bits(\{sub},8*i,16) == le_bits(xs,8*(a+i),16))",
    seq([
      gen,
      @tactics.disch_tac,
      sd_fact("bulk_slice_length", [xs, a, n], arw([])),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List(
          [4, 2].map(k => {
            seq([
              @tactics.disch_tac,
              @logic.have(
                "\{i}+\{k} <= LENGTH(\{sub}) && \{a}+i+\{k} <= LENGTH(xs)",
                @int.asm_arith_tac,
              ),
              @logic.split_conjs(),
              @simp.asm_simp_tac(
                ths([
                  if k == 4 {
                    thm("sd_at_slice")
                  } else {
                    @equal.gsym(thm("sd_half_bits"))
                  },
                  thm("sd_subslice"),
                ]),
              ),
            ])
          }),
        ),
      ),
    ]),
  )
}

///|
fn sd_table_slice() -> Unit raise {
  let xs = sd_xs
  let a = "(a : Num)"
  let n = "(n : Num)"
  let d = "(d : Num)"
  let lens = "(lens : \{sd_ns})"
  let j = "192+2*(sd_rank_start(\{lens},\{d})+(k : Num))"
  let load = (i : String) => sd_fact("sd_scratch_loads", [xs, a, n, i], arw([]))
  let _ = lemma(
    "sd_table_slice",
    "∀ xs : \{bs}, ∀ a : Num, ∀ n : Num, ∀ lens : \{sd_ns}, ∀ limit : Num, a+n <= LENGTH(xs) && 192+2*LENGTH(lens) <= n && limit <= 15 → " +
    "(sd_canonical(take(n,drop(a,xs)),0,lens,limit) == sd_canonical(xs,a,lens,limit))",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      load("0"),
      @logic.have("0+4 <= \{n}", @int.asm_arith_tac),
      @simp.asm_simp_tac(
        ths([
          thm("sd_canonical"),
          @arith.thm("ADD_CLAUSES"),
          @equal.gsym(@arith.thm("ADD_ASSOC")),
        ]),
      ),
      @tactics.binop_tac,
      @tactics.try_tac(@logic.solve(@tactics.refl_tac)),
      @tactics.ap_term_tac,
      @tactics.abs_tac,
      @class.asm_cases_tac(tm("1 <= \{d} && d <= (limit : Num)")),
      arw([]),
      @logic.split_conjs(),
      load("4*\{d}"),
      load("64+4*\{d}"),
      load("128+4*\{d}"),
      @logic.have(
        "4*\{d}+4 <= \{n} && 64+4*d+4 <= n && 128+4*d+4 <= n",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      @simp.asm_simp_tac(ths([])),
      seq(
        Array::make(
          3,
          seq([
            @tactics.binop_tac,
            @tactics.try_tac(@logic.solve(@tactics.refl_tac)),
          ]),
        ),
      ),
      @tactics.ap_term_tac,
      @tactics.abs_tac,
      @class.asm_cases_tac(tm("(k : Num) < count(\{lens},\{d})")),
      arw([]),
      @tactics.mp_tac(at("sd_rank_bound", [lens, d])),
      @tactics.disch_tac,
      @logic.have("\{j}+2 <= \{n}", @int.asm_arith_tac),
      load(j),
      @simp.asm_simp_tac(ths([])),
    ]),
  )
}

///|
fn sd_width_slice() -> Unit raise {
  let xs = sd_xs
  let a = "(a : Num)"
  let n = "(n : Num)"
  let lens = "(lens : \{sd_ns})"
  let _ = lemma(
    "sd_width_slice",
    "∀ xs : \{bs}, ∀ a : Num, ∀ n : Num, ∀ lens : \{sd_ns}, a+n <= LENGTH(xs) && LENGTH(lens) <= n → " +
    "(sd_widths(take(n,drop(a,xs)),0,lens) == sd_widths(xs,a,lens))",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      rw([thm("sd_widths"), thm("zbyte"), @arith.thm("ADD_CLAUSES")]),
      @tactics.ap_term_tac,
      @tactics.abs_tac,
      @class.asm_cases_tac(tm("(i : Num) < LENGTH(\{lens})")),
      arw([]),
      sd_fact("sd_slice_byte", [xs, a, n, "(i : Num)"], @int.asm_arith_tac),
      arw([]),
    ]),
  )
}

///|
fn sd_alphabet_slices() -> Unit raise {
  let xs = sd_xs
  let ll = "(ll : \{sd_ns})"
  let dd = "(dd : \{sd_ns})"
  let widths = "take(320,drop(256,\{xs}))"
  let llrows = "take(768,drop(4096,\{xs}))"
  let ddrows = "take(256,drop(5120,\{xs}))"
  let _ = lemma(
    "sd_alphabet_slices",
    "∀ xs : \{bs}, ∀ ll : \{sd_ns}, ∀ dd : \{sd_ns}, 40960 <= LENGTH(xs) && LENGTH(ll) <= 288 && LENGTH(dd) <= 32 → " +
    "(sd_alphabets(xs,ll,dd) == (valid_litlen_tree(ll) && valid_distance_tree(dd) && sd_widths(\{widths},0,APPEND(ll,dd)) && sd_canonical(\{llrows},0,ll,15) && sd_canonical(\{ddrows},0,dd,15)))",
    seq([
      strip,
      sd_fact(
        "sd_width_slice",
        [xs, "256", "320", "APPEND(\{ll},\{dd})"],
        seq([rw([@lists.thm("LENGTH_APPEND")]), @int.asm_arith_tac]),
      ),
      sd_fact(
        "sd_table_slice",
        [xs, "4096", "768", ll, "15"],
        @int.asm_arith_tac,
      ),
      sd_fact(
        "sd_table_slice",
        [xs, "5120", "256", dd, "15"],
        @int.asm_arith_tac,
      ),
      arw([thm("sd_alphabets")]),
    ]),
  )
}

///|
fn sd_preserve_alphabets() -> Unit raise {
  let xs = sd_xs
  let ys = "(ys : \{bs})"
  let ll = "(ll : \{sd_ns})"
  let dd = "(dd : \{sd_ns})"
  let slices = [xs, ys].map(buf => {
    seq(
      [(136, 320), (3976, 768), (5000, 256)].map(pair => {
        let rule = @equal.conv_rule(
          @calc_num.num_reduce_conv,
          at("sd_subslice", [
            buf,
            "120",
            "8072",
            pair.0.to_string(),
            pair.1.to_string(),
          ]),
        )
        seq([
          @tactics.mp_tac(rule),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              @int.asm_arith_tac,
              @tactics.disch_then(t => @tactics.assume_tac(@equal.sym(t))),
            ]),
          ),
        ])
      }),
    )
  })
  let _ = lemma(
    "sd_preserve_alphabets",
    "∀ xs : \{bs}, ∀ ys : \{bs}, ∀ ll : \{sd_ns}, ∀ dd : \{sd_ns}, 40960 <= LENGTH(xs) && 40960 <= LENGTH(ys) && take(8072,drop(120,xs)) == take(8072,drop(120,ys)) && sd_alphabets(xs,ll,dd) → sd_alphabets(ys,ll,dd)",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @logic.have(
        "LENGTH(\{ll}) <= 288 && LENGTH(\{dd}) <= 32",
        seq([
          @tactics.undisch_tac(tm("sd_alphabets(\{xs},\{ll},\{dd})")),
          rw([thm("sd_alphabets")]),
          strip,
          arw([]),
        ]),
      ),
      @logic.split_conjs(),
      seq(slices),
      @tactics.mp_tac(at("sd_alphabet_slices", [xs, ll, dd])),
      @tactics.mp_tac(at("sd_alphabet_slices", [ys, ll, dd])),
      arw([]),
      @meson.meson_tac(ths([])),
    ]),
  )
  def(
    "sd_token_scratch_eq",
    "sd_token_scratch_eq(\{xs},\{ys}) == " +
    "(take(1928,drop(120,\{xs})) == take(1928,drop(120,\{ys})) && " +
    "take(4992,drop(3200,\{xs})) == take(4992,drop(3200,\{ys})))",
  )
  let t_slices = [xs, ys].map(buf => {
    seq(
      [(120, 1928, 136, 320), (3200, 4992, 896, 768), (3200, 4992, 1920, 256)].map(q => {
        let rule = @equal.conv_rule(
          @calc_num.num_reduce_conv,
          at("sd_subslice", [
            buf,
            q.0.to_string(),
            q.1.to_string(),
            q.2.to_string(),
            q.3.to_string(),
          ]),
        )
        seq([
          @tactics.mp_tac(rule),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              @int.asm_arith_tac,
              @tactics.disch_then(t => @tactics.assume_tac(@equal.sym(t))),
            ]),
          ),
        ])
      }),
    )
  })
  let _ = lemma(
    "sd_token_scratch_alphabets",
    "∀ xs : \{bs}, ∀ ys : \{bs}, ∀ ll : \{sd_ns}, ∀ dd : \{sd_ns}, 40960 <= LENGTH(xs) && 40960 <= LENGTH(ys) && sd_token_scratch_eq(xs,ys) && sd_alphabets(xs,ll,dd) → sd_alphabets(ys,ll,dd)",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_token_scratch_eq")]))),
      @logic.split_conjs(),
      @logic.have(
        "LENGTH(\{ll}) <= 288 && LENGTH(\{dd}) <= 32",
        seq([
          @tactics.undisch_tac(tm("sd_alphabets(\{xs},\{ll},\{dd})")),
          rw([thm("sd_alphabets")]),
          strip,
          arw([]),
        ]),
      ),
      @logic.split_conjs(),
      seq(t_slices),
      @tactics.mp_tac(at("sd_alphabet_slices", [xs, ll, dd])),
      @tactics.mp_tac(at("sd_alphabet_slices", [ys, ll, dd])),
      arw([]),
      @meson.meson_tac(ths([])),
    ]),
  )
}
