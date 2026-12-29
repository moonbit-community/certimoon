// The forward pass counts widths. The backward pass uses each count
// as a cursor and scatters equal widths in the original symbol order.

///|
fn sd_both(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths(ts))), rw(ts)])
}

///|
fn sd_frequency() -> Unit raise {
  let list = @lists.thm
  let d = "(d : Num)"
  let all = "∀ xs : \{sd_ns}, "
  let vars = all + "∀ d : Num, "
  let cons = [
    list("LENGTH"),
    list("FILTER"),
    list("ALL"),
    @arith.thm("ADD_CLAUSES"),
  ]
  def(
    "sd_freq",
    "sd_freq((xs : \{sd_ns}),d) == LENGTH(FILTER((x : Num) => x == d,xs))",
  )
  let _ = lemma(
    "sd_freq_pos",
    vars + "0 < d → sd_freq(xs,d) == count(xs,d)",
    seq([
      strip,
      @logic.have("!(\{d} == 0)", @int.asm_arith_tac),
      arw([thm("sd_freq"), thm("count")]),
    ]),
  )
  let _ = lemma(
    "sd_freq_bound",
    vars +
    "sd_freq(xs,d) <= LENGTH(xs) && count(xs,d) <= LENGTH(xs) && sd_rank_start(xs,d) <= LENGTH(xs)",
    seq([
      rw([
        thm("sd_freq"),
        thm("count"),
        thm("sd_rank_start"),
        list("LENGTH_FILTER"),
        @arith.thm("LE_0"),
      ]),
      gen,
      @class.cond_cases_tac,
      rw([list("LENGTH_FILTER"), @arith.thm("LE_0")]),
    ]),
  )
  let _ = lemma(
    "sd_freq_snoc",
    vars +
    "∀ x : Num, sd_freq(APPEND(xs,[x]),d) == (if x == d { sd_freq(xs,d)+1 } else { sd_freq(xs,d) })",
    seq([
      gen,
      rw([thm("sd_freq"), list("FILTER_APPEND"), list("LENGTH_APPEND")] + cons),
      @class.cond_cases_tac,
      arw(cons + [@arith.thm("ADD1")]),
    ]),
  )
  let cases = seq([
    @class.asm_cases_tac(tm("(h : Num) == 0")),
    @class.asm_cases_tac(tm("(h : Num) == 1")),
    @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
    @tactics.first_x_assum(t => @tactics.mp_tac(@bool.spec(tm(d), t))),
    arw([]),
    @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
    @tactics.first(
      @list.List([
        @logic.have("0 < (h : Num) && h < (d : Num)+1", @int.asm_arith_tac),
        @logic.have("!(0 < (h : Num) && h < (d : Num)+1)", @int.asm_arith_tac),
      ]),
    ),
    @tactics.first(
      @list.List([
        @logic.have("(h : Num) <= 1", @int.asm_arith_tac),
        @logic.have("!((h : Num) <= 1)", @int.asm_arith_tac),
      ]),
    ),
    @logic.have("1 < (d : Num)+1", @int.asm_arith_tac),
    @logic.split_conjs(),
    arw(
      cons + [@nums.thm("NOT_SUC"), @nums.thm("SUC_INJ"), @arith.thm("LE_SUC")],
    ),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    arw(
      cons + [@nums.thm("NOT_SUC"), @nums.thm("SUC_INJ"), @arith.thm("LE_SUC")],
    ),
    @int.asm_arith_tac,
  ])
  for
    (name, rhs) in [
      ("full", "((sd_rank_start(xs,d+1) == 0) == ALL((x : Num) => x == 0,xs))"),
      (
        "single", "count(xs,1) <= sd_rank_start(xs,d+1) && ((sd_rank_start(xs,d+1) == count(xs,1)) == ALL((x : Num) => x <= 1,xs))",
      ),
    ] {
    let _ = lemma(
      "sd_rank_start_" + name,
      vars + "0 < d && ALL((x : Num) => x <= d,xs) → " + rhs,
      seq([
        @lists.list_induct_tac,
        gen,
        sd_both(cons + [thm("sd_rank_start"), thm("count"), arith("!(1 == 0)")]),
        @tactics.try_tac(@logic.solve(@int.arith_tac)),
        @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
        cases,
      ]),
    )
  }
}

///|
fn sd_tree_prefix() -> Unit raise {
  let l = @lists.thm
  let xs = "(xs : \{sd_ns})"
  let k = "(k : Num)"
  let all = "∀ k : Num, ∀ xs : \{sd_ns}, "
  let pieces = ["widths_take", "widths_drop"].map(thm) +
    [l("APPEND"), l("LENGTH"), l("HD"), l("TL"), @arith.thm("LE_0")]
  let _ = lemma(
    "sd_split_widths",
    all +
    "k <= LENGTH(xs) → APPEND(widths_take(k,xs),widths_drop(k,xs)) == xs && LENGTH(widths_take(k,xs)) == k && LENGTH(widths_drop(k,xs)) == LENGTH(xs)-k",
    seq([
      @nums.induct_tac,
      rw(pieces + [@arith.thm("SUB_0")]),
      gen,
      @tactics.struct_cases_tac(@bool.ispec(tm(xs), l("list_CASES"))),
      arw(
        pieces +
        [
          arith("∀ n : Num, !(SUC(n) <= 0)"),
          arith("∀ n : Num, ∀ k : Num, (SUC(n) <= SUC(k)) == (n <= k)"),
          arith("∀ n : Num, ∀ k : Num, SUC(n)-SUC(k) == n-k"),
        ],
      ),
      strip,
      @simp.asm_simp_tac(ths([])),
    ]),
  )
  let _ = lemma(
    "sd_split_next",
    all +
    "k < LENGTH(xs) → widths_take(k+1,xs) == APPEND(widths_take(k,xs),[EL(k,xs)])",
    seq([
      @nums.induct_tac,
      gen,
      @tactics.struct_cases_tac(@bool.ispec(tm(xs), l("list_CASES"))),
      sd_both(
        pieces +
        [
          arith("∀ n : Num, !(n<0)"),
          @equal.gsym(@arith.thm("ADD1")),
          l("EL"),
          arith("∀ n : Num, ∀ k : Num, (SUC(n)<SUC(k)) == (n<k)"),
        ],
      ),
      strip,
      @simp.asm_simp_tac(ths([])),
    ]),
  )
  let _ = lemma(
    "sd_split_end",
    "∀ xs : \{sd_ns}, widths_take(LENGTH(xs),xs) == xs",
    seq([@lists.list_induct_tac, arw(pieces)]),
  )
  let _ = lemma(
    "sd_symbol_index",
    "∀ prefix : \{sd_ns}, ∀ tail : \{sd_ns}, ∀ d : Num, ∀ i : Num, symbol_at(APPEND(prefix,CONS(d,tail)),d,sd_freq(prefix,d),i) == i+LENGTH(prefix)",
    seq([
      @lists.list_induct_tac,
      gen,
      sd_both([
        thm("symbol_at"),
        thm("sd_freq"),
        l("FILTER"),
        l("LENGTH"),
        l("APPEND"),
        @arith.thm("ADD_CLAUSES"),
      ]),
      @class.asm_cases_tac(tm("(h : Num) == (d : Num)")),
      arw([
        l("LENGTH"),
        @nums.thm("NOT_SUC"),
        arith("∀ n : Num, SUC(n)-1 == n"),
        arith("∀ i : Num, ∀ n : Num, i+1+n == SUC(i+n)"),
      ]),
    ]),
  )
  let _ = lemma(
    "sd_scatter_rank",
    all +
    "k < LENGTH(xs) → symbol_at(xs,EL(k,xs),sd_freq(widths_take(k,xs),EL(k,xs)),0) == k && sd_freq(widths_take(k,xs),EL(k,xs)) < sd_freq(xs,EL(k,xs))",
    seq([
      gen,
      @tactics.disch_tac,
      sd_fact("sd_split_widths", [k, xs], @int.asm_arith_tac),
      sd_fact("sd_split_widths", [k + "+1", xs], @int.asm_arith_tac),
      sd_fact("sd_split_next", [k, xs], @int.asm_arith_tac),
      @logic.have(
        "\{xs} == APPEND(widths_take(\{k},xs),CONS(EL(k,xs),widths_drop(k+1,xs)))",
        seq([
          @tactics.undisch_then(
            tm("APPEND(widths_take(\{k}+1,\{xs}),widths_drop(k+1,xs)) == xs"),
            t => @tactics.mp_tac(t),
          ),
          arw([@equal.gsym(l("APPEND_ASSOC")), l("APPEND")]),
          @meson.meson_tac(ths([])),
        ]),
      ),
      @tactics.pop_assum(t => {
        seq([
          @tactics.conj_tac,
          @tactics.first(
            @list.List([
              @logic.solve(
                seq([
                  @tactics.conv_tac(
                    @equal.rator_conv(
                      @equal.rand_conv(
                        @equal.rator_conv(
                          @equal.rator_conv(
                            @equal.rator_conv(@equal.rand_conv(_ => t)),
                          ),
                        ),
                      ),
                    ),
                  ),
                  arw([thm("sd_symbol_index"), @arith.thm("ADD_CLAUSES")]),
                ]),
              ),
              seq([
                @tactics.conv_tac(
                  @equal.rand_conv(@equal.rator_conv(@equal.rand_conv(_ => t))),
                ),
                rw([
                  thm("sd_freq"),
                  l("FILTER_APPEND"),
                  l("LENGTH_APPEND"),
                  l("FILTER"),
                  l("LENGTH"),
                ]),
                @int.arith_tac,
              ]),
            ]),
          ),
        ])
      }),
    ]),
  )
}
