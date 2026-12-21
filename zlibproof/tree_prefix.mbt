///|
fn tree_prefix() -> Unit raise {
  let l = @lists.thm
  let xs = "(xs : \{ns})"
  let k = "(k : Num)"
  let all = "∀ k : Num, ∀ xs : \{ns}, "
  let pieces = ["widths_take", "widths_drop"].map(thm) +
    [l("APPEND"), l("LENGTH"), l("HD"), l("TL"), @arith.thm("LE_0")]
  let _ = lemma(
    "zsplit_widths",
    all +
    "k <= LENGTH(xs) → APPEND(widths_take(k,xs),widths_drop(k,xs)) == xs && LENGTH(widths_take(k,xs)) == k && LENGTH(widths_drop(k,xs)) == LENGTH(xs)-k",
    seq([
      @nums.induct_tac,
      rw(pieces + [@arith.thm("SUB_0")]),
      gen(),
      @tactics.struct_cases_tac(@bool.ispec(tm(xs), l("list_CASES"))),
      arw(
        pieces +
        [
          arith("∀ n : Num, !(SUC(n) <= 0)"),
          arith("∀ n : Num, ∀ k : Num, (SUC(n) <= SUC(k)) == (n <= k)"),
          arith("∀ n : Num, ∀ k : Num, SUC(n)-SUC(k) == n-k"),
        ],
      ),
      strip(),
      asimp([]),
    ]),
  )
  let _ = lemma(
    "zsplit_next",
    all +
    "k < LENGTH(xs) → widths_take(k+1,xs) == APPEND(widths_take(k,xs),[EL(k,xs)])",
    seq([
      @nums.induct_tac,
      gen(),
      @tactics.struct_cases_tac(@bool.ispec(tm(xs), l("list_CASES"))),
      both(
        pieces +
        [
          arith("∀ n : Num, !(n<0)"),
          @equal.gsym(@arith.thm("ADD1")),
          l("EL"),
          arith("∀ n : Num, ∀ k : Num, (SUC(n)<SUC(k)) == (n<k)"),
        ],
      ),
      strip(),
      asimp([]),
    ]),
  )
  let _ = lemma(
    "zsplit_end",
    "∀ xs : \{ns}, widths_take(LENGTH(xs),xs) == xs",
    seq([@lists.list_induct_tac, arw(pieces)]),
  )
  let _ = lemma(
    "zsymbol_index",
    "∀ prefix : \{ns}, ∀ tail : \{ns}, ∀ d : Num, ∀ i : Num, symbol_at(APPEND(prefix,CONS(d,tail)),d,zfreq(prefix,d),i) == i+LENGTH(prefix)",
    seq([
      @lists.list_induct_tac,
      gen(),
      both([
        thm("symbol_at"),
        thm("zfreq"),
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
    "zscatter_rank",
    all +
    "k < LENGTH(xs) → symbol_at(xs,EL(k,xs),zfreq(widths_take(k,xs),EL(k,xs)),0) == k && zfreq(widths_take(k,xs),EL(k,xs)) < zfreq(xs,EL(k,xs))",
    seq([
      gen(),
      @tactics.disch_tac,
      get_fact("zsplit_widths", [k, xs]),
      get_fact("zsplit_widths", [k + "+1", xs]),
      get_fact("zsplit_next", [k, xs]),
      have(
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
              solve(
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
                  arw([thm("zsymbol_index"), @arith.thm("ADD_CLAUSES")]),
                ]),
              ),
              seq([
                @tactics.conv_tac(
                  @equal.rand_conv(@equal.rator_conv(@equal.rand_conv(_ => t))),
                ),
                rw([
                  thm("zfreq"),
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
