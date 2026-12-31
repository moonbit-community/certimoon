// The comparison reads from the original input. After the first byte
// is proved, move it across the span boundary and continue at distance d.

///|
fn fixed_overlap() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm

  let app = @equal.gsym(l("APPEND_ASSOC"))
  let joins = [
    l("APPEND"),
    l("LENGTH_APPEND"),
    l("LENGTH"),
    app,
    a("ADD_CLAUSES"),
  ]
  def_q(
    "match_span",
    q(
      (
        #|match_span((p : List[Word[8]]), (xs : List[Word[8]]), (d : Num)) ==
        #|  (1 <= d && d <= LENGTH(p) && d <= 32768 &&
        #|  (∀ j : Num, j < LENGTH(xs) → EL(j, xs) == EL(LENGTH(p) + j - d, APPEND(p, xs))))
      ),
    ),
  )
  let _ = lemma_q(
    "match_span_cons",
    q(
      (
        #|∀ x : Word[8], ∀ xs : List[Word[8]], ∀ p : List[Word[8]], ∀ d : Num,
        #|  match_span(p, CONS(x, xs), d) →
        #|  EL(d - 1, REVERSE(p)) == x && match_span(APPEND(p, [x]), xs, d)
      ),
    ),
    seq([
      rw([thm("match_span")]),
      gz_gen,
      @tactics.disch_then(all => {
        let t = @bool.conjuncts_rule(all).to_array()[3]
        let at_zero = mp_at(t, [q("0")])
        let at_next = mp_at(t, [q("SUC(j)")])
        seq([
          seq(
            @bool.conjuncts_rule(all).to_array()[:3]
            .to_owned()
            .map(@tactics.assume_tac),
          ),
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([
              seq([
                have_q(
                  q(
                    "LENGTH(p) - d < LENGTH(p) && d - 1 < LENGTH(p) && SUC(d - 1) == d",
                  ),
                  @int.asm_arith_tac,
                ),
                @logic.split_conjs(),
                at_zero,
                arw([
                  l("LENGTH"),
                  l("EL"),
                  l("HD"),
                  l("EL_APPEND"),
                  a("ADD_CLAUSES"),
                  arith_q(q("∀ n : Num, 0 < SUC(n)")),
                ]),
                mp_at(thm("history_forward"), [q("REVERSE(p)"), q("d - 1")]),
                arw([l("LENGTH_REVERSE"), l("REVERSE_REVERSE")]),
                gz_strip,
                arw([]),
              ]),
              seq([
                arw(joins),
                @tactics.repeat_tac(@tactics.conj_tac),
                @tactics.first(
                  @list.List([
                    @logic.solve(@int.asm_arith_tac),
                    seq([
                      @tactics.gen_tac,
                      at_next,
                      rw(
                        joins +
                        [
                          l("EL"),
                          l("TL"),
                          a("LT_SUC"),
                          arith_q(
                            q(
                              "∀ n : Num, ∀ j : Num, n + SUC(j) == SUC(n) + j",
                            ),
                          ),
                        ],
                      ),
                    ]),
                  ]),
                ),
              ]),
            ]),
          ),
        ])
      }),
    ]),
  )
  let _ = lemma_q(
    "match_span_copy",
    q(
      (
        #|∀ xs : List[Word[8]], ∀ p : List[Word[8]], ∀ d : Num,
        #|  match_span(p, xs, d) →
        #|  copy(LENGTH(xs), d, REVERSE(p)) == REVERSE(APPEND(p, xs))
      ),
    ),
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        rw([l("LENGTH"), thm("copy"), l("APPEND_NIL")]),
        seq([
          gz_strip,
          fixed_fact(
            "match_span_cons",
            [q("h"), q("t"), q("p"), q("d")],
            arw([]),
          ),
          @tactics.first_x_assum(t => mp_at(t, [q("APPEND(p, [h])"), q("d")])),
          arw([
            l("LENGTH"),
            thm("copy"),
            app,
            l("APPEND"),
            l("REVERSE_APPEND"),
            l("REVERSE"),
            l("APPEND_NIL"),
          ]),
        ]),
      ]),
    ),
  )
  let _ = lemma_q(
    "match_span_seed_copy",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ h : List[Word[8]], ∀ xs : List[Word[8]], ∀ d : Num,
        #|  match_span(APPEND(seed, REVERSE(h)), xs, d) →
        #|  seed_copy(LENGTH(xs), d, h, seed) == APPEND(REVERSE(xs), h)
      ),
    ),
    seq([
      gz_strip,
      mp_at(thm("match_span_copy"), [
        q("xs"),
        q("APPEND(seed, REVERSE(h))"),
        q("d"),
      ]),
      arw([]),
      rw([app, l("REVERSE_APPEND"), l("REVERSE_REVERSE")]),
      @tactics.disch_then(t => {
        rw([
          app,
          thm("seed_copy"),
          t,
          l("REVERSE_APPEND"),
          l("REVERSE_REVERSE"),
          thm("unseed_append"),
        ])
      }),
    ]),
    kind="theorem",
  )
}
