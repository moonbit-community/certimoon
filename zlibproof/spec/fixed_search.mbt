// Starting at the first code at depth d excludes every earlier leaf.
// This avoids enumerating any bit strings or unfolding a 288-entry list.

///|
fn fixed_search_rules() -> Unit raise {
  let a = @arith.thm
  let _ = lemma_q(
    "fixed_probe",
    q(
      (
        #|∀ n : Num, ∀ input : List[Word[8]], ∀ p : Num, ∀ lens : List[Num], ∀ k : Num,
        #|  in_bits(input, p, SUC(n)) →
        #|  huff_search(SUC(k), input, p + n, lens, n + 1, fixed_prefix(n, input, p)) ==
        #|    (if first(lens, SUC(n)) <= fixed_prefix(SUC(n), input, p) &&
        #|    fixed_prefix(SUC(n), input, p) < first(lens, SUC(n)) +
        #|    count(lens, SUC(n)) { (symbol_at(lens, SUC(n),
        #|    fixed_prefix(SUC(n), input, p) - first(lens, SUC(n)), 0),
        #|    p + SUC(n)) } else { huff_search(k, input, p + SUC(n), lens, SUC(n) + 1,
        #|    fixed_prefix(SUC(n), input, p)) })
      ),
    ),
    seq([
      rw([
        thm("huff_search"),
        thm("fixed_prefix"),
        thm("in_bits"),
        arith_q(q("∀ n : Num, n + 1 == SUC(n)")),
        a("ADD_CLAUSES"),
      ]),
      gz_strip,
      arw([]),
    ]),
  )
  let facts = [thm("first"), thm("fixed_prefix"), thm("in_bits")]
  let weaken = seq([
    mp_at(thm("stream_bit_bound"), [q("input"), q("p + n")]),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths(facts))),
    rw(facts),
    @int.asm_arith_tac,
  ])
  let _ = lemma_q(
    "fixed_prior",
    q(
      (
        #|∀ n : Num, ∀ input : List[Word[8]], ∀ p : Num, ∀ lens : List[Num],
        #|  in_bits(input, p, SUC(n)) &&
        #|    first(lens, SUC(n)) <= fixed_prefix(SUC(n), input, p) →
        #|  in_bits(input, p, n) &&
        #|    first(lens, n) + count(lens, n) <= fixed_prefix(n, input, p)
      ),
    ),
    seq([gz_strip, weaken]),
  )
  let add = arith_q(q("∀ n : Num, ∀ k : Num, SUC(n) + k == n + SUC(k)"))
  let prior = mp_at(thm("fixed_prior"), [q("n"), q("input"), q("p"), q("lens")])
  let take = @tactics.disch_then(t => @tactics.strip_assume_tac(t))
  let probe = mp_at(thm("fixed_probe"), [
    q("n"),
    q("input"),
    q("p"),
    q("lens"),
    q("k"),
  ])
  let _ = lemma_q(
    "fixed_skip",
    q(
      (
        #|∀ n : Num, ∀ input : List[Word[8]], ∀ p : Num, ∀ lens : List[Num], ∀ k : Num,
        #|  in_bits(input, p, n) &&
        #|    first(lens, n) + count(lens, n) <= fixed_prefix(n, input, p) →
        #|  decode_symbol(input, p, lens, n + k) ==
        #|    huff_search(k, input, p + n, lens, n + 1, fixed_prefix(n, input, p))
      ),
    ),
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([thm("decode_symbol"), a("ADD_CLAUSES"), thm("fixed_prefix")]),
        seq([
          gz_strip,
          have_q(
            q("first(lens, SUC(n)) <= fixed_prefix(SUC(n), input, p)"),
            @int.asm_arith_tac,
          ),
          have_q(
            q(
              "!(fixed_prefix(SUC(n), input, p) < first(lens, SUC(n)) + count(lens, SUC(n)))",
            ),
            @int.asm_arith_tac,
          ),
          prior,
          arw([]),
          take,
          @tactics.first_x_assum(t => {
            mp_at(t, [q("input"), q("p"), q("lens"), q("SUC(k)")])
          }),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([arw([]), @tactics.disch_tac]),
          ),
          probe,
          arw([add]),
        ]),
      ]),
    ),
  )
  let _ = lemma_q(
    "canonical_code_inverse",
    q(
      (
        #|∀ n : Num, ∀ input : List[Word[8]], ∀ p : Num, ∀ lens : List[Num], ∀ k : Num,
        #|∀ c : Num,
        #|  in_bits(input, p, SUC(n)) && c < EXP(2, SUC(n)) &&
        #|    le_bits(input, p, SUC(n)) == reverse_bits(SUC(n), c) &&
        #|    first(lens, SUC(n)) <= c && c < first(lens, SUC(n)) + count(lens, SUC(n)) →
        #|  decode_symbol(input, p, lens, SUC(n) + k) ==
        #|    (symbol_at(lens, SUC(n), c - first(lens, SUC(n)), 0), p + SUC(n))
      ),
    ),
    seq([
      gz_strip,
      mp_at(thm("reverse_bits_inverse"), [
        q("SUC(n)"),
        q("input"),
        q("p"),
        q("c"),
      ]),
      arw([]),
      @tactics.disch_tac,
      prior,
      arw([]),
      take,
      mp_at(thm("fixed_skip"), [
        q("n"),
        q("input"),
        q("p"),
        q("lens"),
        q("SUC(k)"),
      ]),
      arw([]),
      @tactics.disch_tac,
      probe,
      arw([add]),
    ]),
    kind="theorem",
  )
}
