// Prefix facts used at input starvation. The bytes already accepted can
// end in the middle of either sort of code. Appending bytes never changes
// any decision made before the old cursor.

///|
fn decode_prefixes() -> Unit raise {
  let a = @arith.thm
  let l = @lists.thm
  let _ = lemma_q(
    "dec_prefix_bit",
    q(
      (
        #|∀ c : List[Word[8]], ∀ z : List[Word[8]], ∀ p : Num,
        #|  p < 8 * LENGTH(c) →
        #|  stream_bit(APPEND(c, z), p) == stream_bit(c, p)
      ),
    ),
    seq([
      gz_strip,
      have_q(
        q("DIV(p, 8) < LENGTH(c)"),
        seq([mp_at(a("DIVISION"), [q("p"), q("8")]), @int.asm_arith_tac]),
      ),
      arw([thm("stream_bit"), l("EL_APPEND")]),
    ]),
  )
  let _ = lemma_q(
    "dec_prefix_bits",
    q(
      (
        #|∀ n : Num, ∀ c : List[Word[8]], ∀ z : List[Word[8]], ∀ p : Num,
        #|  p + n <= 8 * LENGTH(c) →
        #|  le_bits(APPEND(c, z), p, n) == le_bits(c, p, n) &&
        #|    fixed_prefix(n, APPEND(c, z), p) == fixed_prefix(n, c, p)
      ),
    ),
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([thm("le_bits"), thm("fixed_prefix")]),
        seq([
          gz_strip,
          have_q(
            q("p + n <= 8 * LENGTH(c) && p + n < 8 * LENGTH(c)"),
            @int.asm_arith_tac,
          ),
          @logic.split_conjs(),
          store_simp([
            thm("fixed_read_suc"),
            thm("fixed_prefix"),
            thm("dec_prefix_bit"),
          ]),
        ]),
      ]),
    ),
  )
  let _ = lemma_q(
    "dec_field_resume",
    q(
      (
        #|∀ c : List[Word[8]], ∀ z : List[Word[8]], ∀ p : Num, ∀ n : Num, ∀ k : Num,
        #|  p + n <= 8 * LENGTH(c) →
        #|  le_bits(APPEND(c, z), p, n + k) ==
        #|    le_bits(c, p, n) + EXP(2, n) * le_bits(APPEND(c, z), p + n, k)
      ),
    ),
    seq([
      gz_strip,
      store_simp([thm("store_read_split"), thm("dec_prefix_bits")]),
    ]),
    kind="theorem",
  )
  prim_q(
    "dec_misses",
    q(
      (
        #|dec_misses(0, (c : List[Word[8]]), (p : Num), (lens : List[Num])) == true &&
        #|  dec_misses(SUC(n), c, p, lens) ==
        #|  (dec_misses(n, c, p, lens) &&
        #|  !(first(lens, n + 1) <= fixed_prefix(SUC(n), c, p) &&
        #|  fixed_prefix(SUC(n), c, p) < first(lens, n + 1) + count(lens, n + 1)))
      ),
    ),
  )
  let _ = lemma_q(
    "dec_huffman_resume",
    q(
      (
        #|∀ n : Num, ∀ c : List[Word[8]], ∀ z : List[Word[8]], ∀ p : Num,
        #|∀ lens : List[Num], ∀ k : Num,
        #|  p + n <= 8 * LENGTH(c) && dec_misses(n, c, p, lens) →
        #|  decode_symbol(APPEND(c, z), p, lens, n + k) ==
        #|    huff_search(k, APPEND(c, z), p + n, lens, n + 1, fixed_prefix(n, c, p))
      ),
    ),
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([a("ADD_CLAUSES"), thm("fixed_prefix"), thm("decode_symbol")]),
        seq([
          gz_gen,
          @tactics.disch_tac,
          @tactics.first_assum(u => {
            mp_at(u, [q("c"), q("z"), q("p"), q("lens"), q("SUC(k)")])
          }),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              seq([
                @tactics.pop_assum(u => @tactics.mp_tac(u)),
                rw([thm("dec_misses")]),
                gz_strip,
                arw([]),
                @int.asm_arith_tac,
              ]),
              seq([
                @tactics.disch_tac,
                have_q(
                  q("in_bits(APPEND(c, z), p + n, 1) && p + n < 8 * LENGTH(c)"),
                  seq([
                    rw([thm("in_bits"), l("LENGTH_APPEND")]),
                    @int.asm_arith_tac,
                  ]),
                ),
                @logic.split_conjs(),
                fixed_fact(
                  "dec_prefix_bit",
                  [q("c"), q("z"), q("p + n")],
                  arw([]),
                ),
                undisch_q(q("dec_misses(SUC(n), c, p, lens)")),
                rw([thm("dec_misses"), thm("fixed_prefix")]),
                gz_strip,
                arw([
                  arith_q(
                    q("∀ n : Num, ∀ k : Num, SUC(n) + k == n + SUC(k)"),
                  ),
                  thm("huff_search"),
                  thm("fixed_prefix"),
                ]),
                arw([
                  arith_q(q("∀ n : Num, SUC(n) + 1 == n + 1 + 1")),
                  arith_q(
                    q("∀ p : Num, ∀ n : Num, p + SUC(n) == p + n + 1"),
                  ),
                ]),
              ]),
            ]),
          ),
        ]),
      ]),
    ),
    kind="theorem",
    doc="The saved code and depth suffice for every suffix, including when fewer than eight bits remain in the search.",
  )
}
