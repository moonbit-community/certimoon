// A field is represented by its low bits and width. No alignment is
// implicit in concatenation. Only the final flush rounds up to a byte.

///|
fn fixed_bit_rules() -> Unit raise {
  let a = @arith.thm
  lift_append_bits()
  lift_flush_byte()
  let _ = lemma_q(
    "fixed_join_unique",
    q(
      (
        #|∀ x : Num, ∀ y : Num, ∀ u : Num, ∀ v : Num, ∀ b : Num,
        #|  x < b && u < b && x + b * y == u + b * v →
        #|  x == u && y == v
      ),
    ),
    seq([
      gz_strip,
      mp_at(a("DIVMOD_UNIQ_LEMMA"), [
        q("x + b * y"),
        q("b"),
        q("y"),
        q("x"),
        q("v"),
        q("u"),
      ]),
      arw([a("MULT_SYM"), a("ADD_SYM")]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma_q(
    "append_bits_inverse",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ n : Num, ∀ k : Num, ∀ x : Num, ∀ y : Num,
        #|  x < EXP(2, n) →
        #|  ((le_bits(input, p, n + k) == FST(append_bits(x, n, y, k))) ==
        #|    (le_bits(input, p, n) == x && le_bits(input, p + n, k) == y))
      ),
    ),
    seq([
      gz_strip,
      rw([thm("store_read_split"), thm("append_bits"), @pair.thm("FST")]),
      @tactics.thenl(
        @tactics.eq_tac,
        @list.List([
          seq([
            @tactics.disch_tac,
            @tactics.match_mp_tac(thm("fixed_join_unique")),
            exists_q(q("EXP(2, n)")),
            arw([thm("le_bits_bound")]),
          ]),
          seq([gz_strip, arw([])]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "flush_byte_inverse",
    q(
      (
        #|∀ x : Num, ∀ n : Num,
        #|  8 <= n →
        #|  append_bits(val(FST(flush_byte(x, n))), 8, FST(SND(flush_byte(x, n))),
        #|    SND(SND(flush_byte(x, n)))) == (x, n)
      ),
    ),
    seq([
      gz_strip,
      rw([
        thm("append_bits"),
        thm("flush_byte"),
        @pair.thm("FST"),
        @pair.thm("SND"),
        @words.thm("VAL_WORD"),
        @words.thm("DIMINDEX_8"),
      ]),
      store_calc,
      mp_at(a("DIVISION"), [q("x"), q("256")]),
      rw([@pair.thm("PAIR_EQ")]),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  prim_q(
    "reverse_bits",
    q(
      (
        #|reverse_bits(0, (c : Num)) == 0 &&
        #|  reverse_bits(SUC(n), c) == reverse_bits(n, DIV(c, 2)) + EXP(2, n) * MOD(c, 2)
      ),
    ),
  )
  prim_q(
    "fixed_prefix",
    q(
      (
        #|fixed_prefix(0, (input : List[Word[8]]), (p : Num)) == 0 &&
        #|  fixed_prefix(SUC(n), input, p) ==
        #|  2 * fixed_prefix(n, input, p) + stream_bit(input, p + n)
      ),
    ),
  )
  let _ = lemma_q(
    "reverse_bits_bound",
    q("∀ n : Num, ∀ c : Num, reverse_bits(n, c) < EXP(2, n)"),
    seq([
      @nums.induct_tac,
      rw([thm("reverse_bits"), a("EXP"), arith_q(q("0 < 1"))]),
      @tactics.gen_tac,
      @tactics.first_assum(t => @quote.assume_at(t, [q("DIV(c, 2)")])),
      have_q(
        q("MOD(c, 2) == 0 || MOD(c, 2) == 1"),
        seq([mp_at(a("DIVISION"), [q("c"), q("2")]), @int.arith_tac]),
      ),
      @tactics.pop_assum(t => @tactics.strip_assume_tac(t)),
      arw([a("MULT_CLAUSES")]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma_q(
    "fixed_read_suc",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ n : Num,
        #|  le_bits(input, p, SUC(n)) ==
        #|    le_bits(input, p, n) + EXP(2, n) * stream_bit(input, p + n)
      ),
    ),
    seq([
      gz_gen,
      mp_at(thm("store_read_split"), [q("n"), q("input"), q("p"), q("1")]),
      rw([
        arith_q(q("1 == SUC(0)")),
        thm("le_bits"),
        a("ADD_CLAUSES"),
        a("MULT_CLAUSES"),
      ]),
    ]),
  )
  let _ = lemma_q(
    "reverse_bits_inverse",
    q(
      (
        #|∀ n : Num, ∀ input : List[Word[8]], ∀ p : Num, ∀ c : Num,
        #|  c < EXP(2, n) && le_bits(input, p, n) == reverse_bits(n, c) →
        #|  fixed_prefix(n, input, p) == c
      ),
    ),
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([rw([thm("fixed_prefix"), a("EXP")]), @int.arith_tac]),
        seq([
          rw([
            thm("fixed_read_suc"),
            thm("reverse_bits"),
            thm("fixed_prefix"),
            a("EXP"),
          ]),
          gz_strip,
          mp_at(thm("store_bit"), [q("c")]),
          have_q(
            q(
              (
                #|le_bits(input, p, n) == reverse_bits(n, DIV(c, 2)) &&
                #|  stream_bit(input, p + n) == MOD(c, 2)
              ),
            ),
            seq([
              @tactics.match_mp_tac(thm("fixed_join_unique")),
              exists_q(q("EXP(2, n)")),
              arw([thm("reverse_bits_bound"), thm("le_bits_bound")]),
            ]),
          ),
          @logic.split_conjs(),
          @tactics.disch_tac,
          have_q(q("DIV(c, 2) < EXP(2, n)"), @int.asm_arith_tac),
          @tactics.first_x_assum(t => {
            mp_at(t, [q("input"), q("p"), q("DIV(c, 2)")])
          }),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([arw([]), seq([@tactics.disch_tac, @int.asm_arith_tac])]),
          ),
        ]),
      ]),
    ),
    kind="theorem",
  )
}
