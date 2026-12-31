///|
fn define_adler() -> Unit raise {
  lift_adler_chunk()
  lift_adler32()
  let _ = lemma_q(
    "adler_chunk_append",
    q(
      (
        #|∀ xs : List[Word[8]], ∀ ys : List[Word[8]], ∀ a : Num, ∀ b : Num,
        #|  adler_chunk(APPEND(xs, ys), a, b) ==
        #|    adler_chunk(ys, FST(adler_chunk(xs, a, b)), SND(adler_chunk(xs, a, b)))
      ),
    ),
    seq([
      @lists.list_induct_tac,
      arw([
        @lists.thm("APPEND"),
        @logic.thm("adler_chunk"),
        @pair.thm("FST"),
        @pair.thm("SND"),
      ]),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "adler_nmax_bound",
    q(
      (
        #|∀ n : Num,
        #|  n <= 5552 →
        #|  65520 * (n + 1) + DIV(255 * n * (n + 1), 2) < 4294967296
      ),
    ),
    seq([
      @tactics.gen_tac,
      @tactics.disch_tac,
      have_q(
        q("DIV(255 * n * (n + 1), 2) <= DIV(255 * 5552 * (5552 + 1), 2)"),
        seq([
          @tactics.match_mp_tac(@arith.thm("DIV_MONO")),
          @tactics.match_mp_tac(@arith.thm("LE_MULT2")),
          @int.asm_arith_tac,
        ]),
      ),
      @tactics.pop_assum(th => @tactics.mp_tac(th)),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  lift_adler_lo()
  lift_adler_hi()
  lift_adler32_seed_update(
    doc="The unsigned seed is normalized even when xs is empty.",
  )
  let _ = lemma_q(
    "adler32_seed_one",
    q("∀ xs : List[Word[8]], adler32_seed_update(1, xs) == adler32(xs)"),
    seq([
      rw(["adler32_seed_update", "adler32", "adler_lo", "adler_hi"].map(thm)),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
  let small = [@arith.thm("MOD_LT_EQ"), arith_q(q("!(65521 == 0)"))]
  let _ = lemma_q(
    "adler_seed_bounds",
    q("∀ seed : Num, adler_lo(seed) < 65521 && adler_hi(seed) < 65521"),
    @simp.simp_tac(ths([thm("adler_lo"), thm("adler_hi")] + small)),
  )
  let bounded = lemma_q(
    "adler_reduced",
    q(
      (
        #|∀ xs : List[Word[8]], ∀ a : Num, ∀ b : Num,
        #|  a < 65521 && b < 65521 →
        #|  FST(adler_chunk(xs, a, b)) < 65521 && SND(adler_chunk(xs, a, b)) < 65521
      ),
    ),
    seq([
      @lists.list_induct_tac,
      rw([thm("adler_chunk"), @pair.thm("FST"), @pair.thm("SND")]),
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.asm_simp_tac(ths(small)),
    ]),
  )
  let unpack = lemma_q(
    "adler_unpack",
    q(
      (
        #|∀ a : Num, ∀ b : Num,
        #|  a < 65521 && b < 65521 →
        #|  adler_lo(65536 * b + a) == a && adler_hi(65536 * b + a) == b
      ),
    ),
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      have_q(q("a < 65536"), @int.asm_arith_tac),
      @simp.asm_simp_tac(
        ths(
          ["adler_lo", "adler_hi"].map(thm) +
          [
            @arith.thm("MOD_MULT_ADD"),
            @arith.thm("DIV_MULT_ADD"),
            arith_q(q("!(65536 == 0)")),
            @arith.thm("MOD_LT"),
            @arith.thm("DIV_LT"),
            @arith.thm("ADD_CLAUSES"),
          ],
        ),
      ),
    ]),
  )
  let _ = lemma_q(
    "adler32_seed_append",
    q(
      (
        #|∀ seed : Num, ∀ xs : List[Word[8]], ∀ ys : List[Word[8]],
        #|  adler32_seed_update(seed, APPEND(xs, ys)) ==
        #|    adler32_seed_update(adler32_seed_update(seed, xs), ys)
      ),
    ),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      mp_at(bounded, [q("xs"), q("adler_lo(seed)"), q("adler_hi(seed)")]),
      rw([thm("adler_seed_bounds")]),
      @tactics.disch_then(t => {
        rw([
          thm("adler32_seed_update"),
          thm("adler_chunk_append"),
          @drule.match_mp(unpack)(t),
        ])
      }),
    ]),
    kind="theorem",
  )
}
