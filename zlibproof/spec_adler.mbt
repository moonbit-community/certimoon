///|
fn define_adler() -> Unit raise {
  prim(
    "adler_chunk",
    (
      $|(adler_chunk : (\{bs}, Num, Num) -> (Num, Num))(NIL, a, b) == (a, b) &&
      #|adler_chunk(CONS(x, xs), a, b) ==
      #|  adler_chunk(xs, MOD(a + val(x), 65521), MOD(b + MOD(a + val(x), 65521), 65521))
    ),
    on="list",
  )
  def(
    "adler32", "adler32(xs) == 65536 * SND(adler_chunk(xs, 1, 0)) + FST(adler_chunk(xs, 1, 0))",
  )
  let _ = lemma(
    "adler_chunk_append",
    "∀ xs : \{bs}, ∀ ys : \{bs}, ∀ a : Num, ∀ b : Num, adler_chunk(APPEND(xs, ys), a, b) == adler_chunk(ys, FST(adler_chunk(xs, a, b)), SND(adler_chunk(xs, a, b)))",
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
  let _ = lemma(
    "adler_nmax_bound",
    "∀ n : Num, n <= 5552 → 65520 * (n + 1) + DIV(255 * n * (n + 1), 2) < 4294967296",
    seq([
      @tactics.gen_tac,
      @tactics.disch_tac,
      have(
        "DIV(255 * (n : Num) * (n + 1), 2) <= DIV(255 * 5552 * (5552 + 1), 2)",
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
}
