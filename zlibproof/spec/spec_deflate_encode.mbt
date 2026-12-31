// A fuel of k describes k non-final blocks and exactly one final block.
// The final payload can be empty only when the entire input is empty.

///|
fn define_store() -> Unit raise {
  lift_deflate_bound()
  lift_store_extra()
  lift_store_le16()
  lift_store_header()
  lift_store_block()
  prim_q(
    "store_stream",
    q(
      (
        #|store_stream(0, xs) == store_block(1, xs) &&
        #|store_stream(SUC(k), xs) ==
        #|  APPEND(store_block(0, take(32768, xs)), store_stream(k, drop(32768, xs)))
      ),
    ),
  )
  def_q(
    "spec_store_blocks",
    q(
      (
        #|spec_store_blocks((xs : List[Word[8]])) == store_stream(store_extra(LENGTH(xs)), xs)
      ),
    ),
  )
  def_q(
    "spec_deflate_raw_store",
    q("spec_deflate_raw_store(xs) == spec_store_blocks(xs)"),
  )
  lift_store_be32()
  lift_store_zhead()
  lift_store_ghead()
  def_q(
    "store_gtail",
    q(
      (
        #|store_gtail(xs) == APPEND(serialise_i32(crc32(xs)), serialise_i32(word(LENGTH(xs))))
      ),
    ),
  )
  def_q(
    "spec_zlib_deflate_store",
    q(
      (
        #|spec_zlib_deflate_store(d, xs) ==
        #|  APPEND(store_zhead(d), APPEND(spec_store_blocks(xs), store_be32(adler32(xs))))
      ),
    ),
  )
  def_q(
    "spec_gzip_deflate_store",
    q(
      (
        #|spec_gzip_deflate_store(xs) ==
        #|  APPEND(store_ghead, APPEND(spec_store_blocks(xs), store_gtail(xs)))
      ),
    ),
  )
  // FST counts committed input. SND is exactly the visible prefix. The
  // wrapper commits the header and trailer as separate transactions.
  lift_store_add()
  prim_q(
    "store_fit",
    q(
      (
        #|(store_fit : (Num, List[Word[8]], Num) -> (Num, List[Word[8]]))(0, xs, cap) ==
        #|  (if LENGTH(xs) + 5 <= cap { (LENGTH(xs), store_block(1, xs)) } else { (0, NIL) }) &&
        #|store_fit(SUC(k), xs, cap) ==
        #|  (if 32773 <= cap {
        #|     store_add(32768, store_block(0, take(32768, xs)),
        #|       store_fit(k, drop(32768, xs), cap - 32773))
        #|   } else { (0, NIL) })
      ),
    ),
  )
  def_q(
    "store_prefix",
    q(
      (
        #|store_prefix((xs : List[Word[8]]), cap) ==
        #|  store_fit(store_extra(LENGTH(xs)), xs, cap)
      ),
    ),
  )
  def_q(
    "store_commit",
    q(
      (
        #|store_commit((head : List[Word[8]]), xs, (tail : List[Word[8]]), cap) ==
        #|  (if LENGTH(head) > cap { (0, NIL) }
        #|   else if LENGTH(head) + LENGTH(spec_store_blocks(xs)) + LENGTH(tail) <= cap {
        #|     (LENGTH(xs), APPEND(head, APPEND(spec_store_blocks(xs), tail)))
        #|   } else { store_add(0, head, store_prefix(xs, cap - LENGTH(head))) })
      ),
    ),
    doc="OutputFull leaves the largest prefix of complete header, block and trailer transactions. Even with no room for the final trailer, all fitting blocks are committed.",
  )
}

///|
fn store_lengths() -> Unit raise {
  let len = @lists.thm("LENGTH")
  let app = @lists.thm("LENGTH_APPEND")
  let add = @arith.thm("ADD_CLAUSES")
  let _ = lemma_q(
    "store_header_length",
    q("∀ b : Num, ∀ n : Num, LENGTH(store_header(b, n)) == 5"),
    seq([rw([thm("store_header"), thm("store_le16"), len, app]), @int.arith_tac]),
  )
  let _ = lemma_q(
    "store_block_length",
    q(
      "∀ b : Num, ∀ xs : List[Word[8]], LENGTH(store_block(b, xs)) == LENGTH(xs) + 5",
    ),
    seq([
      rw([thm("store_block"), app, thm("store_header_length")]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma_q(
    "store_bound_extra",
    q(
      "∀ n : Num, ∀ f : Num, deflate_bound(n, f) == n + 5 * (store_extra(n) + 1) + f",
    ),
    seq([
      gz_gen,
      rw([thm("deflate_bound"), thm("store_extra")]),
      @class.cond_cases_tac,
      @tactics.try_tac(
        @logic.solve(
          seq([arw([]), @tactics.conv_tac(@calc_num.num_reduce_conv), rw([])]),
        ),
      ),
      have_q(q("n + 32767 == 32768 * 1 + (n - 1)"), @int.asm_arith_tac),
      @simp.asm_simp_tac(
        ths([@arith.thm("DIV_MULT_ADD"), arith_q(q("!(32768 == 0)"))]),
      ),
      @int.arith_tac,
    ]),
  )
  let _ = lemma_q(
    "store_extra_range",
    q(
      (
        #|∀ n : Num,
        #|  32768 * store_extra(n) <= n && n <= 32768 * (store_extra(n) + 1) &&
        #|    (store_extra(n) == 0 || 32768 * store_extra(n) < n)
      ),
    ),
    seq([
      gz_gen,
      rw([thm("store_extra")]),
      mp_at(@arith.thm("DIVISION"), [q("n - 1"), q("32768")]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma_q(
    "store_stream_length",
    q(
      (
        #|∀ k : Num, ∀ xs : List[Word[8]],
        #|  32768 * k <= LENGTH(xs) →
        #|  LENGTH(store_stream(k, xs)) == LENGTH(xs) + 5 * (k + 1)
      ),
    ),
    seq([
      @nums.induct_tac,
      rw([thm("store_stream"), thm("store_block_length"), app]),
      @tactics.try_tac(@logic.solve(@int.arith_tac)),
      gz_strip,
      have_q(
        q("32768 <= LENGTH(xs) && 32768 * k <= LENGTH(drop(32768, xs))"),
        seq([rw([thm("length_drop")]), @int.asm_arith_tac]),
      ),
      @logic.split_conjs(),
      @simp.asm_simp_tac(ths([thm("length_take")])),
      rw([thm("length_drop")]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma_q(
    "store_blocks_length",
    q(
      (
        #|∀ xs : List[Word[8]],
        #|  LENGTH(spec_store_blocks(xs)) == LENGTH(xs) + 5 * (store_extra(LENGTH(xs)) + 1)
      ),
    ),
    seq([
      gz_gen,
      rw([thm("spec_store_blocks")]),
      @tactics.match_mp_tac(thm("store_stream_length")),
      rw([thm("store_extra_range")]),
    ]),
  )
  for
    (tag, stmt) in [
      (
        "raw",
        q(
          (
            #|∀ xs : List[Word[8]],
            #|  LENGTH(spec_deflate_raw_store(xs)) == deflate_bound(LENGTH(xs), 0)
          ),
        ),
      ),
      (
        "zlib",
        q(
          (
            #|∀ xs : List[Word[8]],
            #|  LENGTH(spec_zlib_deflate_store(NONE, xs)) == deflate_bound(LENGTH(xs), 6)
          ),
        ),
      ),
      (
        "dict",
        q(
          (
            #|∀ d : List[Word[8]], ∀ xs : List[Word[8]],
            #|  LENGTH(spec_zlib_deflate_store(SOME(d), xs)) == deflate_bound(LENGTH(xs), 10)
          ),
        ),
      ),
      (
        "gzip",
        q(
          (
            #|∀ xs : List[Word[8]],
            #|  LENGTH(spec_gzip_deflate_store(xs)) == deflate_bound(LENGTH(xs), 18)
          ),
        ),
      ),
    ] {
    let _ = lemma_q(
      "deflate_store_" + tag + "_length",
      stmt,
      seq([
        rw(
          [
            "spec_deflate_raw_store", "spec_zlib_deflate_store", "spec_gzip_deflate_store",
            "store_zhead", "store_ghead", "store_gtail", "store_be32", "serialise_i32_length",
            "store_blocks_length", "store_bound_extra",
          ].map(thm) +
          [app, len, add],
        ),
        @int.arith_tac,
      ]),
      kind="theorem",
    )
  }
}
