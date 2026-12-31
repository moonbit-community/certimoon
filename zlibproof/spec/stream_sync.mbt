// SyncFlush empty stored markers, flush-schedule budgets/inversion,
// and explicit 4 GiB+ gzip ISIZE wraparound theorems.

///|
fn stream_sync_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let w = @words.thm
  let app = @equal.gsym(l("APPEND_ASSOC"))

  // 1. Byte-aligned empty non-final stored sync marker (`00 00 ff ff`).
  lift_sync_marker(
    doc="The 5- or 6-byte non-final empty stored block emitted by SyncFlush: the carried bit-reservoir byte (plus one zero byte if more than 5 bits were carried), followed by LEN=0x0000 and NLEN=0xffff.",
  )
  let _ = lemma_q(
    "sync_marker_length",
    q(
      (
        #|∀ c : Num, ∀ r : Num,
        #|  LENGTH(sync_marker(c, r)) == 5 + (if 5 < r { 1 } else { 0 }) &&
        #|    5 <= LENGTH(sync_marker(c, r)) && LENGTH(sync_marker(c, r)) <= 6
      ),
    ),
    seq([
      gz_gen,
      cases_q(q("5 < r")),
      arw([thm("sync_marker"), l("LENGTH_APPEND"), l("LENGTH")]),
      @int.arith_tac,
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "sync_marker_suffix",
    q(
      (
        #|∀ c : Num, ∀ r : Num,
        #|  drop(LENGTH(sync_marker(c, r)) - 4, sync_marker(c, r)) ==
        #|    [(word(0) : Word[8]), word(0), word(255), word(255)]
      ),
    ),
    seq([
      gz_gen,
      cases_q(q("5 < r")),
      arw([thm("sync_marker"), l("APPEND"), l("LENGTH")]),
      store_calc,
      rw([arith_q(q("2 == SUC(1) && 1 == SUC(0)")), @wasm.thm("drop"), l("TL")]),
    ]),
    kind="theorem",
    doc="Every SyncFlush marker terminates with the exact four-byte RFC 1951 / Z_SYNC_FLUSH trailer 00 00 ff ff.",
  )

  // 2. 4 GiB+ gzip ISIZE wraparound theorems (arbitrary LENGTH(xs) >= 2^32).
  let _ = lemma_q(
    "gzip_isize_wrap_word",
    q(
      (
        #|∀ n : Num,
        #|  (word(n + 4294967296) : Word[32]) == word(n) &&
        #|    (word(MOD(n, 4294967296)) : Word[32]) == word(n) &&
        #|    (∀ k : Num, word_add((word(n) : Word[32]), word(k)) == word(n + k))
      ),
    ),
    seq([
      gz_gen,
      @tactics.thenl(
        @tactics.repeat_tac(@tactics.conj_tac),
        @list.List([
          seq([
            rw([@equal.gsym(w("VAL_EQ")), w("VAL_WORD"), w("DIMINDEX_32")]),
            store_calc,
            have_q(q("n + 4294967296 == 1 * 4294967296 + n"), @int.arith_tac),
            arw([a("MOD_MULT_ADD"), arith_q(q("!(4294967296 == 0)"))]),
          ]),
          seq([
            rw([@equal.gsym(w("VAL_EQ")), w("VAL_WORD"), w("DIMINDEX_32")]),
            store_calc,
            rw([a("MOD_MOD_REFL"), arith_q(q("!(4294967296 == 0)"))]),
          ]),
          seq([gz_gen, rw([w("WORD_ADD")])]),
        ]),
      ),
    ]),
    kind="theorem",
    doc="32-bit ISIZE wraps modulo 2^32 and accumulates additively across arbitrary 4 GiB+ stream lengths.",
  )
  let _ = lemma_q(
    "gzip_isize_wraparound",
    q(
      (
        #|∀ p : List[Word[8]], ∀ xs : List[Word[8]], ∀ z : List[Word[8]],
        #|  4294967296 <= LENGTH(xs) →
        #|  gzip_trailer(APPEND(p,
        #|    APPEND(APPEND(serialise_i32(crc32(xs)),
        #|    serialise_i32(word(MOD(LENGTH(xs), 4294967296)))), z)), xs, LENGTH(p)) ==
        #|    Ok(xs, LENGTH(p) + 8)
      ),
    ),
    seq([
      gz_strip,
      have_q(
        q("(word(MOD(LENGTH(xs), 4294967296)) : Word[32]) == word(LENGTH(xs))"),
        rw([thm("gzip_isize_wrap_word")]),
      ),
      arw([@equal.gsym(thm("store_gtail")), thm("store_crc_frame")]),
    ]),
    kind="theorem",
    doc="RFC 1952 gzip trailer verification accepts ISIZE = LENGTH(xs) mod 2^32 for payloads of 4 GiB and larger.",
  )
  let _ = lemma_q(
    "gzip_member_4gib_inverse",
    q(
      (
        #|∀ xs : List[Word[8]], ∀ w : List[Word[8]], ∀ z : List[Word[8]], ∀ cap : Num,
        #|  4294967296 <= LENGTH(xs) && standard_wire(NIL, xs, w) && LENGTH(xs) <= cap →
        #|  spec_gzip_member_into(APPEND(fast_gzip(xs, w), z), cap) ==
        #|    Ok(xs, LENGTH(fast_gzip(xs, w)))
      ),
    ),
    seq([
      gz_strip,
      @tactics.match_mp_tac(thm("deflate_standard_gzip_inverse")),
      arw([]),
    ]),
    kind="theorem",
    doc="Single-member gzip encoding and decoding invert exactly even when payload length exceeds 2^32 bytes.",
  )

  // 3. Flush-schedule budgets and suffix-parametric round-trip inversion.
  lift_sync_flat()
  lift_sync_flushes()
  lift_sync_deflate_bound(
    doc="Byte bound with explicit SyncFlush calls: each SyncFlush adds at most one early block boundary (6 B) and one empty stored sync marker (6 B).",
  )
  def_q(
    "stream_sync_payload",
    q(
      (
        #|stream_sync_payload((m : Num), (seed : List[Word[8]]), (xs : List[Word[8]]),
        #|  (flushes : Num), (w : List[Word[8]])) ==
        #|  (standard_wire(seed, xs, w) &&
        #|  LENGTH(w) <= sync_deflate_bound(LENGTH(xs), flushes, 0))
      ),
    ),
    doc="A SyncFlush-capable raw DEFLATE body: any valid sequence of stored, fixed, dynamic, and empty sync-marker blocks meeting the flush-adjusted byte bound.",
  )
  let _ = lemma_q(
    "sync_deflate_bound_zero",
    q(
      (
        #|∀ n : Num, ∀ overhead : Num,
        #|  sync_deflate_bound(n, 0, overhead) == deflate_bound(n, overhead)
      ),
    ),
    seq([rw([thm("sync_deflate_bound")]), @int.arith_tac]),
    kind="theorem",
  )
  let frame_defs = [
      "stream_frame", "stream_overhead", "fast_zlib", "fast_gzip", "store_ghead",
      "store_zhead", "store_be32", "store_gtail", "serialise_i32_length", "store_bound_extra",
      "sync_deflate_bound", "stream_sync_payload",
    ].map(thm) +
    [
      l("LENGTH_APPEND"),
      l("LENGTH"),
      @ind_types.thm("option_DISTINCT"),
      @equal.gsym(@ind_types.thm("option_DISTINCT")),
    ]
  let _ = lemma_q(
    "stream_sync_frame_bound",
    q(
      (
        #|∀ f : Num, ∀ m : Num, ∀ d : Option[List[Word[8]]], ∀ xs : List[Word[8]],
        #|∀ flushes : Num, ∀ w : List[Word[8]],
        #|  stream_sync_payload(m, stream_seed(f, d), xs, flushes, w) →
        #|  LENGTH(stream_frame(f, d, xs, w)) <= sync_deflate_bound(LENGTH(xs), flushes,
        #|    stream_overhead(f, d))
      ),
    ),
    seq([
      gz_strip,
      @quote.with_inst(@ind_types.cases("option"), [q("d")], t0 => {
        @tactics.struct_cases_tac(t0)
      }),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      rw(frame_defs),
      gz_split(frame_defs),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "stream_sync_frame_inverse",
    q(
      (
        #|∀ f : Num, ∀ m : Num, ∀ d : Option[List[Word[8]]], ∀ xs : List[Word[8]],
        #|∀ flushes : Num, ∀ w : List[Word[8]],
        #|  f <= 2 && stream_sync_payload(m, stream_seed(f, d), xs, flushes, w) →
        #|    (∀ z : List[Word[8]], ∀ limit : Num, LENGTH(xs) <= limit →
        #|    (if f ==
        #|    0 { spec_flate_dict_into(fast_seed(d), APPEND(stream_frame(f, d, xs, w), z),
        #|    limit) } else if f ==
        #|    1 { spec_zlib_dict_into(d, APPEND(stream_frame(f, d, xs, w), z),
        #|    limit) } else { spec_gzip_member_into(APPEND(stream_frame(f, d, xs, w), z),
        #|    limit) }) == Ok(xs, LENGTH(stream_frame(f, d, xs, w))))
      ),
    ),
    seq([
      gz_strip,
      @tactics.rule_assum_tac(
        @simp.rewrite_rule(ths([thm("stream_sync_payload")])),
      ),
      @logic.split_conjs(),
      cases_q(q("f == 0")),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      cases_q(q("f == 1")),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      cases_q(q("f == 2")),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      undisch_q(q("standard_wire(stream_seed(f, d), xs, w)")),
      arw([thm("stream_frame"), thm("stream_seed")]),
      store_calc,
      rw([]),
      @tactics.disch_tac,
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([
              @tactics.match_mp_tac(thm("deflate_standard_raw_inverse")),
              arw([]),
            ]),
          ),
          @logic.solve(
            seq([
              @tactics.match_mp_tac(thm("deflate_standard_zlib_inverse")),
              arw([]),
            ]),
          ),
          @logic.solve(
            seq([
              @tactics.match_mp_tac(thm("deflate_standard_gzip_inverse")),
              arw([]),
            ]),
          ),
        ]),
      ),
    ]),
    kind="theorem",
    doc="Every SyncFlush-capable framed stream decodes to the exact input and stops at the exact member boundary for any trailing suffix.",
  )
  // Silence unused binding warnings
  ignore(app)
}
