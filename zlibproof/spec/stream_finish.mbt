///|
fn stream_finish_rules() -> Unit raise {
  lift_stream_call_bound()
  let proof = lemma_q(
    "stream_chunks_inverse",
    q(
      (
        #|∀ f : Num, ∀ m : Num, ∀ d : Option[List[Word[8]]], ∀ cs : List[List[Word[8]]],
        #|  ∀ caps : (Num) -> Num, ∀ u : (Num) -> Num, ∀ v : (Num) -> Num,
        #|    ∀ w : List[Word[8]], f <= 2 && m <= 2 && (∀ j : Num, 0 < caps(j)) &&
        #|    stream_payload(m, stream_seed(f, d), stream_flat(cs), w) →
        #|    LENGTH(stream_frame(f, d, stream_flat(cs),
        #|    w)) <= deflate_bound(LENGTH(stream_flat(cs)), stream_overhead(f, d)) &&
        #|    (∃ steps : Num, stream_drive(stream_call_bound(cs, stream_overhead(f, d)), cs,
        #|    stream_frame(f, d, stream_flat(cs), w), caps, u, v, 0) ==
        #|    (stream_flat(cs), stream_frame(f, d, stream_flat(cs), w), steps) && 0 < steps &&
        #|    steps <= stream_call_bound(cs, stream_overhead(f, d))) &&
        #|    (∀ z : List[Word[8]], ∀ limit : Num, LENGTH(stream_flat(cs)) <= limit →
        #|    (if f ==
        #|    0 {spec_flate_dict_into(fast_seed(d),
        #|    APPEND(stream_frame(f, d, stream_flat(cs), w), z), limit)} else if f ==
        #|    1 {spec_zlib_dict_into(d, APPEND(stream_frame(f, d, stream_flat(cs), w), z),
        #|    limit)} else {spec_gzip_member_into(APPEND(stream_frame(f, d, stream_flat(cs),
        #|    w), z), limit)}) ==
        #|    Ok(stream_flat(cs), LENGTH(stream_frame(f, d, stream_flat(cs), w))))
      ),
    ),
    seq([
      gz_gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      fixed_fact(
        "stream_frame_bound",
        [q("f"), q("m"), q("d"), q("stream_flat(cs)"), q("w")],
        arw([]),
      ),
      mp_at(thm("stream_frame_inverse"), [
        q("f"),
        q("m"),
        q("d"),
        q("stream_flat(cs)"),
        q("w"),
      ]),
      arw([]),
      @tactics.disch_then(t => rw([t])),
      @tactics.match_mp_tac(thm("stream_driver_termination")),
      arw([thm("stream_call_bound")]),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
    doc="For every valid block witness and every schedule, all input chunks and all wire bytes are accounted for. Decoding stops at exactly the member boundary for any trailing bytes.",
  )
  let _ = lemma_q(
    "stream_chunks_exist",
    q(
      (
        #|∀ f : Num, ∀ m : Num, ∀ d : Option[List[Word[8]]], ∀ cs : List[List[Word[8]]],
        #|  ∀ caps : (Num) -> Num, ∀ u : (Num) -> Num, ∀ v : (Num) -> Num, f <= 2 && m <= 2 &&
        #|    (∀ j : Num, 0 < caps(j)) →
        #|    (∃ w : List[Word[8]],
        #|    stream_payload(m, stream_seed(f, d), stream_flat(cs), w) &&
        #|    LENGTH(stream_frame(f, d, stream_flat(cs),
        #|    w)) <= deflate_bound(LENGTH(stream_flat(cs)), stream_overhead(f, d)) &&
        #|    (∃ steps : Num, stream_drive(stream_call_bound(cs, stream_overhead(f, d)), cs,
        #|    stream_frame(f, d, stream_flat(cs), w), caps, u, v, 0) ==
        #|    (stream_flat(cs), stream_frame(f, d, stream_flat(cs), w), steps) && 0 < steps &&
        #|    steps <= stream_call_bound(cs, stream_overhead(f, d))) &&
        #|    (∀ z : List[Word[8]], ∀ limit : Num, LENGTH(stream_flat(cs)) <= limit →
        #|    (if f ==
        #|    0 {spec_flate_dict_into(fast_seed(d),
        #|    APPEND(stream_frame(f, d, stream_flat(cs), w), z), limit)} else if f ==
        #|    1 {spec_zlib_dict_into(d, APPEND(stream_frame(f, d, stream_flat(cs), w), z),
        #|    limit)} else {spec_gzip_member_into(APPEND(stream_frame(f, d, stream_flat(cs),
        #|    w), z), limit)}) ==
        #|    Ok(stream_flat(cs), LENGTH(stream_frame(f, d, stream_flat(cs), w)))))
      ),
    ),
    seq([
      gz_gen,
      @tactics.disch_tac,
      exists_q(q("spec_store_blocks(stream_flat(cs))")),
      mp_at(proof, [
        q("f"),
        q("m"),
        q("d"),
        q("cs"),
        q("(caps : (Num) -> Num)"),
        q("(u : (Num) -> Num)"),
        q("(v : (Num) -> Num)"),
        q("spec_store_blocks(stream_flat(cs))"),
      ]),
      arw([thm("stream_payload")]),
    ]),
    kind="theorem",
    doc="The stored fallback is always a legal choice. The preceding universal result also covers mixed fixed and dynamic paths.",
  )
}
