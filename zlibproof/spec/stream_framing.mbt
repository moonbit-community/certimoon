// The wire witness covers the body only. It describes the decoder path
// through each field, without mentioning the decoder result. The budget
// is indexed by block prices, independently of the output schedule.

///|
fn stream_frame_rules() -> Unit raise {
  let l = @lists.thm
  lift_stream_seed()
  def_q(
    "stream_frame",
    q(
      (
        #|stream_frame((f : Num), d, xs, (w : List[Word[8]])) ==
        #|  (if f == 0 { w } else if f == 1 { fast_zlib(d, xs, w) } else { fast_gzip(xs, w) })
      ),
    ),
  )
  lift_stream_overhead()
  def_q(
    "stream_payload",
    q(
      (
        #|stream_payload((m : Num), (seed : List[Word[8]]), xs, w) ==
        #|  (w == spec_store_blocks(xs) ||
        #|  (((m == 1 && fast_wire(seed, xs, w)) || (m == 2 && standard_wire(seed, xs, w))) &&
        #|  (∃ prices : (Num) -> Num,
        #|  LENGTH(w) <= fast_budget(store_extra(LENGTH(xs)), LENGTH(xs), prices, 0, 0))))
      ),
    ),
  )
  let _ = lemma_q(
    "stream_payload_bound",
    q(
      (
        #|∀ m : Num, ∀ seed : List[Word[8]], ∀ xs : List[Word[8]], ∀ w : List[Word[8]],
        #|  stream_payload(m, seed, xs, w) →
        #|  LENGTH(w) <= deflate_bound(LENGTH(xs), 0)
      ),
    ),
    @tactics.thenl(
      seq([rw([thm("stream_payload")]), gz_strip]),
      @list.List(
        [
          seq([
            arw([thm("store_blocks_length"), thm("store_bound_extra")]),
            @int.arith_tac,
          ]),
          ..Array::make(
            2,
            seq([
              mp_at(thm("fast_deflate_bound"), [
                q("LENGTH(xs)"),
                q("(prices : (Num) -> Num)"),
                q("0"),
                q("0"),
              ]),
              rw([@arith.thm("ADD_CLAUSES")]),
              @int.asm_arith_tac,
            ]),
          ),
        ],
      ),
    ),
  )
  let fcases = seq([
    cases_q(q("f == 0")),
    @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
  ])
  let frame_defs = [
      "stream_frame", "stream_overhead", "fast_zlib", "fast_gzip", "store_ghead",
      "store_zhead", "store_be32", "store_gtail", "serialise_i32_length", "store_bound_extra",
    ].map(thm) +
    [
      l("LENGTH_APPEND"),
      l("LENGTH"),
      @ind_types.thm("option_DISTINCT"),
      @equal.gsym(@ind_types.thm("option_DISTINCT")),
    ]
  let _ = lemma_q(
    "stream_frame_bound",
    q(
      (
        #|∀ f : Num, ∀ m : Num, ∀ d : Option[List[Word[8]]], ∀ xs : List[Word[8]],
        #|∀ w : List[Word[8]],
        #|  stream_payload(m, stream_seed(f, d), xs, w) →
        #|  LENGTH(stream_frame(f, d, xs, w)) <= deflate_bound(LENGTH(xs),
        #|    stream_overhead(f, d))
      ),
    ),
    seq([
      gz_strip,
      fixed_fact(
        "stream_payload_bound",
        [q("m"), q("stream_seed(f, d)"), q("xs"), q("w")],
        arw([]),
      ),
      @quote.with_inst(@ind_types.cases("option"), [q("d")], t0 => {
        @tactics.struct_cases_tac(t0)
      }),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      rw(frame_defs),
      gz_split(frame_defs),
      @int.asm_arith_tac,
    ]),
  )
  let terms = [
    (
      "raw",
      q(
        (
          #|∀ seed : List[Word[8]], ∀ m : Num, ∀ xs : List[Word[8]], ∀ w : List[Word[8]],
          #|  stream_payload(m, seed, xs, w) →
          #|    (∀ z : List[Word[8]], ∀ limit : Num, LENGTH(xs) <= limit →
          #|    spec_flate_dict_into(seed, APPEND(w, z), limit) == Ok(xs, LENGTH(w)))
        ),
      ),
      [q("fast_seed(d)"), q("m"), q("xs"), q("w")],
    ),
    (
      "zlib",
      q(
        (
          #|∀ d : Option[List[Word[8]]], ∀ m : Num, ∀ xs : List[Word[8]], ∀ w : List[Word[8]],
          #|  stream_payload(m, fast_seed(d), xs, w) →
          #|    (∀ z : List[Word[8]], ∀ limit : Num, LENGTH(xs) <= limit →
          #|    spec_zlib_dict_into(d, APPEND(fast_zlib(d, xs, w), z), limit) ==
          #|    Ok(xs, LENGTH(fast_zlib(d, xs, w))))
        ),
      ),
      [q("d"), q("m"), q("xs"), q("w")],
    ),
    (
      "gzip",
      q(
        (
          #|∀ m : Num, ∀ xs : List[Word[8]], ∀ w : List[Word[8]],
          #|  stream_payload(m, NIL, xs, w) →
          #|    (∀ z : List[Word[8]], ∀ limit : Num, LENGTH(xs) <= limit →
          #|    spec_gzip_member_into(APPEND(fast_gzip(xs, w), z), limit) ==
          #|    Ok(xs, LENGTH(fast_gzip(xs, w))))
        ),
      ),
      [q("m"), q("xs"), q("w")],
    ),
  ]
  for (tag, stmt, _) in terms {
    let store = thm("deflate_store_" + tag + "_inverse")
    let expand = [
      "spec_deflate_raw_store", "spec_zlib_deflate_store", "spec_gzip_deflate_store",
      "fast_zlib", "fast_gzip",
    ].map(thm)
    let _ = lemma_q(
      "stream_" + tag + "_inverse",
      stmt,
      @tactics.thenl(
        seq([rw([thm("stream_payload")]), gz_strip]),
        @list.List([
          seq([
            arw(expand),
            @tactics.match_mp_tac(@simp.rewrite_rule(ths(expand))(store)),
            arw([]),
          ]),
          seq([
            @tactics.match_mp_tac(thm("deflate_fast_" + tag + "_inverse")),
            arw([]),
          ]),
          seq([
            @tactics.match_mp_tac(thm("deflate_standard_" + tag + "_inverse")),
            arw([]),
          ]),
        ]),
      ),
      kind="theorem",
    )
  }
  let _ = lemma_q(
    "stream_frame_inverse",
    q(
      (
        #|∀ f : Num, ∀ m : Num, ∀ d : Option[List[Word[8]]], ∀ xs : List[Word[8]],
        #|∀ w : List[Word[8]],
        #|  f <= 2 && stream_payload(m, stream_seed(f, d), xs, w) →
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
      fcases,
      cases_q(q("f == 1")),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      cases_q(q("f == 2")),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      undisch_q(q("stream_payload(m, stream_seed(f, d), xs, w)")),
      arw([thm("stream_frame"), thm("stream_seed")]),
      store_calc,
      rw([]),
      @tactics.disch_tac,
      @tactics.first(
        @list.List(
          terms.map(t => {
            @logic.solve(
              seq([
                mp_at(thm("stream_" + t.0 + "_inverse"), t.2),
                arw([]),
                @tactics.disch_then(th => @tactics.match_mp_tac(th)),
                arw([]),
              ]),
            )
          }),
        ),
      ),
    ]),
    kind="theorem",
  )
}
