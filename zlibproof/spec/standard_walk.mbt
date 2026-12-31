// A valid output describes its source bytes in forward order. Intermediate
// commands must stay within the bit and source bounds of this particular
// member. The last command ends the member without consuming the suffix.

///|
fn standard_walk_rules() -> Unit raise {
  let l = @lists.thm
  def_q(
    "standard_range",
    q(
      (
        #|standard_range(input, seed, (xs : List[Word[8]]), s, stop, t) ==
        #|  (standard_emit(input, seed, s, stop, t) && cursor(s) < cursor(t) &&
        #|  cursor(t) <= 8 * LENGTH(input) && produced(s) <= produced(t) &&
        #|  produced(t) <= LENGTH(xs))
      ),
    ),
  )
  let _ = lemma_q(
    "standard_commit",
    q(
      (
        #|∀ input : List[Word[8]], ∀ seed : List[Word[8]], ∀ xs : List[Word[8]],
        #|∀ s : ZState, ∀ stop : Bool, ∀ t : ZState, ∀ cap : Num,
        #|  standard_range(input, seed, xs, s, stop, t) && LENGTH(xs) <= cap →
        #|  seed_step(seed, SOME(cap), 32768, input, s) ==
        #|    (if stop { Halt(Ok(REVERSE(history(t)), cursor(t))) } else { Next(t) })
      ),
    ),
    seq([
      rw([thm("standard_range")]),
      gz_strip,
      have_q(q("produced(t) <= cap"), @int.asm_arith_tac),
      rw([thm("seed_step")]),
      store_simp([thm("standard_emit_inverse")]),
      arw([
        @pair.thm("FST"),
        @pair.thm("SND"),
        thm("commit_command"),
        thm("advances"),
        thm("within_limit"),
      ]),
    ]),
  )
  prim_q(
    "standard_path",
    q(
      (
        #|standard_path(0, input, seed, xs, s, q) ==
        #|  standard_range(input, seed, xs, s, true, ZState(q, REVERSE(xs), Header)) &&
        #|  standard_path(SUC(k), input, seed, xs, s, q) ==
        #|  (∃ t : ZState, standard_range(input, seed, xs, s, false, t) &&
        #|  standard_path(k, input, seed, xs, t, q))
      ),
    ),
  )
  let _ = lemma_q(
    "standard_walk",
    q(
      (
        #|∀ k : Num, ∀ input : List[Word[8]], ∀ seed : List[Word[8]], ∀ xs : List[Word[8]],
        #|∀ s : ZState, ∀ q : Num, ∀ cap : Num, ∀ r : Num,
        #|  standard_path(k, input, seed, xs, s, q) && LENGTH(xs) <= cap →
        #|  seed_walk(SUC(k + r), seed, SOME(cap), 32768, input, s) == Ok(xs, q)
      ),
    ),
    @tactics.thenl(
      seq([
        @nums.induct_tac,
        rw([thm("standard_path"), @arith.thm("ADD_CLAUSES")]),
        gz_strip,
        @simp.once_rewrite_tac(ths([thm("seed_walk")])),
      ]),
      @list.List([
        seq([
          fixed_fact(
            "standard_commit",
            [
              q("input"),
              q("seed"),
              q("xs"),
              q("s"),
              q("true"),
              q("ZState(q, REVERSE(xs), Header)"),
              q("cap"),
            ],
            arw([]),
          ),
          arw([
            thm("resume_walk"),
            thm("history"),
            thm("cursor"),
            l("REVERSE_REVERSE"),
          ]),
        ]),
        seq([
          fixed_fact(
            "standard_commit",
            [
              q("input"),
              q("seed"),
              q("xs"),
              q("s"),
              q("false"),
              q("t"),
              q("cap"),
            ],
            arw([]),
          ),
          arw([thm("resume_walk")]),
          store_simp([]),
        ]),
      ]),
    ),
    kind="theorem",
  )
}

///|
fn standard_inflate_rules() -> Unit raise {
  let l = @lists.thm
  def_q(
    "standard_wire",
    q(
      (
        #|standard_wire(seed, xs, w) ==
        #|  (∀ p : List[Word[8]], ∀ z : List[Word[8]], ∃ k : Num, ∃ q : Num,
        #|  k <= 8 * LENGTH(w) && DIV(q + 7, 8) == LENGTH(p) + LENGTH(w) &&
        #|  standard_path(k, APPEND((p : List[Word[8]]),
        #|  APPEND((w : List[Word[8]]), (z : List[Word[8]]))), seed, xs,
        #|  initial_state(8 * LENGTH((p : List[Word[8]]))), q))
      ),
    ),
    doc="A forward description of a complete member by its encoded fields at any byte-aligned embedding.",
  )
  let _ = lemma_q(
    "standard_inflate",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ xs : List[Word[8]], ∀ w : List[Word[8]],
        #|∀ p : List[Word[8]], ∀ z : List[Word[8]], ∀ cap : Num,
        #|  standard_wire(seed, xs, w) && LENGTH(xs) <= cap →
        #|    (∃ q : Num, inflate_raw_seeded(seed, SOME(cap), 32768, APPEND(p, APPEND(w, z)),
        #|    8 * LENGTH(p)) == Ok(xs, q) && DIV(q + 7, 8) == LENGTH(p) + LENGTH(w))
      ),
    ),
    seq([
      rw([thm("standard_wire")]),
      gz_strip,
      @tactics.first_x_assum(t => mp_at(t, [q("p"), q("z")])),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      exists_q(q("q")),
      mp_at(thm("standard_walk"), [
        q("k"),
        q("APPEND(p, APPEND(w, z))"),
        q("seed"),
        q("xs"),
        q("initial_state(8 * LENGTH(p))"),
        q("q"),
        q("cap"),
        q("8 * LENGTH(APPEND(p, APPEND(w, z))) - 8 * LENGTH(p) - k"),
      ]),
      have_q(
        q(
          (
            #|k + (8 * LENGTH(APPEND(p, APPEND(w, z))) - 8 * LENGTH(p) - k) ==
            #|  8 * LENGTH(APPEND(p, APPEND(w, z))) - 8 * LENGTH(p)
          ),
        ),
        seq([rw([l("LENGTH_APPEND")]), @int.asm_arith_tac]),
      ),
      arw([
        thm("inflate_raw_seeded"),
        arith_q(q("∀ n : Num, 1 + n == SUC(n)")),
      ]),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "standard_finish",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ xs : List[Word[8]], ∀ w : List[Word[8]],
        #|∀ p : List[Word[8]], ∀ z : List[Word[8]], ∀ cap : Num,
        #|  standard_wire(seed, xs, w) && LENGTH(xs) <= cap →
        #|  finish_flate(inflate_raw_seeded(seed, SOME(cap), 32768, APPEND(p, APPEND(w, z)),
        #|    8 * LENGTH(p))) == Ok(xs, LENGTH(p) + LENGTH(w))
      ),
    ),
    seq([
      gz_strip,
      fixed_fact(
        "standard_inflate",
        [q("seed"), q("xs"), q("w"), q("p"), q("z"), q("cap")],
        arw([]),
      ),
      arw([thm("finish_flate")]),
    ]),
  )
}

///|
fn standard_framing_rules() -> Unit raise {
  let l = @lists.thm
  let app = @equal.gsym(l("APPEND_ASSOC"))
  let _ = lemma_q(
    "deflate_standard_raw_inverse",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ xs : List[Word[8]], ∀ w : List[Word[8]],
        #|∀ z : List[Word[8]], ∀ cap : Num,
        #|  standard_wire(seed, xs, w) && LENGTH(xs) <= cap →
        #|  spec_flate_dict_into(seed, APPEND(w, z), cap) == Ok(xs, LENGTH(w))
      ),
    ),
    seq([
      gz_strip,
      mp_at(thm("standard_finish"), [
        q("seed"),
        q("xs"),
        q("w"),
        q("(NIL : List[Word[8]])"),
        q("z"),
        q("cap"),
      ]),
      arw([
        thm("spec_flate_dict_into"),
        l("LENGTH"),
        l("APPEND"),
        @arith.thm("ADD_CLAUSES"),
        @arith.thm("MULT_CLAUSES"),
      ]),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "deflate_standard_flate_inverse",
    q(
      (
        #|∀ xs : List[Word[8]], ∀ w : List[Word[8]], ∀ z : List[Word[8]], ∀ cap : Num,
        #|  standard_wire(NIL, xs, w) && LENGTH(xs) <= cap →
        #|  spec_flate_into(APPEND(w, z), cap) == Ok(xs, LENGTH(w))
      ),
    ),
    seq([
      gz_strip,
      rw([@equal.gsym(thm("spec_flate_dict_empty"))]),
      @tactics.match_mp_tac(thm("deflate_standard_raw_inverse")),
      arw([]),
    ]),
    kind="theorem",
  )
  for
    (tag, h, stmt, run_args, check_args) in [
      (
        "plain",
        2,
        q(
          (
            #|∀ xs : List[Word[8]], ∀ w : List[Word[8]], ∀ z : List[Word[8]], ∀ cap : Num,
            #|  standard_wire((NIL : List[Word[8]]), xs, w) && LENGTH(xs) <= cap →
            #|  spec_zlib_dict_into(NONE, APPEND(fast_zlib(NONE, xs, w), z), cap) ==
            #|    Ok(xs, LENGTH(fast_zlib(NONE, xs, w)))
          ),
        ),
        [
          q("(NIL : List[Word[8]])"),
          q("xs"),
          q("w"),
          q("store_zhead(NONE)"),
          q("APPEND(store_be32(adler32(xs)), z)"),
          q("cap"),
        ],
        [q("APPEND(store_zhead(NONE), w)"), q("xs"), q("z")],
      ),
      (
        "preset",
        6,
        q(
          (
            #|∀ d : List[Word[8]], ∀ xs : List[Word[8]], ∀ w : List[Word[8]],
            #|∀ z : List[Word[8]], ∀ cap : Num,
            #|  standard_wire(d, xs, w) && LENGTH(xs) <= cap →
            #|  spec_zlib_dict_into(SOME(d), APPEND(fast_zlib(SOME(d), xs, w), z), cap) ==
            #|    Ok(xs, LENGTH(fast_zlib(SOME(d), xs, w)))
          ),
        ),
        [
          q("d"),
          q("xs"),
          q("w"),
          q("store_zhead(SOME(d))"),
          q("APPEND(store_be32(adler32(xs)), z)"),
          q("cap"),
        ],
        [q("APPEND(store_zhead(SOME(d)), w)"), q("xs"), q("z")],
      ),
      (
        "gzip",
        10,
        q(
          (
            #|∀ xs : List[Word[8]], ∀ w : List[Word[8]], ∀ z : List[Word[8]], ∀ cap : Num,
            #|  standard_wire((NIL : List[Word[8]]), xs, w) && LENGTH(xs) <= cap →
            #|  spec_gzip_member_into(APPEND(fast_gzip(xs, w), z), cap) ==
            #|    Ok(xs, LENGTH(fast_gzip(xs, w)))
          ),
        ),
        [
          q("(NIL : List[Word[8]])"),
          q("xs"),
          q("w"),
          q("store_ghead"),
          q("APPEND(store_gtail(xs), z)"),
          q("cap"),
        ],
        [q("APPEND(store_ghead, w)"), q("xs"), q("z")],
      ),
    ] {
    let gzip = h == 10
    let header = thm(
      match h {
        2 => "store_zhead_2"
        6 => "store_zhead_6"
        _ => "store_gheader"
      },
    )
    let run = mp_at(thm("standard_finish"), run_args)
    let check = thm(if gzip { "store_crc_frame" } else { "store_check_adler" })
    let bounds = [
      arith_q(q("8 * 2 == 16 && 8 * 6 == 48 && 8 * 10 == 80")),
      app,
      l("LENGTH_APPEND"),
      header,
      thm("store_be32_length"),
      thm("store_gtail_length"),
      thm("inflate_raw_seeded_empty"),
    ]
    let defs = [
      "fast_zlib", "fast_gzip", "spec_zlib_dict_into", "dict_request", "dict_payload",
      "finish_dict", "check_dict_trailer", "store_dictid", "spec_gzip_member_into",
      "gzip_member_at", "gzip_body", "gzip_finish",
    ].map(thm)
    let name = if gzip {
      "deflate_standard_gzip_inverse"
    } else {
      "standard_zlib_" + tag
    }
    let _ = lemma_q(
      name,
      stmt,
      seq([
        gz_strip,
        run,
        arw(bounds),
        @tactics.disch_then(t => {
          @quote.with_inst(check, check_args, checker => {
            rw(
              defs +
              bounds +
              [
                t,
                @simp.rewrite_rule(ths(bounds))(checker),
                arith_q(q("∀ i : Num, ∀ z : Num, !(6 + (i + (4 + z)) < 6)")),
              ],
            )
          })
        }),
        gz_split([]),
        @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
        @tactics.ap_term_tac,
        @int.asm_arith_tac,
      ]),
      kind=if gzip { "theorem" } else { "lemma" },
    )
  }
  let _ = lemma_q(
    "deflate_standard_zlib_inverse",
    q(
      (
        #|∀ d : Option[List[Word[8]]], ∀ xs : List[Word[8]], ∀ w : List[Word[8]],
        #|∀ z : List[Word[8]], ∀ cap : Num,
        #|  standard_wire(fast_seed(d), xs, w) && LENGTH(xs) <= cap →
        #|  spec_zlib_dict_into(d, APPEND(fast_zlib(d, xs, w), z), cap) ==
        #|    Ok(xs, LENGTH(fast_zlib(d, xs, w)))
      ),
    ),
    seq([
      gz_gen,
      @quote.with_inst(@ind_types.cases("option"), [q("d")], t0 => {
        @tactics.struct_cases_tac(t0)
      }),
      rw([thm("fast_seed")]),
      gz_strip,
      store_simp([thm("standard_zlib_plain"), thm("standard_zlib_preset")]),
    ]),
    kind="theorem",
  )
}
