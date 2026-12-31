///|
fn fixed_framing_rules() -> Unit raise {
  let l = @lists.thm
  let app = @equal.gsym(l("APPEND_ASSOC"))
  let _ = lemma_q(
    "deflate_fast_raw_inverse",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ xs : List[Word[8]], ∀ w : List[Word[8]],
        #|∀ z : List[Word[8]], ∀ cap : Num,
        #|  fast_wire(seed, xs, w) && LENGTH(xs) <= cap →
        #|  spec_flate_dict_into(seed, APPEND(w, z), cap) == Ok(xs, LENGTH(w))
      ),
    ),
    seq([
      gz_strip,
      mp_at(thm("fast_finish"), [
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
    "deflate_fast_flate_inverse",
    q(
      (
        #|∀ xs : List[Word[8]], ∀ w : List[Word[8]], ∀ z : List[Word[8]], ∀ cap : Num,
        #|  fast_wire(NIL, xs, w) && LENGTH(xs) <= cap →
        #|  spec_flate_into(APPEND(w, z), cap) == Ok(xs, LENGTH(w))
      ),
    ),
    seq([
      gz_strip,
      rw([@equal.gsym(thm("spec_flate_dict_empty"))]),
      @tactics.match_mp_tac(thm("deflate_fast_raw_inverse")),
      arw([]),
    ]),
    kind="theorem",
  )
  lift_fast_seed()
  lift_fast_zlib()
  def_q(
    "fast_gzip",
    q("fast_gzip(xs, w) == APPEND(store_ghead, APPEND(w, store_gtail(xs)))"),
  )
  for
    (tag, h, stmt, run_args, check_args) in [
      (
        "plain",
        2,
        q(
          (
            #|∀ xs : List[Word[8]], ∀ w : List[Word[8]], ∀ z : List[Word[8]], ∀ cap : Num,
            #|  fast_wire((NIL : List[Word[8]]), xs, w) && LENGTH(xs) <= cap →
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
            #|  fast_wire(d, xs, w) && LENGTH(xs) <= cap →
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
            #|  fast_wire((NIL : List[Word[8]]), xs, w) && LENGTH(xs) <= cap →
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
    let run = mp_at(thm("fast_finish"), run_args)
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
      "deflate_fast_gzip_inverse"
    } else {
      "fast_zlib_" + tag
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
    "deflate_fast_zlib_inverse",
    q(
      (
        #|∀ d : Option[List[Word[8]]], ∀ xs : List[Word[8]], ∀ w : List[Word[8]],
        #|∀ z : List[Word[8]], ∀ cap : Num,
        #|  fast_wire(fast_seed(d), xs, w) && LENGTH(xs) <= cap →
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
      store_simp([thm("fast_zlib_plain"), thm("fast_zlib_preset")]),
    ]),
    kind="theorem",
  )
}
