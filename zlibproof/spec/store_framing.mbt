///|
fn store_framing_fields() -> Unit raise {
  let a = @arith.thm
  let l = @lists.thm
  let app = @equal.gsym(l("APPEND_ASSOC"))
  let val8 = [@words.thm("VAL_WORD"), @words.thm("DIMINDEX_8")]
  let digits = [
    q("DIV(n, 1)"),
    q("DIV(n, 256)"),
    q("DIV(n, 65536)"),
    q("DIV(n, 16777216)"),
  ].map(n => mp_at(a("DIVISION"), [n, q("256")]))
  let _ = lemma_q(
    "store_be32_digits",
    q(
      (
        #|∀ n : Num,
        #|  n < 4294967296 →
        #|  16777216 * MOD(DIV(n, 16777216), 256) + 65536 * MOD(DIV(n, 65536), 256) + 256 *
        #|    MOD(DIV(n, 256), 256) + MOD(n, 256) == n
      ),
    ),
    seq(
      [
        gz_strip,
        have_q(
          q("DIV(n, 4294967296) == 0"),
          seq([@tactics.match_mp_tac(a("DIV_LT")), arw([])]),
        ),
      ] +
      digits +
      [rw([a("DIV_DIV"), a("DIV_1")]), store_calc, arw([]), @int.arith_tac],
    ),
  )
  let _ = lemma_q(
    "store_adler_bound",
    q("∀ xs : List[Word[8]], adler32(xs) < 4294967296"),
    seq([
      gz_gen,
      mp_at(thm("adler_reduced"), [q("xs"), q("1"), q("0")]),
      rw([thm("adler32")]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma_q(
    "store_check_adler",
    q(
      (
        #|∀ p : List[Word[8]], ∀ xs : List[Word[8]], ∀ z : List[Word[8]],
        #|  adler_trailer(APPEND(p, APPEND(store_be32(adler32(xs)), z)), LENGTH(p)) ==
        #|    adler32(xs)
      ),
    ),
    seq([
      gz_gen,
      rw([thm("store_be32"), l("APPEND")]),
      rw([
        thm("adler_trailer"),
        thm("zbyte"),
        l("EL_APPEND"),
        l("EL_CONS"),
        arith_q(
          q(
            "∀ i : Num, !(i < i) && !(i + 1 < i) && !(i + 2 < i) && !(i + 3 < i)",
          ),
        ),
        arith_q(
          q(
            "∀ i : Num, i - i == 0 && i + 1 - i == 1 && i + 2 - i == 2 && i + 3 - i == 3",
          ),
        ),
      ]),
      store_calc,
      rw(val8),
      store_calc,
      rw([]),
      @tactics.match_mp_tac(thm("store_be32_digits")),
      rw([thm("store_adler_bound")]),
    ]),
  )
  let _ = lemma_q(
    "store_check_crc",
    q(
      (
        #|∀ p : List[Word[8]], ∀ z : List[Word[8]], ∀ x : Word[32],
        #|  gzip_le32(APPEND(p, APPEND(serialise_i32(x), z)), LENGTH(p)) == x
      ),
    ),
    seq([
      gz_gen,
      rw([thm("gzip_le32"), thm("store_slice")]),
      mp_at(thm("store_slice"), [q("serialise_i32(x)"), q("z")]),
      rw([thm("serialise_i32_length")]),
      @tactics.disch_then(t => rw([t, thm("deserialise_serialise_i32")])),
    ]),
  )
  let _ = lemma_q(
    "store_crc_frame",
    q(
      (
        #|∀ p : List[Word[8]], ∀ xs : List[Word[8]], ∀ z : List[Word[8]],
        #|  gzip_trailer(APPEND(p, APPEND(store_gtail(xs), z)), xs, LENGTH(p)) ==
        #|    Ok(xs, LENGTH(p) + 8)
      ),
    ),
    seq([
      gz_gen,
      rw([
        thm("gzip_trailer"),
        thm("store_gtail"),
        app,
        thm("store_check_crc"),
        l("LENGTH_APPEND"),
        thm("serialise_i32_length"),
        arith_q(q("∀ p : Num, ∀ z : Num, p + 8 <= p + (4 + 4 + z)")),
      ]),
      mp_at(thm("store_check_crc"), [
        q("APPEND(p, serialise_i32(crc32(xs)))"),
        q("z"),
        q("(word(LENGTH(xs)) : Word[32])"),
      ]),
      rw([app, l("LENGTH_APPEND"), thm("serialise_i32_length")]),
      @tactics.disch_then(t => rw([t])),
    ]),
  )
  let head_simp = seq([
    rw([thm("zbyte"), l("APPEND"), l("EL_CONS"), l("LENGTH"), a("ADD_CLAUSES")]),
    store_calc,
    rw(val8),
    store_calc,
    rw([]),
    store_calc,
    rw([]),
  ])
  for
    (name, stmt) in [
      (
        "store_zhead_2",
        q(
          (
            #|∀ z : List[Word[8]],
            #|  LENGTH(store_zhead(NONE)) == 2 && zheader_valid(APPEND(store_zhead(NONE), z)) &&
            #|    zwindow(APPEND(store_zhead(NONE), z)) == 32768 &&
            #|    !has_dictionary(APPEND(store_zhead(NONE), z))
          ),
        ),
      ),
      (
        "store_zhead_6",
        q(
          (
            #|∀ d : List[Word[8]], ∀ z : List[Word[8]],
            #|  LENGTH(store_zhead(SOME(d))) == 6 &&
            #|    zheader_valid(APPEND(store_zhead(SOME(d)), z)) &&
            #|    zwindow(APPEND(store_zhead(SOME(d)), z)) == 32768 &&
            #|    has_dictionary(APPEND(store_zhead(SOME(d)), z))
          ),
        ),
      ),
    ] {
    let _ = lemma_q(
      name,
      stmt,
      seq([
        gz_gen,
        rw([
          thm("zheader_valid"),
          thm("zwindow"),
          thm("has_dictionary"),
          thm("store_zhead"),
          thm("store_be32"),
        ]),
        head_simp,
        @int.arith_tac,
      ]),
    )
  }
  let _ = lemma_q(
    "store_dictid",
    q(
      (
        #|∀ d : List[Word[8]], ∀ z : List[Word[8]],
        #|  adler_trailer(APPEND(store_zhead(SOME(d)), z), 2) == adler32(d)
      ),
    ),
    seq([
      gz_gen,
      mp_at(thm("store_check_adler"), [
        q("([word(120), word(32)] : List[Word[8]])"),
        q("d"),
        q("z"),
      ]),
      rw([thm("store_zhead"), l("APPEND"), l("LENGTH")]),
      store_calc,
      rw([]),
    ]),
  )
  let _ = lemma_q(
    "store_gheader",
    q(
      (
        #|∀ z : List[Word[8]],
        #|  LENGTH(store_ghead) == 10 &&
        #|    gzip_parse_header(APPEND(store_ghead, z), 0) == Ok(NIL, 10)
      ),
    ),
    seq([
      gz_gen,
      rw(
        [
          "gzip_parse_header", "gzip_checked", "gzip_count", "gzip_comment", "gzip_name",
          "gzip_string", "gzip_fixed", "gzip_flag", "store_ghead",
        ].map(thm),
      ),
      head_simp,
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
      gz_split([]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn store_framing_inverse() -> Unit raise {
  let l = @lists.thm
  let app = @equal.gsym(l("APPEND_ASSOC"))
  let _ = lemma_q(
    "store_be32_length",
    q("∀ n : Num, LENGTH(store_be32(n)) == 4"),
    seq([rw([thm("store_be32"), l("LENGTH")]), store_calc]),
  )
  let _ = lemma_q(
    "store_gtail_length",
    q("∀ xs : List[Word[8]], LENGTH(store_gtail(xs)) == 8"),
    seq([
      rw([thm("store_gtail"), l("LENGTH_APPEND"), thm("serialise_i32_length")]),
      store_calc,
    ]),
  )
  for
    (tag, h, stmt, run_args, check_args) in [
      (
        "plain",
        2,
        q(
          (
            #|∀ xs : List[Word[8]], ∀ z : List[Word[8]], ∀ cap : Num,
            #|  LENGTH(xs) <= cap →
            #|  spec_zlib_dict_into(NONE, APPEND(spec_zlib_deflate_store(NONE, xs), z), cap) ==
            #|    Ok(xs, LENGTH(spec_zlib_deflate_store(NONE, xs)))
          ),
        ),
        [
          q("store_zhead(NONE)"),
          q("xs"),
          q("APPEND(store_be32(adler32(xs)), z)"),
          q("(NIL : List[Word[8]])"),
          q("SOME(cap)"),
          q("32768"),
        ],
        [q("APPEND(store_zhead(NONE), spec_store_blocks(xs))"), q("xs"), q("z")],
      ),
      (
        "preset",
        6,
        q(
          (
            #|∀ d : List[Word[8]], ∀ xs : List[Word[8]], ∀ z : List[Word[8]], ∀ cap : Num,
            #|  LENGTH(xs) <= cap →
            #|  spec_zlib_dict_into(SOME(d), APPEND(spec_zlib_deflate_store(SOME(d), xs), z),
            #|    cap) == Ok(xs, LENGTH(spec_zlib_deflate_store(SOME(d), xs)))
          ),
        ),
        [
          q("store_zhead(SOME(d))"),
          q("xs"),
          q("APPEND(store_be32(adler32(xs)), z)"),
          q("d"),
          q("SOME(cap)"),
          q("32768"),
        ],
        [
          q("APPEND(store_zhead(SOME(d)), spec_store_blocks(xs))"),
          q("xs"),
          q("z"),
        ],
      ),
      (
        "prefix",
        2,
        q(
          (
            #|∀ xs : List[Word[8]], ∀ z : List[Word[8]],
            #|  spec_decode_prefix(APPEND(spec_zlib_deflate_store(NONE, xs), z)) ==
            #|    Ok(xs, LENGTH(spec_zlib_deflate_store(NONE, xs)))
          ),
        ),
        [
          q("store_zhead(NONE)"),
          q("xs"),
          q("APPEND(store_be32(adler32(xs)), z)"),
          q("(NIL : List[Word[8]])"),
          q("(NONE : Option[Num])"),
          q("32768"),
        ],
        [q("APPEND(store_zhead(NONE), spec_store_blocks(xs))"), q("xs"), q("z")],
      ),
      (
        "gzip",
        10,
        q(
          (
            #|∀ xs : List[Word[8]], ∀ z : List[Word[8]], ∀ cap : Num,
            #|  LENGTH(xs) <= cap →
            #|  spec_gzip_member_into(APPEND(spec_gzip_deflate_store(xs), z), cap) ==
            #|    Ok(xs, LENGTH(spec_gzip_deflate_store(xs)))
          ),
        ),
        [
          q("store_ghead"),
          q("xs"),
          q("APPEND(store_gtail(xs), z)"),
          q("(NIL : List[Word[8]])"),
          q("SOME(cap)"),
          q("32768"),
        ],
        [q("APPEND(store_ghead, spec_store_blocks(xs))"), q("xs"), q("z")],
      ),
    ] {
    let gzip = h == 10
    let prefix = tag == "prefix"
    let header = thm(
      match h {
        2 => "store_zhead_2"
        6 => "store_zhead_6"
        _ => "store_gheader"
      },
    )
    let run = mp_at(thm("store_inflate"), run_args)
    let check = thm(if gzip { "store_crc_frame" } else { "store_check_adler" })
    let bounds = [
      arith_q(q("8 * 2 == 16 && 8 * 6 == 48 && 8 * 10 == 80")),
      app,
      l("LENGTH_APPEND"),
      header,
      thm("store_be32_length"),
      thm("store_gtail_length"),
      thm("store_div8"),
      thm("inflate_raw_seeded_empty"),
      thm("within_limit"),
    ]
    let defs = [
      "spec_zlib_deflate_store", "spec_gzip_deflate_store", "spec_decode_prefix",
      "decode", "spec_zlib_dict_into", "dict_request", "dict_payload", "finish_dict",
      "check_dict_trailer", "finish_member", "check_trailer", "store_dictid", "finish_flate",
      "spec_gzip_member_into", "gzip_member_at", "gzip_body", "gzip_finish",
    ].map(thm)
    let name = if prefix || gzip {
      "deflate_store_" + tag + "_inverse"
    } else {
      "store_zlib_" + tag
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
      kind=if prefix || gzip { "theorem" } else { "lemma" },
    )
  }
  let _ = lemma_q(
    "deflate_store_zlib_inverse",
    q(
      (
        #|∀ d : Option[List[Word[8]]], ∀ xs : List[Word[8]], ∀ z : List[Word[8]],
        #|∀ cap : Num,
        #|  LENGTH(xs) <= cap →
        #|  spec_zlib_dict_into(d, APPEND(spec_zlib_deflate_store(d, xs), z), cap) ==
        #|    Ok(xs, LENGTH(spec_zlib_deflate_store(d, xs)))
      ),
    ),
    seq([
      gz_gen,
      @quote.with_inst(@ind_types.cases("option"), [q("d")], t0 => {
        @tactics.struct_cases_tac(t0)
      }),
      @tactics.disch_tac,
      store_simp([thm("store_zlib_plain"), thm("store_zlib_preset")]),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "deflate_store_gzip_complete",
    q(
      (
        #|∀ xs : List[Word[8]], ∀ cap : Num,
        #|  LENGTH(xs) <= cap →
        #|  spec_gzip_into(spec_gzip_deflate_store(xs), cap) ==
        #|    Ok(xs, LENGTH(spec_gzip_deflate_store(xs)))
      ),
    ),
    seq([
      gz_strip,
      mp_at(thm("deflate_store_gzip_inverse"), [
        q("xs"),
        q("(NIL : List[Word[8]])"),
        q("cap"),
      ]),
      arw([l("APPEND_NIL"), thm("spec_gzip_member_into")]),
      @tactics.disch_then(t => {
        rw([thm("spec_gzip_into"), thm("gzip_walk"), thm("gzip_join"), t])
      }),
    ]),
    kind="theorem",
  )
}
