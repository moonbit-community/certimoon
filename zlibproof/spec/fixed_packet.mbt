// Tokens carry the actual source slice for a match. It supplies a witness
// for the greedy matcher's byte comparison. Only its length and distance
// appear on the wire. Fields are (width, low bits) in emission order.

///|
fn fixed_packet_rules() -> Unit raise {
  let l = @lists.thm
  let pair = [@pair.thm("FST"), @pair.thm("SND")]

  lift_fixedToken()
  lift_field_end()
  prim_q(
    "write_fields",
    q(
      (
        #|write_fields((NIL : List[(Num, Num)]), (input : List[Word[8]]), (p : Num)) ==
        #|  true && write_fields(CONS(f, fs), input, p) ==
        #|  (fixed_field(input, p, FST(f), SND(f)) && write_fields(fs, input, p + FST(f)))
      ),
    ),
    on="list",
  )
  lift_pack_fields()
  prim_q(
    "token_fields",
    q(
      (
        #|token_fields(EmitByte(b)) == [(fixed_width(val(b)), fixed_litlen(val(b)))] &&
        #|  token_fields(EmitMatch(xs, d)) ==
        #|  [(fixed_width(257 + fixed_length_index(LENGTH(xs))),
        #|  fixed_litlen(257 + fixed_length_index(LENGTH(xs)))),
        #|  (EL(fixed_length_index(LENGTH(xs)), len_extra),
        #|  LENGTH(xs) - EL(fixed_length_index(LENGTH(xs)), len_base)),
        #|  (5, fixed_dist(fixed_distance_index(d))),
        #|  (EL(fixed_distance_index(d), dist_extra),
        #|  d - EL(fixed_distance_index(d), dist_base))]
      ),
    ),
    on="fixedToken",
  )
  prim_q(
    "token_ok",
    q(
      (
        #|token_ok(EmitByte(b), (seed : List[Word[8]]), (h : List[Word[8]])) == true &&
        #|  token_ok(EmitMatch(xs, d), seed, h) ==
        #|  (3 <= LENGTH(xs) && LENGTH(xs) <= 258 &&
        #|  match_span(APPEND(seed, REVERSE(h)), xs, d))
      ),
    ),
    on="fixedToken",
  )
  lift_token_push()
  prim_q(
    "token_stream",
    q(
      (
        #|token_stream((NIL : List[FixedToken])) == (NIL : List[(Num, Num)]) &&
        #|  token_stream(CONS(u, ts)) == APPEND(token_fields(u), token_stream(ts))
      ),
    ),
    on="list",
  )
  lift_token_replay()
  prim_q(
    "tokens_ok",
    q(
      (
        #|tokens_ok((NIL : List[FixedToken]), (seed : List[Word[8]]), (h : List[Word[8]])) ==
        #|  true && tokens_ok(CONS(u, ts), seed, h) ==
        #|  (token_ok(u, seed, h) && tokens_ok(ts, seed, token_push(u, h)))
      ),
    ),
    on="list",
  )
  def_q(
    "fixed_block_fields",
    q(
      (
        #|fixed_block_fields(last, (ts : List[FixedToken])) ==
        #|  CONS((3, if last { 3 } else { 2 }), APPEND(token_stream(ts), [(7, 0)]))
      ),
    ),
  )
  def_q(
    "encode_fixed_block",
    q(
      "encode_fixed_block(last, ts) == pack_fields(fixed_block_fields(last, ts))",
    ),
  )
  let _ = lemma_q(
    "field_end_append",
    q(
      (
        #|∀ fs : List[(Num, Num)], ∀ gs : List[(Num, Num)], ∀ p : Num,
        #|  field_end(APPEND(fs, gs), p) == field_end(gs, field_end(fs, p))
      ),
    ),
    seq([@lists.list_induct_tac, arw([thm("field_end"), l("APPEND")])]),
  )
  let _ = lemma_q(
    "write_fields_append",
    q(
      (
        #|∀ fs : List[(Num, Num)], ∀ gs : List[(Num, Num)], ∀ input : List[Word[8]],
        #|  ∀ p : Num, write_fields(APPEND(fs, gs), input, p) ==
        #|  (write_fields(fs, input, p) && write_fields(gs, input, field_end(fs, p)))
      ),
    ),
    seq([
      @lists.list_induct_tac,
      arw([
        thm("write_fields"),
        thm("field_end"),
        l("APPEND"),
        @class.taut(
          @quote.elab_term(
            q(
              "∀ a : Bool, ∀ b : Bool, ∀ c : Bool, ((a && b) && c) == (a && (b && c))",
            ),
          ),
        ),
      ]),
    ]),
  )
  let _ = lemma_q(
    "field_end_width",
    q(
      (
        #|∀ fs : List[(Num, Num)], ∀ p : Num, field_end(fs, p) == p + SND(pack_fields(fs))
      ),
    ),
    seq([
      @lists.list_induct_tac,
      arw(
        pair +
        [
          thm("pack_fields"),
          thm("field_end"),
          thm("append_bits"),
          @arith.thm("ADD_CLAUSES"),
          @arith.thm("ADD_ASSOC"),
        ],
      ),
    ]),
  )
  let build = (i : Int32, extra : Array[@quote.Quote]) => {
    seq(
      [
        rw([thm("fast_emit")]),
        exists_q(q("p")),
        exists_q(q("h")),
        exists_q(q("last")),
      ] +
      Array::make(i, @tactics.disj2_tac) +
      [@tactics.disj1_tac] +
      [@quote.exists_l_tac(extra)] +
      [arw([])],
    )
  }
  let cons = ["fast_range", "cursor", "history", "produced"].map(thm) +
    [l("LENGTH"), l("LENGTH_APPEND"), l("LENGTH_REVERSE")]
  let _ = lemma_q(
    "fixed_byte_range",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ seed : List[Word[8]], ∀ h : List[Word[8]],
        #|∀ last : Bool, ∀ whole : List[Word[8]], ∀ b : Word[8],
        #|  fixed_symbol_field(input, p, val(b)) && LENGTH(CONS(b, h)) <= LENGTH(whole) →
        #|  fast_range(input, seed, whole,
        #|    ZState(p, h, Tokens(last, fixed_litlen_lengths, fixed_dist_lengths)), false,
        #|    ZState(p + fixed_width(val(b)), CONS(b, h),
        #|    Tokens(last, fixed_litlen_lengths, fixed_dist_lengths)))
      ),
    ),
    seq([
      gz_strip,
      rw(cons),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          build(1, [q("b")]),
          seq([
            @quote.assume_at(thm("fixed_width_range"), [q("val(b)")]),
            @tactics.rule_assum_tac(
              @simp.rewrite_rule(
                ths([
                  thm("fixed_symbol_field"),
                  thm("fixed_field"),
                  thm("in_bits"),
                  l("LENGTH"),
                ]),
              ),
            ),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma_q(
    "fixed_copy_range",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ seed : List[Word[8]], ∀ h : List[Word[8]],
        #|∀ last : Bool, ∀ whole : List[Word[8]], ∀ xs : List[Word[8]], ∀ d : Num,
        #|  3 <= LENGTH(xs) && LENGTH(xs) <= 258 &&
        #|    match_span(APPEND(seed, REVERSE(h)), xs, d) &&
        #|    fixed_match_fields(input, p, LENGTH(xs), d) &&
        #|    LENGTH(APPEND(REVERSE(xs), h)) <= LENGTH(whole) →
        #|  fast_range(input, seed, whole,
        #|    ZState(p, h, Tokens(last, fixed_litlen_lengths, fixed_dist_lengths)), false,
        #|    ZState(fixed_match_end(p, LENGTH(xs), d), APPEND(REVERSE(xs), h),
        #|    Tokens(last, fixed_litlen_lengths, fixed_dist_lengths)))
      ),
    ),
    seq([
      gz_strip,
      rw(cons),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          build(2, [q("xs"), q("d")]),
          seq([
            rw([thm("fixed_match_end")]),
            @tactics.rule_assum_tac(
              @simp.rewrite_rule(
                ths([
                  thm("fixed_match_fields"),
                  thm("fixed_field"),
                  thm("in_bits"),
                  l("LENGTH_APPEND"),
                  l("LENGTH_REVERSE"),
                ]),
              ),
            ),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma_q(
    "fixed_token_range",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ seed : List[Word[8]], ∀ h : List[Word[8]],
        #|∀ last : Bool, ∀ whole : List[Word[8]], ∀ u : FixedToken,
        #|  token_ok(u, seed, h) && write_fields(token_fields(u), input, p) &&
        #|    LENGTH(token_push(u, h)) <= LENGTH(whole) →
        #|  LENGTH(h) <= LENGTH(whole) &&
        #|    fast_range(input, seed, whole,
        #|    ZState(p, h, Tokens(last, fixed_litlen_lengths, fixed_dist_lengths)), false,
        #|    ZState(field_end(token_fields(u), p), token_push(u, h),
        #|    Tokens(last, fixed_litlen_lengths, fixed_dist_lengths)))
      ),
    ),
    seq([
      gz_gen,
      @quote.with_inst(@ind_types.cases("fixedToken"), [q("u")], t0 => {
        @tactics.struct_cases_tac(t0)
      }),
      rw(
        ["token_fields", "field_end", "token_ok", "token_push", "write_fields"].map(
          thm,
        ) +
        pair,
      ),
      gz_strip,
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([
              @tactics.rule_assum_tac(
                @simp.rewrite_rule(
                  ths([l("LENGTH"), l("LENGTH_APPEND"), l("LENGTH_REVERSE")]),
                ),
              ),
              @int.asm_arith_tac,
            ]),
          ),
          seq([
            @tactics.rule_assum_tac(
              @simp.rewrite_rule(ths([@equal.gsym(thm("fixed_symbol_field"))])),
            ),
            store_simp([thm("fixed_byte_range")]),
            rw([@equal.gsym(thm("fixed_match_end"))]),
            @tactics.match_mp_tac(thm("fixed_copy_range")),
            arw([thm("fixed_match_fields")]),
          ]),
        ]),
      ),
    ]),
  )
}
