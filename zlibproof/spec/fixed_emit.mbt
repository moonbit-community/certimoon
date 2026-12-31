// A forward relation on fields, bit positions and source bytes. No
// decoder result is part of the encoding relation. The five cases allow
// fixed blocks interleaved with byte-aligned stored payloads.

///|
fn fixed_emit_rules() -> Unit raise {
  let l = @lists.thm
  let _ = lemma_q(
    "fixed_span_inverse",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ seed : List[Word[8]], ∀ h : List[Word[8]],
        #|∀ last : Bool, ∀ xs : List[Word[8]], ∀ d : Num,
        #|  3 <= LENGTH(xs) && LENGTH(xs) <= 258 &&
        #|    match_span(APPEND(seed, REVERSE(h)), xs, d) &&
        #|    fixed_match_fields(input, p, LENGTH(xs), d) →
        #|  phase_command(Tokens(last, fixed_litlen_lengths, fixed_dist_lengths), seed, 32768,
        #|    input, p, h) ==
        #|    (false, ZState(fixed_match_end(p, LENGTH(xs), d), APPEND(REVERSE(xs), h),
        #|    Tokens(last, fixed_litlen_lengths, fixed_dist_lengths)))
      ),
    ),
    seq([
      gz_strip,
      fixed_fact(
        "match_span_seed_copy",
        [q("seed"), q("h"), q("xs"), q("d")],
        arw([]),
      ),
      have_q(
        q("1 <= d && d <= 32768 && d <= LENGTH(h) + LENGTH(seed)"),
        seq([
          @tactics.rule_assum_tac(
            @simp.rewrite_rule(
              ths([thm("match_span"), l("LENGTH_APPEND"), l("LENGTH_REVERSE")]),
            ),
          ),
          @logic.split_conjs(),
          @int.asm_arith_tac,
        ]),
      ),
      @logic.split_conjs(),
      fixed_fact(
        "fixed_match_inverse",
        [
          q("input"),
          q("p"),
          q("seed"),
          q("h"),
          q("last"),
          q("LENGTH(xs)"),
          q("d"),
        ],
        arw([]),
      ),
      arw([]),
    ]),
    kind="theorem",
  )
  def_q(
    "fast_stored_fields",
    q(
      (
        #|fast_stored_fields(input, p, (xs : List[Word[8]])) ==
        #|  (in_bits(input, align_byte(p + 3), 32) &&
        #|  in_bits(input, align_byte(p + 3), 32 + 8 * LENGTH(xs)) &&
        #|  le_bits(input, align_byte(p + 3), 16) == LENGTH(xs) &&
        #|  LENGTH(xs) + le_bits(input, align_byte(p + 3) + 16, 16) == 65535 &&
        #|  DIV(align_byte(p + 3), 8) + 4 + LENGTH(xs) <= LENGTH(input) &&
        #|  take(LENGTH(xs), drop(DIV(align_byte(p + 3), 8) + 4, input)) == xs)
      ),
    ),
  )
  let _ = lemma_q(
    "fast_stored_inverse",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ seed : List[Word[8]], ∀ h : List[Word[8]],
        #|∀ last : Bool, ∀ xs : List[Word[8]],
        #|  in_bits(input, p, 3) && (stream_bit(input, p) == 1) == last &&
        #|    le_bits(input, p + 1, 2) == 0 && fast_stored_fields(input, p, xs) →
        #|  phase_command(Header, seed, 32768, input, p, h) ==
        #|    (last, ZState(align_byte(p + 3) + 32 + 8 * LENGTH(xs), APPEND(REVERSE(xs), h),
        #|    Header))
      ),
    ),
    seq([
      rw([thm("fast_stored_fields")]),
      gz_strip,
      mp_at(thm("store_bytes_slice"), [
        q("LENGTH(xs)"),
        q("input"),
        q("DIV(align_byte(p + 3), 8) + 4"),
        q("h"),
      ]),
      arw([]),
      @tactics.disch_then(t => {
        @tactics.mp_tac(
          @equal.ap_term(
            @quote.elab_term(q("(REVERSE : (List[Word[8]]) -> List[Word[8]])")),
            @bool.conjunct1(t),
          ),
        )
      }),
      rw([l("REVERSE_REVERSE"), l("REVERSE_APPEND")]),
      @tactics.disch_tac,
      arw(["phase_command", "block_command", "stored_command"].map(thm)),
    ]),
  )
  def_q(
    "fast_emit",
    q(
      (
        #|fast_emit(input, seed, s, stop, t) ==
        #|  (∃ p : Num, ∃ h : List[Word[8]], ∃ last : Bool,
        #|  ((s == ZState(p, h, Header) && in_bits(input, p, 3) &&
        #|  ((stream_bit(input, p) == 1) == last) && le_bits(input, p + 1, 2) == 1 &&
        #|  stop == false &&
        #|  t == ZState(p + 3, h, Tokens(last, fixed_litlen_lengths, fixed_dist_lengths))) ||
        #|  (∃ b : Word[8], s ==
        #|  ZState(p, h, Tokens(last, fixed_litlen_lengths, fixed_dist_lengths)) &&
        #|  fixed_symbol_field(input, p, val(b)) && stop == false &&
        #|  t == ZState(p + fixed_width(val(b)), CONS(b, h),
        #|  Tokens(last, fixed_litlen_lengths, fixed_dist_lengths))) ||
        #|  (∃ xs : List[Word[8]], ∃ d : Num, s ==
        #|  ZState(p, h, Tokens(last, fixed_litlen_lengths, fixed_dist_lengths)) &&
        #|  3 <= LENGTH(xs) && LENGTH(xs) <= 258 &&
        #|  match_span(APPEND(seed, REVERSE(h)), xs, d) &&
        #|  fixed_match_fields(input, p, LENGTH(xs), d) && stop == false &&
        #|  t == ZState(fixed_match_end(p, LENGTH(xs), d), APPEND(REVERSE(xs), h),
        #|  Tokens(last, fixed_litlen_lengths, fixed_dist_lengths))) ||
        #|  (s == ZState(p, h, Tokens(last, fixed_litlen_lengths, fixed_dist_lengths)) &&
        #|  fixed_symbol_field(input, p, 256) && stop == last &&
        #|  t == ZState(p + 7, h, Header)) ||
        #|  (∃ xs : List[Word[8]], s == ZState(p, h, Header) && in_bits(input, p, 3) &&
        #|  ((stream_bit(input, p) == 1) == last) && le_bits(input, p + 1, 2) == 0 &&
        #|  fast_stored_fields(input, p, xs) && stop == last &&
        #|  t == ZState(align_byte(p + 3) + 32 + 8 * LENGTH(xs), APPEND(REVERSE(xs), h),
        #|  Header))))
      ),
    ),
  )
  let _ = lemma_q(
    "fast_emit_inverse",
    q(
      (
        #|∀ input : List[Word[8]], ∀ seed : List[Word[8]], ∀ s : ZState, ∀ stop : Bool,
        #|∀ t : ZState,
        #|  fast_emit(input, seed, s, stop, t) →
        #|  seed_command(seed, 32768, input, s) == (stop, t)
      ),
    ),
    seq([
      rw([thm("fast_emit")]),
      gz_strip,
      @logic.subst_vars(),
      rw(["seed_command", "cursor", "history", "zphase"].map(thm)),
      store_simp(
        [
          "fixed_literal_inverse", "fixed_span_inverse", "fixed_eob_inverse", "fast_stored_inverse",
        ].map(thm),
      ),
      @tactics.try_tac(
        seq([@tactics.match_mp_tac(thm("fast_stored_inverse")), arw([])]),
      ),
      arw([thm("phase_command"), thm("block_command"), arith_q(q("!(1 == 0)"))]),
    ]),
    kind="theorem",
  )
}
