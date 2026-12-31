// The two payload trees stay fixed until EOB. A subsequent header can
// select any kind of block at the resulting bit offset.

///|
fn dynamic_emit_rules() -> Unit raise {
  let l = @lists.thm
  let _ = lemma_q(
    "dynamic_span_inverse",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ seed : List[Word[8]], ∀ h : List[Word[8]],
        #|∀ last : Bool, ∀ ll : List[Num], ∀ dl : List[Num], ∀ xs : List[Word[8]],
        #|∀ d : Num,
        #|  valid_litlen_tree(ll) && valid_distance_tree(dl) && 3 <= LENGTH(xs) &&
        #|    LENGTH(xs) <= 258 && match_span(APPEND(seed, REVERSE(h)), xs, d) &&
        #|    dynamic_match_fields(input, p, LENGTH(xs), d, ll, dl) →
        #|  phase_command(Tokens(last, ll, dl), seed, 32768, input, p, h) ==
        #|    (false, ZState(dynamic_match_end(p, LENGTH(xs), d, ll, dl),
        #|    APPEND(REVERSE(xs), h), Tokens(last, ll, dl)))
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
        "dynamic_match_inverse",
        [
          q("input"),
          q("p"),
          q("seed"),
          q("h"),
          q("last"),
          q("ll"),
          q("dl"),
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
    "dynamic_emit",
    q(
      (
        #|dynamic_emit(input, seed, s, stop, t) ==
        #|  (∃ p : Num, ∃ h : List[Word[8]], ∃ last : Bool, ∃ ll : List[Num],
        #|  ∃ dl : List[Num], valid_litlen_tree(ll) && valid_distance_tree(dl) &&
        #|  ((∃ n : Num, ∃ cl : List[Num], ∃ q : Num, s == ZState(p, h, Header) &&
        #|  in_bits(input, p, 3) && ((stream_bit(input, p) == 1) == last) &&
        #|  le_bits(input, p + 1, 2) == 2 &&
        #|  dynamic_header_fields(input, p + 3, n, cl, ll, dl, q) && stop == false &&
        #|  t == ZState(q, h, Tokens(last, ll, dl))) ||
        #|  (∃ b : Word[8], s == ZState(p, h, Tokens(last, ll, dl)) &&
        #|  dynamic_symbol(input, p, ll, val(b)) && stop == false &&
        #|  t == ZState(p + EL(val(b), ll), CONS(b, h), Tokens(last, ll, dl))) ||
        #|  (∃ xs : List[Word[8]], ∃ d : Num, s == ZState(p, h, Tokens(last, ll, dl)) &&
        #|  3 <= LENGTH(xs) && LENGTH(xs) <= 258 &&
        #|  match_span(APPEND(seed, REVERSE(h)), xs, d) &&
        #|  dynamic_match_fields(input, p, LENGTH(xs), d, ll, dl) && stop == false &&
        #|  t == ZState(dynamic_match_end(p, LENGTH(xs), d, ll, dl), APPEND(REVERSE(xs), h),
        #|  Tokens(last, ll, dl))) ||
        #|  (s == ZState(p, h, Tokens(last, ll, dl)) && dynamic_symbol(input, p, ll, 256) &&
        #|  stop == last && t == ZState(p + EL(256, ll), h, Header))))
      ),
    ),
  )
  let _ = lemma_q(
    "dynamic_emit_inverse",
    q(
      (
        #|∀ input : List[Word[8]], ∀ seed : List[Word[8]], ∀ s : ZState, ∀ stop : Bool,
        #|∀ t : ZState,
        #|  dynamic_emit(input, seed, s, stop, t) →
        #|  seed_command(seed, 32768, input, s) == (stop, t)
      ),
    ),
    seq([
      rw([thm("dynamic_emit")]),
      gz_strip,
      @logic.subst_vars(),
      rw(["seed_command", "cursor", "history", "zphase"].map(thm)),
      store_simp(
        [
          "dynamic_literal_inverse", "dynamic_span_inverse", "dynamic_eob_inverse",
        ].map(thm),
      ),
      arw([
        thm("phase_command"),
        thm("block_command"),
        arith_q(q("!(2 == 0) && !(2 == 1)")),
      ]),
      have_q(
        q("in_bits(input, p + 3, 14)"),
        seq([
          rw([thm("in_bits")]),
          @tactics.rule_assum_tac(
            @simp.rewrite_rule(
              ths([thm("dynamic_header_fields"), thm("in_bits")]),
            ),
          ),
          @logic.split_conjs(),
          @int.asm_arith_tac,
        ]),
      ),
      fixed_fact(
        "dynamic_command_inverse",
        [
          q("input"),
          q("p + 3"),
          q("n"),
          q("cl"),
          q("ll"),
          q("dl"),
          q("q"),
          q("stream_bit(input, p) == 1"),
          q("h"),
        ],
        arw([]),
      ),
      arw([]),
    ]),
    kind="theorem",
  )
  def_q(
    "standard_emit",
    q(
      (
        #|standard_emit(input, seed, s, stop, t) ==
        #|  (fast_emit(input, seed, s, stop, t) || dynamic_emit(input, seed, s, stop, t))
      ),
    ),
  )
  let _ = lemma_q(
    "standard_emit_inverse",
    q(
      (
        #|∀ input : List[Word[8]], ∀ seed : List[Word[8]], ∀ s : ZState, ∀ stop : Bool,
        #|∀ t : ZState,
        #|  standard_emit(input, seed, s, stop, t) →
        #|  seed_command(seed, 32768, input, s) == (stop, t)
      ),
    ),
    seq([
      rw([thm("standard_emit")]),
      gz_strip,
      store_simp([thm("fast_emit_inverse"), thm("dynamic_emit_inverse")]),
    ]),
  )
}
