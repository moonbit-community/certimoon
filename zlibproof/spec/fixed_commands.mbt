///|
fn fixed_fact(
  name : String,
  args : Array[@quote.Quote],
  tac : @tactics.Tactic,
) -> @tactics.Tactic {
  seq([
    mp_at(thm(name), args),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([tac, @tactics.disch_then(t => @tactics.strip_assume_tac(t))]),
    ),
  ])
}

///|
fn fixed_command_rules() -> Unit raise {
  let rules = ["phase_command", "token_command"].map(thm) +
    [@pair.thm("FST"), @pair.thm("SND")]
  let _ = lemma_q(
    "fixed_width_range",
    q("∀ s : Num, 7 <= fixed_width(s) && fixed_width(s) <= 9"),
    seq([rw([thm("fixed_width")]), gz_gen, gz_split([]), @int.asm_arith_tac]),
  )
  def_q(
    "fixed_field",
    q(
      (
        #|fixed_field(input, p, w, v) == (in_bits(input, p, w) && le_bits(input, p, w) == v)
      ),
    ),
  )
  def_q(
    "fixed_symbol_field",
    q(
      (
        #|fixed_symbol_field(input, p, s) ==
        #|  fixed_field(input, p, fixed_width(s), fixed_litlen(s))
      ),
    ),
  )
  let _ = lemma_q(
    "fixed_read_symbol",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ s : Num,
        #|  s < 288 && fixed_symbol_field(input, p, s) →
        #|  decode_symbol(input, p, fixed_litlen_lengths, 15) == (s, p + fixed_width(s)) &&
        #|    !(p + fixed_width(s) == 0)
      ),
    ),
    seq([
      rw([thm("fixed_symbol_field"), thm("fixed_field")]),
      gz_strip,
      @tactics.first(
        @list.List([
          @logic.solve(store_simp([thm("fixed_litlen_inverse_15")])),
          seq([mp_at(thm("fixed_width_range"), [q("s")]), @int.asm_arith_tac]),
        ]),
      ),
    ]),
  )
  let _ = lemma_q(
    "fixed_literal_inverse",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ seed : List[Word[8]], ∀ h : List[Word[8]],
        #|∀ last : Bool, ∀ b : Word[8],
        #|  fixed_symbol_field(input, p, val(b)) →
        #|  phase_command(Tokens(last, fixed_litlen_lengths, fixed_dist_lengths), seed, 32768,
        #|    input, p, h) ==
        #|    (false, ZState(p + fixed_width(val(b)), CONS(b, h),
        #|    Tokens(last, fixed_litlen_lengths, fixed_dist_lengths)))
      ),
    ),
    seq([
      gz_strip,
      @quote.assume_at(thm("val_byte_bound"), [q("b")]),
      fixed_fact(
        "fixed_read_symbol",
        [q("input"), q("p"), q("val(b)")],
        seq([arw([]), @int.asm_arith_tac]),
      ),
      have_q(q("!(285 < val(b))"), @int.asm_arith_tac),
      arw(rules + [@words.thm("WORD_VAL")]),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "fixed_eob_inverse",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ seed : List[Word[8]], ∀ h : List[Word[8]],
        #|∀ last : Bool,
        #|  fixed_symbol_field(input, p, 256) →
        #|  phase_command(Tokens(last, fixed_litlen_lengths, fixed_dist_lengths), seed, 32768,
        #|    input, p, h) == (last, ZState(p + 7, h, Header))
      ),
    ),
    seq([
      gz_strip,
      fixed_fact(
        "fixed_read_symbol",
        [q("input"), q("p"), q("256")],
        arw([arith_q(q("256 < 288"))]),
      ),
      arw(rules + [arith_q(q("!(285 < 256) && !(256 < 256)"))]),
      rw([thm("fixed_width")]),
      store_calc,
      rw([]),
    ]),
    kind="theorem",
  )
  def_q(
    "fixed_match_end",
    q(
      (
        #|fixed_match_end(p, n, d) ==
        #|  (p : Num) + fixed_width(257 + fixed_length_index((n : Num))) +
        #|  EL(fixed_length_index((n : Num)), len_extra) + 5 +
        #|  EL(fixed_distance_index((d : Num)), dist_extra)
      ),
    ),
  )
  def_q(
    "fixed_match_fields",
    q(
      (
        #|fixed_match_fields(input, p, n, d) ==
        #|  (fixed_symbol_field(input, p, 257 + fixed_length_index((n : Num))) &&
        #|  fixed_field(input, (p : Num) + fixed_width(257 + fixed_length_index((n : Num))),
        #|  EL(fixed_length_index((n : Num)), len_extra),
        #|  n - EL(fixed_length_index((n : Num)), len_base)) &&
        #|  fixed_field(input, (p : Num) + fixed_width(257 + fixed_length_index((n : Num))) +
        #|  EL(fixed_length_index((n : Num)), len_extra), 5,
        #|  fixed_dist(fixed_distance_index((d : Num)))) &&
        #|  fixed_field(input, (p : Num) + fixed_width(257 + fixed_length_index((n : Num))) +
        #|  EL(fixed_length_index((n : Num)), len_extra) + 5,
        #|  EL(fixed_distance_index((d : Num)), dist_extra),
        #|  d - EL(fixed_distance_index((d : Num)), dist_base)))
      ),
    ),
  )
  let _ = lemma_q(
    "fixed_match_inverse",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ seed : List[Word[8]], ∀ h : List[Word[8]],
        #|∀ last : Bool, ∀ n : Num, ∀ d : Num,
        #|  3 <= n && n <= 258 && 1 <= d && d <= 32768 && d <= LENGTH(h) + LENGTH(seed) &&
        #|    fixed_match_fields(input, p, n, d) →
        #|  phase_command(Tokens(last, fixed_litlen_lengths, fixed_dist_lengths), seed, 32768,
        #|    input, p, h) ==
        #|    (false, ZState(fixed_match_end(p, n, d), seed_copy(n, d, h, seed),
        #|    Tokens(last, fixed_litlen_lengths, fixed_dist_lengths)))
      ),
    ),
    seq([
      rw([thm("fixed_match_fields"), thm("fixed_field")]),
      gz_strip,
      fixed_fact("fixed_length_index_correct", [q("n")], arw([])),
      fixed_fact("fixed_distance_index_correct", [q("d")], arw([])),
      fixed_fact(
        "fixed_read_symbol",
        [q("input"), q("p"), q("257 + fixed_length_index(n)")],
        seq([arw([]), @int.asm_arith_tac]),
      ),
      fixed_fact(
        "fixed_dist_inverse_15",
        [
          q("input"),
          q(
            (
              #|p + fixed_width(257 + fixed_length_index(n)) + EL(fixed_length_index(n), len_extra)
            ),
          ),
          q("fixed_distance_index(d)"),
        ],
        arw([]),
      ),
      have_q(
        q(
          (
            #|!(285 < 257 + fixed_length_index(n)) && !(257 + fixed_length_index(n) < 256) &&
            #|  !(257 + fixed_length_index(n) == 256) &&
            #|  (257 + fixed_length_index(n)) - 257 == fixed_length_index(n) &&
            #|  !(p + fixed_width(257 + fixed_length_index(n)) +
            #|  EL(fixed_length_index(n), len_extra) + 5 == 0) && !(30 <= fixed_distance_index(d))
          ),
        ),
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      arw(
        rules +
        [
          "length_command", "distance_command", "match_command", "fixed_match_end",
        ].map(thm),
      ),
    ]),
    kind="theorem",
    doc="The extra fields invert the RFC tables. The full match reads the evolving seeded history, including overlaps.",
  )
}
