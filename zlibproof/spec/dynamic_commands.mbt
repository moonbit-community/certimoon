// Dynamic fields use the same length and distance partitions as Fast.
// The distance alphabet may be empty until an actual match needs a code.

///|
fn dynamic_token_rules() -> Unit raise {
  let rules = ["phase_command", "token_command"].map(thm) +
    [@pair.thm("FST"), @pair.thm("SND")]
  let _ = lemma_q(
    "dynamic_read_symbol",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ ls : List[Num], ∀ j : Num,
        #|  (valid_litlen_tree(ls) || valid_distance_tree(ls)) &&
        #|    dynamic_symbol(input, p, ls, j) →
        #|  decode_symbol(input, p, ls, 15) == (j, p + EL(j, ls)) && !(p + EL(j, ls) == 0)
      ),
    ),
    seq([
      gz_gen,
      @tactics.disch_tac,
      @tactics.match_mp_tac(thm("dynamic_symbol_inverse")),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      rw([
        thm("valid_litlen_tree"),
        thm("valid_distance_tree"),
        thm("dynamic_symbol"),
        @equal.gsym(@lists.thm("ALL_EL")),
        arith_q(q("1 <= 15")),
      ]),
      gz_strip,
      arw([]),
      @tactics.try_tac(@tactics.first_x_assum(t => mp_at(t, [q("j")]))),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
  // b is a schematic byte in this rewrite rule. Keep it free.
  let _ = lemma_q(
    "dynamic_literal_inverse",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ seed : List[Word[8]], ∀ h : List[Word[8]],
        #|∀ last : Bool, ∀ ll : List[Num], ∀ dl : List[Num],
        #|  valid_litlen_tree(ll) && dynamic_symbol(input, p, ll, val(b)) →
        #|  phase_command(Tokens(last, ll, dl), seed, 32768, input, p, h) ==
        #|    (false, ZState(p + EL(val(b), ll), CONS(b, h), Tokens(last, ll, dl)))
      ),
    ),
    seq([
      gz_strip,
      @quote.assume_at(thm("val_byte_bound"), [q("b")]),
      fixed_fact(
        "dynamic_read_symbol",
        [q("input"), q("p"), q("ll"), q("val(b)")],
        arw([]),
      ),
      have_q(q("!(285 < val(b))"), @int.asm_arith_tac),
      arw(rules + [@words.thm("WORD_VAL")]),
    ]),
    params=[@kernel.mk_var("b", @quote.elab_type(@quote.qty("Word[8]")))],
    kind="theorem",
  )
  let _ = lemma_q(
    "dynamic_eob_inverse",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ seed : List[Word[8]], ∀ h : List[Word[8]],
        #|∀ last : Bool, ∀ ll : List[Num], ∀ dl : List[Num],
        #|  valid_litlen_tree(ll) && dynamic_symbol(input, p, ll, 256) →
        #|  phase_command(Tokens(last, ll, dl), seed, 32768, input, p, h) ==
        #|    (last, ZState(p + EL(256, ll), h, Header))
      ),
    ),
    seq([
      gz_strip,
      fixed_fact(
        "dynamic_read_symbol",
        [q("input"), q("p"), q("ll"), q("256")],
        arw([]),
      ),
      arw(rules + [arith_q(q("!(285 < 256) && !(256 < 256)"))]),
    ]),
    kind="theorem",
  )
  def_q(
    "dynamic_match_end",
    q(
      (
        #|dynamic_match_end(p, n, d, ll, dl) ==
        #|  (p : Num) + EL(257 + fixed_length_index((n : Num)), (ll : List[Num])) +
        #|  EL(fixed_length_index((n : Num)), len_extra) +
        #|  EL(fixed_distance_index((d : Num)), (dl : List[Num])) +
        #|  EL(fixed_distance_index((d : Num)), dist_extra)
      ),
    ),
  )
  def_q(
    "dynamic_match_fields",
    q(
      (
        #|dynamic_match_fields(input, p, n, d, ll, dl) ==
        #|  (dynamic_symbol(input, p, ll, 257 + fixed_length_index((n : Num))) &&
        #|  fixed_field(input, (p : Num) +
        #|  EL(257 + fixed_length_index((n : Num)), (ll : List[Num])),
        #|  EL(fixed_length_index((n : Num)), len_extra),
        #|  n - EL(fixed_length_index((n : Num)), len_base)) &&
        #|  dynamic_symbol(input,
        #|  (p : Num) + EL(257 + fixed_length_index((n : Num)), (ll : List[Num])) +
        #|  EL(fixed_length_index((n : Num)), len_extra), dl,
        #|  fixed_distance_index((d : Num))) &&
        #|  fixed_field(input, (p : Num) +
        #|  EL(257 + fixed_length_index((n : Num)), (ll : List[Num])) +
        #|  EL(fixed_length_index((n : Num)), len_extra) +
        #|  EL(fixed_distance_index((d : Num)), (dl : List[Num])),
        #|  EL(fixed_distance_index((d : Num)), dist_extra),
        #|  d - EL(fixed_distance_index((d : Num)), dist_base)))
      ),
    ),
  )
  let _ = lemma_q(
    "dynamic_match_inverse",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ seed : List[Word[8]], ∀ h : List[Word[8]],
        #|∀ last : Bool, ∀ ll : List[Num], ∀ dl : List[Num], ∀ n : Num, ∀ d : Num,
        #|  valid_litlen_tree(ll) && valid_distance_tree(dl) && 3 <= n && n <= 258 &&
        #|    1 <= d && d <= 32768 && d <= LENGTH(h) + LENGTH(seed) &&
        #|    dynamic_match_fields(input, p, n, d, ll, dl) →
        #|  phase_command(Tokens(last, ll, dl), seed, 32768, input, p, h) ==
        #|    (false, ZState(dynamic_match_end(p, n, d, ll, dl), seed_copy(n, d, h, seed),
        #|    Tokens(last, ll, dl)))
      ),
    ),
    seq([
      rw([thm("dynamic_match_fields"), thm("fixed_field")]),
      gz_strip,
      fixed_fact("fixed_length_index_correct", [q("n")], arw([])),
      fixed_fact("fixed_distance_index_correct", [q("d")], arw([])),
      fixed_fact(
        "dynamic_read_symbol",
        [q("input"), q("p"), q("ll"), q("257 + fixed_length_index(n)")],
        arw([]),
      ),
      fixed_fact(
        "dynamic_read_symbol",
        [
          q("input"),
          q(
            "p + EL(257 + fixed_length_index(n), ll) + EL(fixed_length_index(n), len_extra)",
          ),
          q("dl"),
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
            #|  !(30 <= fixed_distance_index(d))
          ),
        ),
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      arw(
        rules +
        [
          "length_command", "distance_command", "match_command", "dynamic_match_end",
        ].map(thm),
      ),
    ]),
    kind="theorem",
  )
}

///|
fn standard_rules() -> Unit raise {
  dynamic_token_rules()
  dynamic_emit_rules()
  standard_walk_rules()
  dynamic_block_rules()
  standard_inflate_rules()
  standard_framing_rules()
  standard_cost_rules()
}
