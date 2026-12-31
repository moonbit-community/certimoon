// A packet uses the same logical tokens as the matcher. Only the fields
// and their widths depend on the proposed trees. Positions are absolute,
// so a non-final packet can pass its bit carry to any following block.

///|
fn dynamic_block_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let cons = ["standard_range", "cursor", "history", "produced"].map(thm) +
    [l("LENGTH"), l("LENGTH_APPEND"), l("LENGTH_REVERSE")]
  let build = (i : Int32, extra : Array[@quote.Quote]) => {
    seq(
      [
        rw([thm("standard_emit")]),
        @tactics.disj2_tac,
        rw([thm("dynamic_emit")]),
      ] +
      [@quote.exists_l_tac([q("p"), q("h"), q("last"), q("ll"), q("dl")])] +
      [arw([])] +
      Array::make(i, @tactics.disj2_tac) +
      (if i == 3 { [] } else { [@tactics.disj1_tac] }) +
      [@quote.exists_l_tac(extra)] +
      [arw([])],
    )
  }
  let bounds = seq([
    rw([thm("dynamic_match_end")]),
    @tactics.rule_assum_tac(
      @simp.rewrite_rule(
        ths([
          thm("dynamic_match_fields"),
          thm("dynamic_symbol"),
          thm("fixed_field"),
          thm("in_bits"),
          l("LENGTH"),
          l("LENGTH_APPEND"),
          l("LENGTH_REVERSE"),
        ]),
      ),
    ),
    @logic.split_conjs(),
    @int.asm_arith_tac,
  ])
  let _ = lemma_q(
    "dynamic_byte_range",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ seed : List[Word[8]], ∀ h : List[Word[8]],
        #|∀ last : Bool, ∀ ll : List[Num], ∀ dl : List[Num], ∀ xs : List[Word[8]],
        #|∀ b : Word[8],
        #|  valid_litlen_tree(ll) && valid_distance_tree(dl) &&
        #|    dynamic_symbol(input, p, ll, val(b)) && LENGTH(CONS(b, h)) <= LENGTH(xs) →
        #|  standard_range(input, seed, xs, ZState(p, h, Tokens(last, ll, dl)), false,
        #|    ZState(p + EL(val(b), ll), CONS(b, h), Tokens(last, ll, dl)))
      ),
    ),
    seq([
      gz_strip,
      rw(cons),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([build(1, [q("b")]), bounds]),
      ),
    ]),
  )
  let _ = lemma_q(
    "dynamic_copy_range",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ seed : List[Word[8]], ∀ h : List[Word[8]],
        #|∀ last : Bool, ∀ ll : List[Num], ∀ dl : List[Num], ∀ xs : List[Word[8]],
        #|∀ x : List[Word[8]], ∀ d : Num,
        #|  valid_litlen_tree(ll) && valid_distance_tree(dl) && 3 <= LENGTH(x) &&
        #|    LENGTH(x) <= 258 && match_span(APPEND(seed, REVERSE(h)), x, d) &&
        #|    dynamic_match_fields(input, p, LENGTH(x), d, ll, dl) &&
        #|    LENGTH(APPEND(REVERSE(x), h)) <= LENGTH(xs) →
        #|  standard_range(input, seed, xs, ZState(p, h, Tokens(last, ll, dl)), false,
        #|    ZState(dynamic_match_end(p, LENGTH(x), d, ll, dl), APPEND(REVERSE(x), h),
        #|    Tokens(last, ll, dl)))
      ),
    ),
    seq([
      gz_strip,
      rw(cons),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([build(2, [q("x"), q("d")]), bounds]),
      ),
    ]),
  )
  prim_q(
    "dynamic_token",
    q(
      (
        #|dynamic_token(EmitByte(b), input, p, ll, (dl : List[Num]), r) ==
        #|  (dynamic_symbol(input, p, ll, val(b)) && r == p + EL(val(b), ll)) &&
        #|  dynamic_token(EmitMatch(x, d), input, p, ll, dl, r) ==
        #|  (dynamic_match_fields(input, p, LENGTH(x), d, ll, dl) &&
        #|  r == dynamic_match_end(p, LENGTH(x), d, ll, dl))
      ),
    ),
    on="fixedToken",
  )
  let _ = lemma_q(
    "dynamic_token_range",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ seed : List[Word[8]], ∀ h : List[Word[8]],
        #|∀ last : Bool, ∀ ll : List[Num], ∀ dl : List[Num], ∀ xs : List[Word[8]],
        #|∀ u : FixedToken, ∀ r : Num,
        #|  valid_litlen_tree(ll) && valid_distance_tree(dl) && token_ok(u, seed, h) &&
        #|    dynamic_token(u, input, p, ll, dl, r) &&
        #|    LENGTH(token_push(u, h)) <= LENGTH(xs) →
        #|  LENGTH(h) <= LENGTH(xs) &&
        #|    standard_range(input, seed, xs, ZState(p, h, Tokens(last, ll, dl)), false,
        #|    ZState(r, token_push(u, h), Tokens(last, ll, dl)))
      ),
    ),
    seq([
      gz_gen,
      @quote.with_inst(@ind_types.cases("fixedToken"), [q("u")], t0 => {
        @tactics.struct_cases_tac(t0)
      }),
      rw(["dynamic_token", "token_ok", "token_push"].map(thm)),
      gz_strip,
      store_simp([thm("dynamic_byte_range"), thm("dynamic_copy_range")]),
      bounds,
    ]),
  )
  prim_q(
    "dynamic_payload",
    q(
      (
        #|dynamic_payload((NIL : List[FixedToken]), (input : List[Word[8]]), (p : Num),
        #|  (ll : List[Num]), (dl : List[Num]), (z : Num)) == (p == z) &&
        #|  dynamic_payload(CONS(u, ts), input, p, ll, dl, z) ==
        #|  (∃ r : Num, dynamic_token(u, input, p, ll, dl, r) &&
        #|  dynamic_payload(ts, input, r, ll, dl, z))
      ),
    ),
    on="list",
  )
  let _ = lemma_q(
    "dynamic_tokens_inverse",
    q(
      (
        #|∀ ts : List[FixedToken], ∀ input : List[Word[8]], ∀ p : Num,
        #|∀ seed : List[Word[8]], ∀ prior : List[Word[8]], ∀ last : Bool, ∀ ll : List[Num],
        #|∀ dl : List[Num], ∀ xs : List[Word[8]], ∀ k : Num, ∀ z : Num, ∀ q : Num,
        #|  valid_litlen_tree(ll) && valid_distance_tree(dl) && tokens_ok(ts, seed, prior) &&
        #|    dynamic_payload(ts, input, p, ll, dl, z) &&
        #|    LENGTH(token_replay(ts, prior)) <= LENGTH(xs) &&
        #|    standard_path(k, input, seed, xs,
        #|    ZState(z, token_replay(ts, prior), Tokens(last, ll, dl)), q) →
        #|  LENGTH(prior) <= LENGTH(xs) &&
        #|    standard_path(LENGTH(ts) + k, input, seed, xs,
        #|    ZState(p, prior, Tokens(last, ll, dl)), q)
      ),
    ),
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        seq([
          rw(
            [l("LENGTH"), a("ADD_CLAUSES")] +
            ["tokens_ok", "dynamic_payload", "token_replay"].map(thm),
          ),
          gz_strip,
          arw([]),
        ]),
        seq([
          rw(
            [l("LENGTH"), a("ADD_CLAUSES")] +
            ["tokens_ok", "dynamic_payload", "token_replay"].map(thm),
          ),
          gz_gen,
          @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
          @tactics.first_x_assum(t => {
            mp_at(t, [
              q("input"),
              q("r"),
              q("seed"),
              q("token_push(h, prior)"),
              q("last"),
              q("ll"),
              q("dl"),
              q("xs"),
              q("k"),
              q("z"),
              q("q"),
            ])
          }),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              arw([]),
              @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
            ]),
          ),
          fixed_fact(
            "dynamic_token_range",
            [
              q("input"),
              q("p"),
              q("seed"),
              q("prior"),
              q("last"),
              q("ll"),
              q("dl"),
              q("xs"),
              q("h"),
              q("r"),
            ],
            arw([]),
          ),
          arw([thm("standard_path")]),
          exists_q(q("ZState(r, token_push(h, prior), Tokens(last, ll, dl))")),
          arw([]),
        ]),
      ]),
    ),
    kind="theorem",
  )
  let _ = lemma_q(
    "dynamic_eob_range",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ seed : List[Word[8]], ∀ h : List[Word[8]],
        #|∀ last : Bool, ∀ ll : List[Num], ∀ dl : List[Num], ∀ xs : List[Word[8]],
        #|  valid_litlen_tree(ll) && valid_distance_tree(dl) &&
        #|    dynamic_symbol(input, p, ll, 256) && LENGTH(h) <= LENGTH(xs) →
        #|  standard_range(input, seed, xs, ZState(p, h, Tokens(last, ll, dl)), last,
        #|    ZState(p + EL(256, ll), h, Header))
      ),
    ),
    seq([
      gz_strip,
      rw(cons),
      @tactics.thenl(@tactics.conj_tac, @list.List([build(3, []), bounds])),
    ]),
  )
  let _ = lemma_q(
    "dynamic_header_range",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ seed : List[Word[8]], ∀ h : List[Word[8]],
        #|∀ last : Bool, ∀ ll : List[Num], ∀ dl : List[Num], ∀ xs : List[Word[8]],
        #|∀ n : Num, ∀ cl : List[Num], ∀ r : Num,
        #|  valid_litlen_tree(ll) && valid_distance_tree(dl) && in_bits(input, p, 3) &&
        #|    ((stream_bit(input, p) == 1) == last) && le_bits(input, p + 1, 2) == 2 &&
        #|    dynamic_header_fields(input, p + 3, n, cl, ll, dl, r) && p < r &&
        #|    r <= 8 * LENGTH(input) && LENGTH(h) <= LENGTH(xs) →
        #|  standard_range(input, seed, xs, ZState(p, h, Header), false,
        #|    ZState(r, h, Tokens(last, ll, dl)))
      ),
    ),
    seq([
      gz_strip,
      rw(cons),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          build(0, [q("n"), q("cl"), q("r")]),
          seq([arw([]), @int.asm_arith_tac]),
        ]),
      ),
    ]),
  )
  def_q(
    "standard_continue",
    q(
      (
        #|standard_continue(k, input, seed, xs, last, p, h, q) ==
        #|  (if last { k == 0 && p == q && h == REVERSE(xs) } else { ∃ j : Num, k == SUC(j) &&
        #|  standard_path(j, input, seed, xs, ZState(p, h, Header), q) })
      ),
    ),
  )
  let _ = lemma_q(
    "standard_continue_path",
    q(
      (
        #|∀ k : Num, ∀ input : List[Word[8]], ∀ seed : List[Word[8]], ∀ xs : List[Word[8]],
        #|∀ s : ZState, ∀ last : Bool, ∀ p : Num, ∀ h : List[Word[8]], ∀ q : Num,
        #|  standard_range(input, seed, xs, s, last, ZState(p, h, Header)) &&
        #|    standard_continue(k, input, seed, xs, last, p, h, q) →
        #|  standard_path(k, input, seed, xs, s, q)
      ),
    ),
    seq([
      gz_gen,
      rw([thm("standard_continue")]),
      @class.cond_cases_tac,
      arw([]),
      gz_strip,
      @logic.subst_vars(),
      arw([thm("standard_path")]),
      exists_q(q("ZState(p, h, Header)")),
      arw([]),
    ]),
  )
  let _ = lemma_q(
    "dynamic_block_inverse",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ seed : List[Word[8]], ∀ h : List[Word[8]],
        #|∀ last : Bool, ∀ ll : List[Num], ∀ dl : List[Num], ∀ xs : List[Word[8]],
        #|∀ n : Num, ∀ cl : List[Num], ∀ r : Num, ∀ ts : List[FixedToken], ∀ z : Num,
        #|∀ k : Num, ∀ q : Num,
        #|  valid_litlen_tree(ll) && valid_distance_tree(dl) && in_bits(input, p, 3) &&
        #|    ((stream_bit(input, p) == 1) == last) && le_bits(input, p + 1, 2) == 2 &&
        #|    dynamic_header_fields(input, p + 3, n, cl, ll, dl, r) && p < r &&
        #|    r <= 8 * LENGTH(input) && tokens_ok(ts, seed, h) &&
        #|    dynamic_payload(ts, input, r, ll, dl, z) && dynamic_symbol(input, z, ll, 256) &&
        #|    LENGTH(token_replay(ts, h)) <= LENGTH(xs) &&
        #|    standard_continue(k, input, seed, xs, last, z + EL(256, ll),
        #|    token_replay(ts, h), q) →
        #|  standard_path(SUC(LENGTH(ts) + k), input, seed, xs, ZState(p, h, Header), q)
      ),
    ),
    seq([
      gz_strip,
      fixed_fact(
        "dynamic_eob_range",
        [
          q("input"),
          q("z"),
          q("seed"),
          q("token_replay(ts, h)"),
          q("last"),
          q("ll"),
          q("dl"),
          q("xs"),
        ],
        arw([]),
      ),
      fixed_fact(
        "standard_continue_path",
        [
          q("k"),
          q("input"),
          q("seed"),
          q("xs"),
          q("ZState(z, token_replay(ts, h), Tokens(last, ll, dl))"),
          q("last"),
          q("z + EL(256, ll)"),
          q("token_replay(ts, h)"),
          q("q"),
        ],
        arw([]),
      ),
      fixed_fact(
        "dynamic_tokens_inverse",
        [
          q("ts"),
          q("input"),
          q("r"),
          q("seed"),
          q("h"),
          q("last"),
          q("ll"),
          q("dl"),
          q("xs"),
          q("k"),
          q("z"),
          q("q"),
        ],
        arw([]),
      ),
      rw([thm("standard_path")]),
      exists_q(q("ZState(r, h, Tokens(last, ll, dl))")),
      arw([]),
      fixed_fact(
        "dynamic_header_range",
        [
          q("input"),
          q("p"),
          q("seed"),
          q("h"),
          q("last"),
          q("ll"),
          q("dl"),
          q("xs"),
          q("n"),
          q("cl"),
          q("r"),
        ],
        arw([]),
      ),
      arw([]),
    ]),
    kind="theorem",
  )
}
