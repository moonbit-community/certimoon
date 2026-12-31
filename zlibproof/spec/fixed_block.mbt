///|
fn fixed_block_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let _ = lemma_q(
    "fixed_tokens_inverse",
    q(
      (
        #|∀ ts : List[FixedToken], ∀ input : List[Word[8]], ∀ p : Num,
        #|∀ seed : List[Word[8]], ∀ prior : List[Word[8]], ∀ last : Bool,
        #|∀ xs : List[Word[8]], ∀ k : Num, ∀ q : Num,
        #|  tokens_ok(ts, seed, prior) && write_fields(token_stream(ts), input, p) &&
        #|    LENGTH(token_replay(ts, prior)) <= LENGTH(xs) &&
        #|    fast_path(k, input, seed, xs,
        #|    ZState(field_end(token_stream(ts), p), token_replay(ts, prior),
        #|    Tokens(last, fixed_litlen_lengths, fixed_dist_lengths)), q) →
        #|  LENGTH(prior) <= LENGTH(xs) &&
        #|    fast_path(LENGTH(ts) + k, input, seed, xs,
        #|    ZState(p, prior, Tokens(last, fixed_litlen_lengths, fixed_dist_lengths)), q)
      ),
    ),
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        seq([
          rw(
            [l("LENGTH"), a("ADD_CLAUSES")] +
            [
              "tokens_ok", "token_stream", "token_replay", "write_fields", "field_end",
            ].map(thm),
          ),
        ]),
        seq([
          rw(
            [l("LENGTH"), a("ADD_CLAUSES")] +
            [
              "tokens_ok", "token_stream", "token_replay", "write_fields_append",
              "field_end_append",
            ].map(thm),
          ),
          gz_gen,
          @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
          @tactics.first_x_assum(t => {
            mp_at(t, [
              q("input"),
              q("field_end(token_fields(h), p)"),
              q("seed"),
              q("token_push(h, prior)"),
              q("last"),
              q("xs"),
              q("k"),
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
            "fixed_token_range",
            [
              q("input"),
              q("p"),
              q("seed"),
              q("prior"),
              q("last"),
              q("xs"),
              q("h"),
            ],
            arw([]),
          ),
          arw([thm("fast_path")]),
          exists_q(
            q(
              (
                #|ZState(field_end(token_fields(h), p), token_push(h, prior),
                #|  Tokens(last, fixed_litlen_lengths, fixed_dist_lengths))
              ),
            ),
          ),
          arw([]),
        ]),
      ]),
    ),
    kind="theorem",
  )
  let con = ["fast_range", "cursor", "history", "produced"].map(thm)
  let _ = lemma_q(
    "fixed_eob_range",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ seed : List[Word[8]],
        #|∀ prior : List[Word[8]], ∀ last : Bool, ∀ xs : List[Word[8]],
        #|  fixed_field(input, p, 7, 0) && LENGTH(prior) <= LENGTH(xs) →
        #|  fast_range(input, seed, xs,
        #|    ZState(p, prior, Tokens(last, fixed_litlen_lengths, fixed_dist_lengths)), last,
        #|    ZState(p + 7, prior, Header))
      ),
    ),
    seq([
      gz_strip,
      rw(con),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            rw([thm("fast_emit")]),
            exists_q(q("p")),
            exists_q(q("prior")),
            exists_q(q("last")),
            @tactics.disj2_tac,
            @tactics.disj2_tac,
            @tactics.disj2_tac,
            @tactics.disj1_tac,
            rw(
              [
                "fixed_symbol_field", "fixed_litlen", "fixed_code", "fixed_width",
              ].map(thm),
            ),
            store_calc,
            rw([]),
            rw([
              arith_q(q("7 == SUC(SUC(SUC(SUC(SUC(SUC(SUC(0)))))))")),
              thm("reverse_bits"),
            ]),
            store_calc,
            arw([]),
          ]),
          seq([
            @tactics.rule_assum_tac(
              @simp.rewrite_rule(ths([thm("fixed_field"), thm("in_bits")])),
            ),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma_q(
    "fixed_header_range",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ seed : List[Word[8]],
        #|∀ prior : List[Word[8]], ∀ last : Bool, ∀ xs : List[Word[8]],
        #|  fixed_field(input, p, 3, if last { 3 } else { 2 }) &&
        #|    LENGTH(prior) <= LENGTH(xs) →
        #|  fast_range(input, seed, xs, ZState(p, prior, Header), false,
        #|    ZState(p + 3, prior, Tokens(last, fixed_litlen_lengths, fixed_dist_lengths)))
      ),
    ),
    seq([
      rw([thm("fixed_field")]),
      gz_strip,
      rw(con),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            rw([thm("fast_emit")]),
            exists_q(q("p")),
            exists_q(q("prior")),
            exists_q(q("last")),
            @tactics.disj1_tac,
            arw([]),
            mp_at(thm("stream_bit_bound"), [q("input"), q("p")]),
            @tactics.rule_assum_tac(
              @simp.rewrite_rule(
                ths([arith_q(q("3 == SUC(2)")), thm("le_bits")]),
              ),
            ),
            @tactics.disch_tac,
            cases_q(q("last")),
            @tactics.pop_assum(t => {
              seq([
                @tactics.rule_assum_tac(@simp.rewrite_rule(ths([t]))),
                rw([t]),
              ])
            }),
            have_q(q("le_bits(input, p + 1, 2) == 1"), @int.asm_arith_tac),
            @int.asm_arith_tac,
          ]),
          seq([
            @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("in_bits")]))),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )
}

///|
fn fixed_composition_rules() -> Unit raise {
  def_q(
    "fast_continue",
    q(
      (
        #|fast_continue(k, input, seed, xs, last, p, prior, q) ==
        #|  (if last { k == 0 && p == q &&
        #|  prior == REVERSE(xs) } else { ∃ j : Num, k == SUC(j) &&
        #|  fast_path(j, input, seed, xs, ZState(p, prior, Header), q) })
      ),
    ),
  )
  let _ = lemma_q(
    "fast_continue_path",
    q(
      (
        #|∀ k : Num, ∀ input : List[Word[8]], ∀ seed : List[Word[8]], ∀ xs : List[Word[8]],
        #|∀ s : ZState, ∀ last : Bool, ∀ p : Num, ∀ prior : List[Word[8]], ∀ q : Num,
        #|  fast_range(input, seed, xs, s, last, ZState(p, prior, Header)) &&
        #|    fast_continue(k, input, seed, xs, last, p, prior, q) →
        #|  fast_path(k, input, seed, xs, s, q)
      ),
    ),
    seq([
      gz_gen,
      rw([thm("fast_continue")]),
      @class.cond_cases_tac,
      arw([]),
      gz_strip,
      @logic.subst_vars(),
      arw([thm("fast_path")]),
      exists_q(q("ZState(p, prior, Header)")),
      arw([]),
    ]),
  )
  let _ = lemma_q(
    "fixed_block_inverse",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ seed : List[Word[8]],
        #|∀ prior : List[Word[8]], ∀ last : Bool, ∀ xs : List[Word[8]], ∀ k : Num,
        #|∀ q : Num, ∀ ts : List[FixedToken],
        #|  tokens_ok(ts, seed, prior) &&
        #|    write_fields(fixed_block_fields(last, ts), input, p) &&
        #|    LENGTH(token_replay(ts, prior)) <= LENGTH(xs) &&
        #|    fast_continue(k, input, seed, xs, last, field_end(token_stream(ts), p + 3) + 7,
        #|    token_replay(ts, prior), q) →
        #|  fast_path(SUC(LENGTH(ts) + k), input, seed, xs, ZState(p, prior, Header), q)
      ),
    ),
    seq([
      rw(
        ["fixed_block_fields", "write_fields", "write_fields_append"].map(thm) +
        [@pair.thm("FST"), @pair.thm("SND")],
      ),
      gz_strip,
      fixed_fact(
        "fixed_eob_range",
        [
          q("input"),
          q("field_end(token_stream(ts), p + 3)"),
          q("seed"),
          q("token_replay(ts, prior)"),
          q("last"),
          q("xs"),
        ],
        arw([]),
      ),
      fixed_fact(
        "fast_continue_path",
        [
          q("k"),
          q("input"),
          q("seed"),
          q("xs"),
          q(
            (
              #|ZState(field_end(token_stream(ts), p + 3), token_replay(ts, prior),
              #|  Tokens(last, fixed_litlen_lengths, fixed_dist_lengths))
            ),
          ),
          q("last"),
          q("field_end(token_stream(ts), p + 3) + 7"),
          q("token_replay(ts, prior)"),
          q("q"),
        ],
        arw([]),
      ),
      fixed_fact(
        "fixed_tokens_inverse",
        [
          q("ts"),
          q("input"),
          q("p + 3"),
          q("seed"),
          q("prior"),
          q("last"),
          q("xs"),
          q("k"),
          q("q"),
        ],
        arw([]),
      ),
      rw([thm("fast_path")]),
      exists_q(
        q(
          "ZState(p + 3, prior, Tokens(last, fixed_litlen_lengths, fixed_dist_lengths))",
        ),
      ),
      arw([]),
      @tactics.match_mp_tac(thm("fixed_header_range")),
      arw([]),
    ]),
    kind="theorem",
    doc="The header, any sequence of validated literal or match tokens and the EOB compose at an arbitrary bit offset. A non-final EOB passes the unrounded bit cursor to the next block.",
  )
  let _ = lemma_q(
    "fixed_block_width",
    q(
      (
        #|∀ last : Bool, ∀ ts : List[FixedToken],
        #|  SND(encode_fixed_block(last, ts)) == 3 + SND(pack_fields(token_stream(ts))) + 7
      ),
    ),
    seq([
      gz_gen,
      mp_at(thm("field_end_width"), [q("fixed_block_fields(last, ts)"), q("0")]),
      rw([thm("encode_fixed_block")]),
      @simp.once_rewrite_tac(ths([thm("fixed_block_fields")])),
      rw([
        thm("field_end"),
        thm("field_end_append"),
        @pair.thm("FST"),
        @arith.thm("ADD_CLAUSES"),
      ]),
      rw([thm("field_end_width")]),
      @int.arith_tac,
    ]),
    kind="theorem",
  )
}
