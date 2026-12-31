///|
fn fixed_pack_rules() -> Unit raise {
  let a = @arith.thm
  let l = @lists.thm
  let pair = [@pair.thm("FST"), @pair.thm("SND")]
  let _ = lemma_q(
    "append_bits_bound",
    q(
      (
        #|∀ n : Num, ∀ k : Num, ∀ x : Num, ∀ y : Num,
        #|  x < EXP(2, n) && y < EXP(2, k) →
        #|  x + EXP(2, n) * y < EXP(2, n + k)
      ),
    ),
    seq([
      gz_strip,
      have_q(
        q("EXP(2, n) * SUC(y) <= EXP(2, n) * EXP(2, k)"),
        seq([@tactics.match_mp_tac(a("LE_MULT2")), @int.asm_arith_tac]),
      ),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([a("MULT_CLAUSES")]))),
      rw([a("EXP_ADD")]),
      @int.asm_arith_tac,
    ]),
  )
  lift_packet_legal()
  let _ = lemma_q(
    "packet_append",
    q(
      (
        #|∀ fs : List[(Num, Num)], ∀ gs : List[(Num, Num)], packet_legal(APPEND(fs, gs)) ==
        #|  (packet_legal(fs) && packet_legal(gs))
      ),
    ),
    seq([
      @lists.list_induct_tac,
      arw([
        thm("packet_legal"),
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
  let unfold = [thm("pack_fields"), thm("packet_legal"), thm("append_bits")] +
    pair
  let _ = lemma_q(
    "pack_fields_bound",
    q(
      (
        #|∀ fs : List[(Num, Num)], packet_legal(fs) →
        #|  FST(pack_fields(fs)) < EXP(2, SND(pack_fields(fs)))
      ),
    ),
    seq([
      @lists.list_induct_tac,
      rw(unfold),
      store_calc,
      rw([]),
      gz_strip,
      @tactics.match_mp_tac(thm("append_bits_bound")),
      store_simp([]),
    ]),
  )
  let _ = lemma_q(
    "pack_fields_inverse",
    q(
      (
        #|∀ fs : List[(Num, Num)], ∀ input : List[Word[8]], ∀ p : Num, ∀ k : Num,
        #|  packet_legal(fs) && in_bits(input, p, SND(pack_fields(fs))) &&
        #|  le_bits(input, p, SND(pack_fields(fs)) + k) == FST(pack_fields(fs)) →
        #|  write_fields(fs, input, p)
      ),
    ),
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        rw([thm("write_fields")]),
        seq([
          rw(
            unfold +
            [thm("write_fields"), thm("in_bits"), @equal.gsym(a("ADD_ASSOC"))],
          ),
          gz_strip,
          mp_at(thm("append_bits_inverse"), [
            q("input"),
            q("p"),
            q("FST((h : (Num, Num)))"),
            q("SND(pack_fields((t : List[(Num, Num)]))) + k"),
            q("SND((h : (Num, Num)))"),
            q("FST(pack_fields((t : List[(Num, Num)])))"),
          ]),
          arw([thm("append_bits"), @pair.thm("FST")]),
          @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
          arw([thm("fixed_field"), thm("in_bits")]),
          @tactics.first_x_assum(t => {
            mp_at(t, [q("input"), q("p + FST((h : (Num, Num)))"), q("k")])
          }),
          arw([thm("in_bits")]),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              @int.asm_arith_tac,
              seq([@tactics.disch_tac, arw([]), @int.asm_arith_tac]),
            ]),
          ),
        ]),
      ]),
    ),
    kind="theorem",
  )
  let _ = lemma_q(
    "token_fields_legal",
    q(
      (
        #|∀ u : FixedToken, ∀ seed : List[Word[8]], ∀ prior : List[Word[8]],
        #|  token_ok(u, seed, prior) →
        #|  packet_legal(token_fields(u)) && 1 <= SND(pack_fields(token_fields(u)))
      ),
    ),
    seq([
      gz_gen,
      @quote.with_inst(@ind_types.cases("fixedToken"), [q("u")], t0 => {
        @tactics.struct_cases_tac(t0)
      }),
      rw(
        unfold +
        ["token_fields", "token_ok", "fixed_litlen", "fixed_dist", "match_span"].map(
          thm,
        ) +
        [thm("reverse_bits_bound")],
      ),
      gz_strip,
      store_simp([
        thm("fixed_length_index_correct"),
        thm("fixed_distance_index_correct"),
      ]),
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([
              mp_at(thm("fixed_width_range"), [q("val(a)")]),
              @int.asm_arith_tac,
            ]),
          ),
          @logic.solve(@int.asm_arith_tac),
        ]),
      ),
    ]),
  )
  let _ = lemma_q(
    "token_stream_legal",
    q(
      (
        #|∀ ts : List[FixedToken], ∀ seed : List[Word[8]], ∀ prior : List[Word[8]],
        #|  tokens_ok(ts, seed, prior) →
        #|  packet_legal(token_stream(ts)) && LENGTH(ts) <= SND(pack_fields(token_stream(ts)))
      ),
    ),
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        seq([rw(unfold + [thm("token_stream"), l("LENGTH")]), @int.arith_tac]),
        seq([
          rw([
            thm("token_stream"),
            thm("tokens_ok"),
            thm("packet_append"),
            l("LENGTH"),
          ]),
          gz_gen,
          @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
          fixed_fact(
            "token_fields_legal",
            [q("h"), q("seed"), q("prior")],
            arw([]),
          ),
          @tactics.first_x_assum(t => {
            mp_at(t, [q("seed"), q("token_push(h, prior)")])
          }),
          arw([]),
          @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
          mp_at(thm("field_end_append"), [
            q("token_fields(h)"),
            q("token_stream(t)"),
            q("0"),
          ]),
          arw([thm("field_end_width")]),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  )
  let _ = lemma_q(
    "fixed_block_legal",
    q(
      (
        #|∀ ts : List[FixedToken], ∀ seed : List[Word[8]], ∀ prior : List[Word[8]],
        #|∀ last : Bool,
        #|  tokens_ok(ts, seed, prior) →
        #|  packet_legal(fixed_block_fields(last, ts)) &&
        #|    SUC(LENGTH(ts)) <= SND(encode_fixed_block(last, ts))
      ),
    ),
    seq([
      gz_strip,
      fixed_fact(
        "token_stream_legal",
        [q("ts"), q("seed"), q("prior")],
        arw([]),
      ),
      arw(
        pair +
        [
          "fixed_block_width", "fixed_block_fields", "packet_legal", "packet_append",
        ].map(thm),
      ),
      store_calc,
      gz_split([]),
      @int.asm_arith_tac,
    ]),
  )
}
