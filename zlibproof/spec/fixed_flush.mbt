///|
fn fixed_flush_rules() -> Unit raise {
  let a = @arith.thm
  let l = @lists.thm
  let app = @equal.gsym(l("APPEND_ASSOC"))
  prim_q(
    "flush_bytes",
    q(
      (
        #|flush_bytes(0, (x : Num)) == (NIL : List[Word[8]]) &&
        #|  flush_bytes(SUC(n), x) == CONS(word(x), flush_bytes(n, DIV(x, 256)))
      ),
    ),
  )
  def_q(
    "write_packet",
    q(
      (
        #|write_packet(fs) ==
        #|  flush_bytes(DIV(SND(pack_fields((fs : List[(Num, Num)]))) + 7, 8),
        #|  FST(pack_fields((fs : List[(Num, Num)]))))
      ),
    ),
  )
  let _ = lemma_q(
    "flush_bytes_length",
    q("∀ n : Num, ∀ x : Num, LENGTH(flush_bytes(n, x)) == n"),
    seq([@nums.induct_tac, arw([thm("flush_bytes"), l("LENGTH")])]),
  )
  let _ = lemma_q(
    "flush_bytes_read",
    q(
      (
        #|∀ n : Num, ∀ x : Num, ∀ p : List[Word[8]], ∀ z : List[Word[8]],
        #|  x < EXP(2, 8 * n) →
        #|  le_bits(APPEND(p, APPEND(flush_bytes(n, x), z)), 8 * LENGTH(p), 8 * n) == x
      ),
    ),
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([rw([thm("le_bits"), a("MULT_CLAUSES"), a("EXP")]), @int.arith_tac]),
        seq([
          rw([
            arith_q(q("∀ j : Num, 8 * SUC(j) == 8 + 8 * j")),
            a("EXP_ADD"),
            thm("flush_bytes"),
          ]),
          store_calc,
          gz_strip,
          @tactics.first_x_assum(t => {
            mp_at(t, [
              q("DIV(x, 256)"),
              q("APPEND(p, [(word(x) : Word[8])])"),
              q("z"),
            ])
          }),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              seq([
                store_simp([a("RDIV_LT_EQ"), arith_q(q("!(256 == 0)"))]),
                @int.asm_arith_tac,
              ]),
              seq([
                rw([app, l("LENGTH_APPEND"), l("LENGTH"), l("APPEND")]),
                store_calc,
                @tactics.disch_then(t => {
                  rw([
                    thm("store_read_split"),
                    thm("store_read8"),
                    thm("zbyte"),
                    l("EL_APPEND"),
                    arith_q(
                      q(
                        "∀ i : Num, !(i < i) && i - i == 0 && 8 * i + 8 == 8 * (i + 1)",
                      ),
                    ),
                    l("EL"),
                    l("HD"),
                    t,
                    @words.thm("VAL_WORD"),
                    @words.thm("DIMINDEX_8"),
                  ])
                }),
                store_calc,
                mp_at(a("DIVISION"), [q("x"), q("256")]),
                @int.arith_tac,
              ]),
            ]),
          ),
        ]),
      ]),
    ),
    kind="theorem",
  )
  let _ = lemma_q(
    "write_packet_inverse",
    q(
      (
        #|∀ fs : List[(Num, Num)], ∀ p : List[Word[8]], ∀ z : List[Word[8]],
        #|  packet_legal(fs) →
        #|  write_fields(fs, APPEND(p, APPEND(write_packet((fs : List[(Num, Num)])), z)),
        #|  8 * LENGTH(p)) &&
        #|  LENGTH(write_packet(fs)) ==
        #|  DIV(SND(pack_fields((fs : List[(Num, Num)]))) + 7, 8) &&
        #|  SND(pack_fields((fs : List[(Num, Num)]))) <= 8 * LENGTH(write_packet(fs))
      ),
    ),
    seq([
      gz_gen,
      @tactics.disch_tac,
      have_q(
        q(
          (
            #|SND(pack_fields((fs : List[(Num, Num)]))) <= 8 *
            #|  DIV(SND(pack_fields((fs : List[(Num, Num)]))) + 7, 8)
          ),
        ),
        seq([
          mp_at(a("DIVISION"), [
            q("SND(pack_fields((fs : List[(Num, Num)]))) + 7"),
            q("8"),
          ]),
          @int.arith_tac,
        ]),
      ),
      have_q(
        q(
          (
            #|FST(pack_fields((fs : List[(Num, Num)]))) < EXP(2,
            #|  8 * DIV(SND(pack_fields((fs : List[(Num, Num)]))) + 7, 8))
          ),
        ),
        seq([
          fixed_fact(
            "pack_fields_bound",
            [q("(fs : List[(Num, Num)])")],
            arw([]),
          ),
          have_q(
            q(
              (
                #|EXP(2, SND(pack_fields((fs : List[(Num, Num)])))) <= EXP(2,
                #|  8 * DIV(SND(pack_fields((fs : List[(Num, Num)]))) + 7, 8))
              ),
            ),
            seq([rw([a("LE_EXP")]), @int.asm_arith_tac]),
          ),
          @int.asm_arith_tac,
        ]),
      ),
      fixed_fact(
        "flush_bytes_read",
        [
          q("DIV(SND(pack_fields((fs : List[(Num, Num)]))) + 7, 8)"),
          q("FST(pack_fields((fs : List[(Num, Num)])))"),
          q("p"),
          q("z"),
        ],
        arw([]),
      ),
      mp_at(thm("pack_fields_inverse"), [
        q("(fs : List[(Num, Num)])"),
        q("APPEND(p, APPEND(write_packet((fs : List[(Num, Num)])), z))"),
        q("8 * LENGTH(p)"),
        q(
          (
            #|8 * DIV(SND(pack_fields((fs : List[(Num, Num)]))) + 7, 8) -
            #|  SND(pack_fields((fs : List[(Num, Num)])))
          ),
        ),
      ]),
      have_q(
        q(
          (
            #|SND(pack_fields((fs : List[(Num, Num)]))) +
            #|  (8 * DIV(SND(pack_fields((fs : List[(Num, Num)]))) + 7, 8) -
            #|  SND(pack_fields((fs : List[(Num, Num)])))) ==
            #|  8 * DIV(SND(pack_fields((fs : List[(Num, Num)]))) + 7, 8)
          ),
        ),
        @int.asm_arith_tac,
      ),
      have_q(
        q(
          (
            #|in_bits(APPEND(p, APPEND(write_packet((fs : List[(Num, Num)])), z)), 8 * LENGTH(p),
            #|  SND(pack_fields((fs : List[(Num, Num)]))))
          ),
        ),
        seq([
          rw([
            thm("write_packet"),
            thm("flush_bytes_length"),
            thm("in_bits"),
            l("LENGTH_APPEND"),
          ]),
          @int.asm_arith_tac,
        ]),
      ),
      arw([]),
      arw([thm("write_packet"), thm("flush_bytes_length")]),
    ]),
    kind="theorem",
  )
}

///|
fn fixed_wire_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  def_q(
    "spec_fixed_block",
    q("spec_fixed_block(ts) == write_packet(fixed_block_fields(true, ts))"),
  )
  let _ = lemma_q(
    "fixed_block_wire",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ ts : List[FixedToken],
        #|  tokens_ok(ts, seed, NIL) →
        #|  fast_wire(seed, REVERSE(token_replay(ts, (NIL : List[Word[8]]))),
        #|    spec_fixed_block(ts))
      ),
    ),
    seq([
      rw([thm("fast_wire"), thm("spec_fixed_block")]),
      gz_strip,
      fixed_fact(
        "fixed_block_legal",
        [q("ts"), q("seed"), q("(NIL : List[Word[8]])"), q("true")],
        arw([]),
      ),
      fixed_fact(
        "write_packet_inverse",
        [q("fixed_block_fields(true, ts)"), q("p"), q("z")],
        arw([]),
      ),
      exists_q(q("SUC(LENGTH(ts))")),
      exists_q(q("8 * LENGTH(p) + 3 + SND(pack_fields(token_stream(ts))) + 7")),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            @tactics.rule_assum_tac(
              @simp.rewrite_rule(ths([thm("encode_fixed_block")])),
            ),
            @int.asm_arith_tac,
          ]),
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([
              seq([
                have_q(
                  q(
                    (
                      #|(8 * LENGTH(p) + 3 + SND(pack_fields(token_stream(ts))) + 7) + 7 ==
                      #|  8 * LENGTH(p) + (SND(encode_fixed_block(true, ts)) + 7)
                    ),
                  ),
                  seq([rw([thm("fixed_block_width")]), @int.arith_tac]),
                ),
                arw([thm("encode_fixed_block")]),
                store_simp([a("DIV_MULT_ADD"), arith_q(q("!(8 == 0)"))]),
              ]),
              seq([
                mp_at(thm("fixed_block_inverse"), [
                  q(
                    "APPEND(p, APPEND(write_packet(fixed_block_fields(true, ts)), z))",
                  ),
                  q("8 * LENGTH(p)"),
                  q("seed"),
                  q("(NIL : List[Word[8]])"),
                  q("true"),
                  q("REVERSE(token_replay(ts, (NIL : List[Word[8]])))"),
                  q("0"),
                  q(
                    "8 * LENGTH(p) + 3 + SND(pack_fields(token_stream(ts))) + 7",
                  ),
                  q("ts"),
                ]),
                @tactics.thenl(
                  @tactics.ants_tac,
                  @list.List([
                    arw([
                      thm("fast_continue"),
                      l("REVERSE_REVERSE"),
                      l("LENGTH_REVERSE"),
                      a("LE_REFL"),
                      thm("field_end_width"),
                    ]),
                    rw([a("ADD_CLAUSES"), thm("initial_state")]),
                  ]),
                ),
              ]),
            ]),
          ),
        ]),
      ),
    ]),
    kind="theorem",
    doc="A concrete byte stream computed solely from tokens satisfies the field relation under any byte prefix and suffix.",
  )
  let _ = lemma_q(
    "spec_fixed_block_inverse",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ ts : List[FixedToken], ∀ z : List[Word[8]], ∀ cap : Num,
        #|  tokens_ok(ts, seed, NIL) &&
        #|    LENGTH(REVERSE(token_replay(ts, (NIL : List[Word[8]])))) <= cap →
        #|  spec_flate_dict_into(seed, APPEND(spec_fixed_block(ts), z), cap) ==
        #|    Ok(REVERSE(token_replay(ts, (NIL : List[Word[8]]))),
        #|    LENGTH(spec_fixed_block(ts)))
      ),
    ),
    seq([
      gz_strip,
      @tactics.match_mp_tac(thm("deflate_fast_raw_inverse")),
      store_simp([thm("fixed_block_wire")]),
    ]),
    kind="theorem",
  )
}
