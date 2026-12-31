///|
let store_calc : @tactics.Tactic = @tactics.conv_tac(@calc_num.num_reduce_conv)

///|
fn store_simp(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.asm_simp_tac(ths(ts))
}

///|
fn store_bytes_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let app = @equal.gsym(l("APPEND_ASSOC"))
  let _ = lemma_q(
    "store_slice",
    q(
      (
        #|∀ xs : List[Word[8]], ∀ ys : List[Word[8]],
        #|  take(LENGTH(xs), APPEND(xs, ys)) == xs && drop(LENGTH(xs), APPEND(xs, ys)) == ys
      ),
    ),
    seq([
      @lists.list_induct_tac,
      arw([l("LENGTH"), l("APPEND"), @wasm.thm("take"), @wasm.thm("drop")]),
    ]),
  )
  let _ = lemma_q(
    "store_slice_head",
    q(
      (
        #|∀ xs : List[Word[8]], ∀ i : Num, ∀ n : Num,
        #|  i < LENGTH(xs) →
        #|  take(SUC(n), drop(i, xs)) == CONS(EL(i, xs), take(n, drop(SUC(i), xs)))
      ),
    ),
    seq([
      @lists.list_induct_tac,
      @nums.induct_tac,
      arw([
        l("LENGTH"),
        a("LT"),
        a("LT_SUC"),
        l("EL"),
        l("HD"),
        l("TL"),
        a("ADD_CLAUSES"),
        @wasm.thm("take"),
        @wasm.thm("drop"),
        arith_q(q("1 == SUC(0)")),
      ]),
    ]),
  )
  let _ = lemma_q(
    "store_bytes_slice",
    q(
      (
        #|∀ n : Num, ∀ input : List[Word[8]], ∀ i : Num, ∀ hist : List[Word[8]],
        #|  i + n <= LENGTH(input) →
        #|  REVERSE(stored_bytes(n, input, i, hist)) ==
        #|    APPEND(REVERSE(hist), take(n, drop(i, input))) &&
        #|    LENGTH(stored_bytes(n, input, i, hist)) == LENGTH(hist) + n
      ),
    ),
    seq([
      @nums.induct_tac,
      rw([
        thm("stored_bytes"),
        @wasm.thm("take"),
        l("APPEND_NIL"),
        a("ADD_CLAUSES"),
      ]),
      gz_strip,
      have_q(
        q("i < LENGTH(input) && i + 1 + n <= LENGTH(input)"),
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      store_simp([
        thm("store_slice_head"),
        a("ADD1"),
        l("REVERSE"),
        l("LENGTH"),
        app,
        l("APPEND"),
      ]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma_q(
    "store_payload",
    q(
      (
        #|∀ p : List[Word[8]], ∀ xs : List[Word[8]], ∀ z : List[Word[8]],
        #|∀ h : List[Word[8]],
        #|  stored_bytes(LENGTH(xs), APPEND(p, APPEND(xs, z)), LENGTH(p), h) ==
        #|    APPEND(REVERSE(xs), h)
      ),
    ),
    seq([
      gz_gen,
      mp_at(thm("store_bytes_slice"), [
        q("LENGTH(xs)"),
        q("APPEND(p, APPEND(xs, z))"),
        q("LENGTH(p)"),
        q("h"),
      ]),
      rw([l("LENGTH_APPEND"), thm("store_slice")]),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          @int.arith_tac,
          @tactics.disch_then(t => {
            @tactics.mp_tac(
              @equal.ap_term(
                @quote.elab_term(
                  q("(REVERSE : (List[Word[8]]) -> List[Word[8]])"),
                ),
                @bool.conjunct1(t),
              ),
            )
          }),
        ]),
      ),
      rw([l("REVERSE_APPEND"), l("REVERSE_REVERSE")]),
    ]),
  )
  let _ = lemma_q(
    "store_le16_read",
    q(
      "∀ n : Num, n < 65536 → MOD(n, 256) + 256 * MOD(DIV(n, 256), 256) == n",
    ),
    seq([
      gz_strip,
      mp_at(a("DIVISION"), [q("n"), q("256")]),
      mp_at(a("DIVISION"), [q("DIV(n, 256)"), q("256")]),
      rw([a("DIV_DIV")]),
      store_calc,
      have_q(
        q("DIV(n, 65536) == 0"),
        seq([@tactics.match_mp_tac(a("DIV_LT")), arw([])]),
      ),
      arw([]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma_q(
    "store_fields",
    q(
      (
        #|∀ p : List[Word[8]], ∀ z : List[Word[8]], ∀ b : Num, ∀ n : Num,
        #|  b <= 1 && n <= 32768 →
        #|  stream_bit(APPEND(p, APPEND(store_header(b, n), z)), 8 * LENGTH(p)) == b &&
        #|    le_bits(APPEND(p, APPEND(store_header(b, n), z)), 8 * LENGTH(p) + 1, 2) == 0 &&
        #|    le_bits(APPEND(p, APPEND(store_header(b, n), z)), 8 * (LENGTH(p) + 1), 16) ==
        #|    n && le_bits(APPEND(p, APPEND(store_header(b, n), z)), 8 * (LENGTH(p) + 1) + 16,
        #|    16) == 65535 - n
      ),
    ),
    seq([
      gz_strip,
      rw([
        arith_q(q("∀ i : Num, 8 * (i + 1) + 16 == 8 * (i + 3)")),
        thm("store_last"),
        thm("store_tag_bits"),
        thm("store_read16"),
        thm("store_header"),
        thm("store_le16"),
        thm("zbyte"),
        l("APPEND"),
        l("EL_APPEND"),
        arith_q(
          q(
            (
              #|∀ x : Num,
              #|  !(x < x) && !(x + 1 < x) && !(x + 1 + 1 < x) && !(x + 3 < x) && !(x + 3 + 1 < x)
            ),
          ),
        ),
        arith_q(
          q(
            (
              #|∀ x : Num,
              #|  x - x == 0 && x + 1 - x == 1 && x + 1 + 1 - x == 2 && x + 3 - x == 3 &&
              #|    x + 3 + 1 - x == 4
            ),
          ),
        ),
        l("EL_CONS"),
        @words.thm("VAL_WORD"),
        @words.thm("DIMINDEX_8"),
      ]),
      rw([l("LENGTH")]),
      store_calc,
      rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_8")]),
      store_calc,
      rw([]),
      have_q(
        q("b < 2 && b < 256 && n < 65536 && 65535 - n < 65536"),
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      store_simp([a("MOD_LT"), a("DIV_LT"), thm("store_le16_read")]),
      store_calc,
      rw([]),
    ]),
  )
}

///|
fn store_step_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let _ = lemma_q(
    "store_bytes_exact",
    q(
      (
        #|∀ p : List[Word[8]], ∀ xs : List[Word[8]], ∀ z : List[Word[8]], ∀ b : Num,
        #|∀ h : List[Word[8]],
        #|  stored_bytes(LENGTH(xs),
        #|    APPEND(p, APPEND(store_header(b, LENGTH(xs)), APPEND(xs, z))),
        #|    LENGTH(p) + 1 + 4, h) == APPEND(REVERSE(xs), h)
      ),
    ),
    seq([
      gz_gen,
      mp_at(thm("store_payload"), [
        q("APPEND(p, store_header(b, LENGTH(xs)))"),
        q("xs"),
        q("z"),
        q("h"),
      ]),
      rw([
        @equal.gsym(l("APPEND_ASSOC")),
        l("LENGTH_APPEND"),
        thm("store_header_length"),
        arith_q(q("∀ i : Num, i + 1 + 4 == i + 5")),
      ]),
    ]),
  )
  let _ = lemma_q(
    "store_step",
    q(
      (
        #|∀ p : List[Word[8]], ∀ xs : List[Word[8]], ∀ z : List[Word[8]],
        #|∀ seed : List[Word[8]], ∀ lim : Option[Num], ∀ win : Num, ∀ h : List[Word[8]],
        #|∀ b : Num,
        #|  b <= 1 && LENGTH(xs) <= 32768 && within_limit(lim, LENGTH(h) + LENGTH(xs)) →
        #|  seed_step(seed, lim, win, APPEND(p, APPEND(store_block(b, xs), z)),
        #|    ZState(8 * LENGTH(p), h, Header)) ==
        #|    (if b ==
        #|    1 { Halt(Ok(APPEND(REVERSE(h), xs),
        #|    8 * (LENGTH(p) + LENGTH(store_block(b, xs))))) } else { Next(ZState(8 *
        #|    (LENGTH(p) + LENGTH(store_block(b, xs))), APPEND(REVERSE(xs), h), Header)) })
      ),
    ),
    seq([
      gz_strip,
      mp_at(thm("store_fields"), [
        q("p"),
        q("APPEND(xs, z)"),
        q("b"),
        q("LENGTH(xs)"),
      ]),
      arw([]),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      have_q(
        q(
          (
            #|LENGTH(APPEND(p, APPEND(store_header(b, LENGTH(xs)), APPEND(xs, z)))) ==
            #|  LENGTH(p) + 5 + LENGTH(xs) + LENGTH(z)
          ),
        ),
        seq([
          rw([l("LENGTH_APPEND"), thm("store_header_length")]),
          @int.arith_tac,
        ]),
      ),
      have_q(
        q(
          (
            #|in_bits(APPEND(p, APPEND(store_header(b, LENGTH(xs)), APPEND(xs, z))),
            #|  8 * LENGTH(p), 3) &&
            #|  in_bits(APPEND(p, APPEND(store_header(b, LENGTH(xs)), APPEND(xs, z))),
            #|  8 * (LENGTH(p) + 1), 32) &&
            #|  in_bits(APPEND(p, APPEND(store_header(b, LENGTH(xs)), APPEND(xs, z))),
            #|  8 * (LENGTH(p) + 1), 32 + 8 * LENGTH(xs)) &&
            #|  LENGTH(xs) + (65535 - LENGTH(xs)) == 65535
          ),
        ),
        seq([rw([thm("in_bits")]), @int.asm_arith_tac]),
      ),
      @logic.split_conjs(),
      arw(
        [
          "store_block", "seed_step", "seed_command", "zphase", "history", "cursor",
          "phase_command", "block_command", "stored_command", "store_div8", "store_bytes_exact",
          "commit_command", "advances", "produced", "store_header_length",
        ].map(thm) +
        [
          @equal.gsym(l("APPEND_ASSOC")),
          @pair.thm("FST"),
          @pair.thm("SND"),
          l("LENGTH_APPEND"),
          l("LENGTH_REVERSE"),
          l("REVERSE_APPEND"),
          l("REVERSE_REVERSE"),
          arith_q(
            q(
              "∀ i : Num, ∀ n : Num, 8 * (i + 1) + 32 + 8 * n == 8 * (i + (5 + n))",
            ),
          ),
        ],
      ),
      have_q(
        q("within_limit(lim, LENGTH(xs) + LENGTH(h))"),
        seq([@simp.once_rewrite_tac(ths([a("ADD_SYM")])), arw([])]),
      ),
      arw([]),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([])])),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn store_walk_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let app = @equal.gsym(l("APPEND_ASSOC"))
  let _ = lemma_q(
    "store_limit",
    q(
      (
        #|∀ lim : Option[Num], ∀ n : Num, ∀ m : Num,
        #|  within_limit(lim, n) && m <= n →
        #|  within_limit(lim, m)
      ),
    ),
    seq([
      gz_gen,
      @quote.with_inst(@ind_types.cases("option"), [q("lim")], t0 => {
        @tactics.struct_cases_tac(t0)
      }),
      rw([thm("within_limit")]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma_q(
    "store_walk",
    q(
      (
        #|∀ k : Num, ∀ p : List[Word[8]], ∀ xs : List[Word[8]], ∀ z : List[Word[8]],
        #|∀ seed : List[Word[8]], ∀ lim : Option[Num], ∀ win : Num, ∀ h : List[Word[8]],
        #|∀ r : Num,
        #|  32768 * k <= LENGTH(xs) && LENGTH(xs) <= 32768 * (k + 1) &&
        #|    within_limit(lim, LENGTH(h) + LENGTH(xs)) →
        #|  seed_walk(SUC(k + r), seed, lim, win, APPEND(p, APPEND(store_stream(k, xs), z)),
        #|    ZState(8 * LENGTH(p), h, Header)) ==
        #|    Ok(APPEND(REVERSE(h), xs), 8 * (LENGTH(p) + LENGTH(store_stream(k, xs))))
      ),
    ),
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([
          gz_strip,
          have_q(q("LENGTH(xs) <= 32768"), @int.asm_arith_tac),
          rw([thm("store_stream"), thm("seed_walk")]),
          store_simp([
            thm("store_step"),
            arith_q(q("1 <= 1")),
            thm("resume_walk"),
          ]),
        ]),
        seq([
          gz_strip,
          have_q(q("32768 <= LENGTH(xs)"), @int.asm_arith_tac),
          have_q(
            q("LENGTH(take(32768, xs)) == 32768"),
            store_simp([thm("length_take")]),
          ),
          have_q(
            q("within_limit(lim, LENGTH(h) + LENGTH(take(32768, xs)))"),
            seq([
              @tactics.match_mp_tac(thm("store_limit")),
              exists_q(q("LENGTH(h) + LENGTH(xs)")),
              arw([]),
              @int.asm_arith_tac,
            ]),
          ),
          mp_at(thm("store_step"), [
            q("p"),
            q("take(32768, xs)"),
            q("APPEND(store_stream(k, drop(32768, xs)), z)"),
            q("seed"),
            q("lim"),
            q("win"),
            q("h"),
            q("0"),
          ]),
          arw([
            arith_q(q("0 <= 1")),
            arith_q(q("32768 <= 32768")),
            arith_q(q("!(0 == 1)")),
          ]),
          @tactics.disch_then(t => {
            rw([
              thm("seed_walk"),
              thm("store_stream"),
              app,
              t,
              thm("resume_walk"),
            ])
          }),
          @tactics.first_assum(t => {
            mp_at(t, [
              q("APPEND(p, store_block(0, take(32768, xs)))"),
              q("drop(32768, xs)"),
              q("z"),
              q("seed"),
              q("lim"),
              q("win"),
              q("APPEND(REVERSE(take(32768, xs)), h)"),
              q("r"),
            ])
          }),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              seq([
                arw([
                  l("LENGTH_APPEND"),
                  l("LENGTH_REVERSE"),
                  thm("length_drop"),
                ]),
                have_q(
                  q(
                    "32768 + LENGTH(h) + (LENGTH(xs) - 32768) == LENGTH(h) + LENGTH(xs)",
                  ),
                  @int.asm_arith_tac,
                ),
                arw([]),
                @int.asm_arith_tac,
              ]),
              rw([
                app,
                l("LENGTH_APPEND"),
                l("REVERSE_APPEND"),
                l("REVERSE_REVERSE"),
                thm("bulk_join"),
                a("ADD_CLAUSES"),
                a("ADD_ASSOC"),
              ]),
            ]),
          ),
        ]),
      ]),
    ),
  )
  let _ = lemma_q(
    "store_inflate",
    q(
      (
        #|∀ p : List[Word[8]], ∀ xs : List[Word[8]], ∀ z : List[Word[8]],
        #|∀ seed : List[Word[8]], ∀ lim : Option[Num], ∀ win : Num,
        #|  within_limit(lim, LENGTH(xs)) →
        #|  inflate_raw_seeded(seed, lim, win, APPEND(p, APPEND(spec_store_blocks(xs), z)),
        #|    8 * LENGTH(p)) == Ok(xs, 8 * (LENGTH(p) + LENGTH(spec_store_blocks(xs))))
      ),
    ),
    seq([
      gz_strip,
      mp_at(thm("store_extra_range"), [q("LENGTH(xs)")]),
      @tactics.disch_then(t => @tactics.assume_tac(@bool.conjunct1(t))),
      mp_at(thm("store_walk"), [
        q("store_extra(LENGTH(xs))"),
        q("p"),
        q("xs"),
        q("z"),
        q("seed"),
        q("lim"),
        q("win"),
        q("(NIL : List[Word[8]])"),
        q(
          (
            #|8 * LENGTH(APPEND(p, APPEND(spec_store_blocks(xs), z))) - 8 * LENGTH(p) -
            #|  store_extra(LENGTH(xs))
          ),
        ),
      ]),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          arw([thm("store_extra_range"), l("LENGTH"), a("ADD_CLAUSES")]),
          seq([
            have_q(
              q(
                (
                  #|store_extra(LENGTH(xs)) +
                  #|  (8 * LENGTH(APPEND(p, APPEND(spec_store_blocks(xs), z))) - 8 * LENGTH(p) -
                  #|  store_extra(LENGTH(xs))) ==
                  #|  8 * LENGTH(APPEND(p, APPEND(spec_store_blocks(xs), z))) - 8 * LENGTH(p)
                ),
              ),
              seq([
                rw([l("LENGTH_APPEND"), thm("store_blocks_length")]),
                @int.arith_tac,
              ]),
            ),
            arw([
              @equal.gsym(thm("spec_store_blocks")),
              l("REVERSE"),
              l("APPEND"),
              thm("inflate_raw_seeded"),
              thm("initial_state"),
              arith_q(q("∀ n : Num, 1 + n == SUC(n)")),
            ]),
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma_q(
    "deflate_store_raw_inverse",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ xs : List[Word[8]], ∀ z : List[Word[8]], ∀ cap : Num,
        #|  LENGTH(xs) <= cap →
        #|  spec_flate_dict_into(seed, APPEND(spec_deflate_raw_store(xs), z), cap) ==
        #|    Ok(xs, LENGTH(spec_deflate_raw_store(xs)))
      ),
    ),
    seq([
      gz_strip,
      mp_at(thm("store_inflate"), [
        q("(NIL : List[Word[8]])"),
        q("xs"),
        q("z"),
        q("seed"),
        q("SOME(cap)"),
        q("32768"),
      ]),
      arw([
        thm("within_limit"),
        l("LENGTH"),
        l("APPEND"),
        a("ADD_CLAUSES"),
        a("MULT_CLAUSES"),
      ]),
      @tactics.disch_then(t => {
        rw([
          thm("spec_deflate_raw_store"),
          thm("spec_flate_dict_into"),
          t,
          thm("finish_flate"),
          thm("store_div8"),
        ])
      }),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "deflate_store_flate_inverse",
    q(
      (
        #|∀ xs : List[Word[8]], ∀ z : List[Word[8]], ∀ cap : Num,
        #|  LENGTH(xs) <= cap →
        #|  spec_flate_into(APPEND(spec_deflate_raw_store(xs), z), cap) ==
        #|    Ok(xs, LENGTH(spec_deflate_raw_store(xs)))
      ),
    ),
    seq([
      gz_strip,
      rw([@equal.gsym(thm("spec_flate_dict_empty"))]),
      @tactics.match_mp_tac(thm("deflate_store_raw_inverse")),
      arw([]),
    ]),
    kind="theorem",
  )
}
