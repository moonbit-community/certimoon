// A witness is a reachable, validated command crossing the capacity.
// Reachability uses only unlimited steps, restricted to prefixes that fit.
// This includes overflow before a later syntax or checksum error.

///|
fn define_witness() -> Unit raise {
  def_q(
    "capacity_agrees",
    q(
      (
        #|capacity_agrees(cap, witness, unbounded, limited) ==
        #|  (if limited == OutputFull {
        #|     witness &&
        #|       (∀ out : List[Word[8]], ∀ k : Num, unbounded == Ok(out, k) → cap < LENGTH(out))
        #|   } else {
        #|     unbounded == limited && (∀ out : List[Word[8]], ∀ k : Num, limited == Ok(out, k) →
        #|       LENGTH(out) <= cap)
        #|   })
      ),
    ),
  )
}

///|
fn prove_seed_capacity() -> Unit raise {
  def_q(
    "seed_prefix_reaches",
    q(
      (
        #|seed_prefix_reaches((seed : List[Word[8]]), (window : Num), (input : List[Word[8]]), start,
        #|  cap, t) ==
        #|  (∀ pred : (ZState) -> Bool, pred(initial_state(start)) &&
        #|    (∀ u : ZState, ∀ v : ZState, pred(u) &&
        #|      seed_step(seed, NONE, window, input, u) == Next(v) &&
        #|       produced(v) <= cap → pred(v)) → pred(t))
      ),
    ),
    doc="The least set containing the initial state and closed under every unbounded Next whose output still fits.",
  )
  def_q(
    "seed_overflow_witness",
    q(
      (
        #|seed_overflow_witness(seed, window, input, start, cap) ==
        #|  (∃ u : ZState, ∃ v : ZState, seed_prefix_reaches(seed, window, input, start, cap, u) &&
        #|    produced(u) <= cap && SND(seed_command(seed, window, input, u)) == v &&
        #|    advances(input, u, v) && cap < produced(v))
      ),
    ),
  )
  let _ = lemma_q(
    "seed_prefix_reaches_start",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ window : Num, ∀ input : List[Word[8]], ∀ start : Num,
        #|∀ cap : Num,
        #|  seed_prefix_reaches(seed, window, input, start, cap, initial_state(start))
      ),
    ),
    seq([
      rw([@logic.thm("seed_prefix_reaches")]),
      @tactics.repeat_tac(@tactics.strip_tac),
      arw([]),
    ]),
  )
  let _ = lemma_q(
    "seed_prefix_reaches_next",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ window : Num, ∀ input : List[Word[8]], ∀ start : Num,
        #|∀ cap : Num, ∀ s : ZState, ∀ t : ZState,
        #|  seed_prefix_reaches(seed, window, input, start, cap, s) &&
        #|    seed_step(seed, NONE, window, input, s) == Next(t) && produced(t) <= cap →
        #|  seed_prefix_reaches(seed, window, input, start, cap, t)
      ),
    ),
    seq([
      rw([@logic.thm("seed_prefix_reaches")]),
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.first_assum(@tactics.match_mp_tac),
      exists_q(q("s")),
      arw([]),
      @tactics.first_assum(th => {
        @quote.with_inst(th, [q("(pred : (ZState) -> Bool)")], t0 => {
          @tactics.match_mp_tac(t0)
        })
      }),
      arw([]),
    ]),
  )

  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let s = q("s")
  let check = @logic.thm("capacity_agrees")
  let commit = ["seed_step", "commit_command", "within_limit"].map(@logic.thm)
  let _ = lemma_q(
    "seed_walk_capacity",
    q(
      (
        #|∀ n : Num, ∀ seed : List[Word[8]], ∀ window : Num, ∀ input : List[Word[8]],
        #|∀ start : Num, ∀ cap : Num, ∀ s : ZState,
        #|  seed_prefix_reaches(seed, window, input, start, cap, s) && produced(s) <= cap →
        #|  capacity_agrees(cap, seed_overflow_witness(seed, window, input, start, cap),
        #|    seed_walk(n, seed, NONE, window, input, s),
        #|    seed_walk(n, seed, SOME(cap), window, input, s))
      ),
    ),
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([@logic.thm("seed_walk"), check] + result_rules()),
        seq([
          strip,
          rw([@logic.thm("seed_walk")]),
          command_cases(step="seed_step"),
          @tactics.first(
            @list.List([
              // A continuation under both limits. Extend the reachable prefix.
              @logic.solve(
                seq([
                  @tactics.first_assum(@tactics.match_mp_tac),
                  arw([]),
                  @tactics.match_mp_tac(@logic.thm("seed_prefix_reaches_next")),
                  exists_q(s),
                  arw(commit),
                ]),
              ),
              // An invalid, final, or overflowing command.
              seq([
                rw([check] + result_rules()),
                @tactics.repeat_tac(@tactics.conj_tac),
                @tactics.first(
                  @list.List([
                    @logic.solve(
                      seq([
                        rw([@logic.thm("seed_overflow_witness")]),
                        exists_q(s),
                        exists_q(q("SND(seed_command(seed, window, input, s))")),
                        arw([]),
                        @int.asm_arith_tac,
                      ]),
                    ),
                    @logic.solve(
                      seq([
                        strip,
                        @logic.subst_vars(),
                        rw([
                          @lists.thm("LENGTH_REVERSE"),
                          @equal.gsym(@logic.thm("produced")),
                        ]),
                        @int.asm_arith_tac,
                      ]),
                    ),
                    seq([
                      strip,
                      @tactics.first_assum(h => {
                        @tactics.mp_tac(
                          @drule.match_mp(@logic.thm("seed_walk_output_length"))(
                            h,
                          ),
                        )
                      }),
                      @int.asm_arith_tac,
                    ]),
                  ]),
                ),
              ]),
            ]),
          ),
        ]),
      ]),
    ),
  )
  let _ = lemma_q(
    "seed_inflate_capacity",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ window : Num, ∀ input : List[Word[8]], ∀ start : Num,
        #|∀ cap : Num,
        #|  capacity_agrees(cap, seed_overflow_witness(seed, window, input, start, cap),
        #|    inflate_raw_seeded(seed, NONE, window, input, start),
        #|    inflate_raw_seeded(seed, SOME(cap), window, input, start))
      ),
    ),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      rw([@logic.thm("inflate_raw_seeded")]),
      @tactics.match_mp_tac(@logic.thm("seed_walk_capacity")),
      rw([
        @logic.thm("seed_prefix_reaches_start"),
        @logic.thm("produced"),
        @logic.thm("initial_state"),
        @logic.thm("history"),
        @lists.thm("LENGTH"),
        @arith.thm("LE_0"),
      ]),
    ]),
  )
}

///|
fn prove_walk_capacity() -> Unit raise {
  def_q(
    "prefix_reaches",
    q(
      (
        #|prefix_reaches(window, input, start, cap, s) ==
        #|  seed_prefix_reaches(NIL, window, input, start, cap, s)
      ),
    ),
  )
  def_q(
    "overflow_witness",
    q(
      (
        #|overflow_witness(window, input, start, cap) ==
        #|  seed_overflow_witness(NIL, window, input, start, cap)
      ),
    ),
  )
  let _ = lemma_q(
    "inflate_capacity",
    q(
      (
        #|∀ window : Num, ∀ input : List[Word[8]], ∀ start : Num, ∀ cap : Num,
        #|  capacity_agrees(cap, overflow_witness(window, input, start, cap),
        #|    inflate_raw(NONE, window, input, start),
        #|    inflate_raw(SOME(cap), window, input, start))
      ),
    ),
    seq([
      mp_at(thm("seed_inflate_capacity"), [q("(NIL : List[Word[8]])")]),
      rw([thm("overflow_witness"), thm("inflate_raw_seeded_empty")]),
    ]),
  )
}

///|
fn prove_member_capacity() -> Unit raise {
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let checks = [@logic.thm("finish_member"), @logic.thm("check_trailer")] +
    result_rules()
  let cases = seq([
    gen,
    @quote.with_inst(@ind_types.cases("decodeResult"), [q("r")], t0 => {
      @tactics.struct_cases_tac(t0)
    }),
    rw(checks),
    @tactics.try_tac(seq([@class.cond_cases_tac, arw(checks)])),
  ])
  let full = lemma_q(
    "finish_full",
    q(
      (
        #|∀ r : DecodeResult, ∀ input : List[Word[8]],
        #|  (finish_member(r, input) == OutputFull) == (r == OutputFull)
      ),
    ),
    cases,
  )
  let ok = lemma_q(
    "finish_success",
    q(
      (
        #|∀ r : DecodeResult, ∀ input : List[Word[8]], ∀ out : List[Word[8]], ∀ k : Num,
        #|  finish_member(r, input) == Ok(out, k) → (∃ p : Num, r == Ok(out, p))
      ),
    ),
    seq([cases, @meson.meson_tac(ths([]))]),
  )
  let check = @logic.thm("capacity_agrees")
  let _ = lemma_q(
    "finish_capacity",
    q(
      (
        #|∀ cap : Num, ∀ witness : Bool, ∀ a : DecodeResult, ∀ b : DecodeResult,
        #|∀ input : List[Word[8]],
        #|  capacity_agrees(cap, witness, a, b) →
        #|  capacity_agrees(cap, witness, finish_member(a, input), finish_member(b, input))
      ),
    ),
    seq([
      gen,
      rw([check, full]),
      @class.cond_cases_tac,
      arw([]),
      @tactics.repeat_tac(@tactics.strip_tac),
      @logic.subst_vars(),
      arw([]),
      @meson.asm_meson_tac(ths([ok])),
    ]),
  )
  let _ = lemma_q(
    "decode_agrees",
    q(
      (
        #|∀ input : List[Word[8]], ∀ cap : Num,
        #|  capacity_agrees(cap, zheader_valid(input) && !has_dictionary(input) &&
        #|    overflow_witness(zwindow(input), input, 16, cap), spec_decode_prefix(input),
        #|    spec_decode_into(input, cap))
      ),
    ),
    seq([
      gen,
      rw(["spec_decode_prefix", "spec_decode_into", "decode"].map(@logic.thm)),
      cases_q(q("zheader_valid(input)")),
      cases_q(q("has_dictionary(input)")),
      arw([]),
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([
              @tactics.match_mp_tac(@logic.thm("finish_capacity")),
              @tactics.match_accept_tac(@logic.thm("inflate_capacity")),
            ]),
          ),
          rw([check] + result_rules()),
        ]),
      ),
    ]),
  )
  let agree = mp_at(thm("decode_agrees"), [q("input"), q("cap")])
  let intro = seq([gen, @tactics.disch_tac, agree])
  let _ = lemma_q(
    "decode_capacity",
    q(
      (
        #|∀ input : List[Word[8]], ∀ cap : Num, ∀ out : List[Word[8]], ∀ k : Num,
        #|  spec_decode_prefix(input) == Ok(out, k) →
        #|  spec_decode_into(input, cap) ==
        #|    (if LENGTH(out) <= cap { Ok(out, k) } else { OutputFull })
      ),
    ),
    seq([
      intro,
      rw([check]),
      @class.cond_cases_tac,
      arw([]),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      cases_q(q("LENGTH(out) <= cap")),
      arw([]),
      @meson.asm_meson_tac(ths([@arith.thm("NOT_LE")])),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "decode_converse_success",
    q(
      (
        #|∀ input : List[Word[8]], ∀ cap : Num, ∀ out : List[Word[8]], ∀ k : Num,
        #|  spec_decode_into(input, cap) == Ok(out, k) →
        #|  spec_decode_prefix(input) == Ok(out, k) && LENGTH(out) <= cap
      ),
    ),
    seq([intro, arw([check] + result_rules()), @meson.meson_tac(ths([]))]),
    kind="theorem",
  )
  let _ = lemma_q(
    "bounded_invalid_sound",
    q(
      (
        #|∀ input : List[Word[8]], ∀ cap : Num,
        #|  spec_decode_into(input, cap) == Invalid →
        #|  spec_decode_prefix(input) == Invalid
      ),
    ),
    seq([intro, arw([check] + result_rules())]),
    kind="theorem",
  )
  let _ = lemma_q(
    "decode_overflow_witness",
    q(
      (
        #|∀ input : List[Word[8]], ∀ cap : Num,
        #|  spec_decode_into(input, cap) == OutputFull →
        #|  zheader_valid(input) && !has_dictionary(input) &&
        #|    overflow_witness(zwindow(input), input, 16, cap)
      ),
    ),
    seq([intro, arw([check]), @meson.meson_tac(ths([]))]),
    kind="theorem",
  )
}
