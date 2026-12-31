// Ring addresses are physical byte indices. The logical history used by
// copy and seed_copy is newest first and may be arbitrarily long.

///|
fn ring_rules() -> Unit raise {
  let l = @lists.thm
  lift_ring_len()
  lift_ring_next()
  lift_ring_slot()
  lift_ring_read()
  def_q(
    "ring_history",
    q(
      (
        #|ring_history((r : (Num) -> Word[8]), p, n) ==
        #|  list_of_seq((j : Num) => r(ring_slot(p, j)), n)
      ),
    ),
  )
  lift_ring_push()
  def_q(
    "ring_tracks",
    q(
      (
        #|ring_tracks((r : (Num) -> Word[8]), (p : Num), (h : List[Word[8]])) ==
        #|  (p < 32768 &&
        #|  (∀ j : Num, j < LENGTH(h) && j < 32768 → r(ring_slot(p, j)) == EL(j, h)))
      ),
    ),
  )
  let _ = lemma_q(
    "ring_slot_range",
    q(
      (
        #|∀ p : Num, ∀ i : Num,
        #|  p < 32768 && i < 32768 →
        #|  ring_slot(p, i) < 32768 && ring_slot(p, i) == MOD(p + 32768 - SUC(i), 32768)
      ),
    ),
    seq([
      gz_strip,
      rw([thm("ring_slot")]),
      @class.cond_cases_tac,
      @tactics.first(
        @list.List([
          @logic.solve(@int.asm_arith_tac),
          seq([
            @tactics.conv_tac(@equal.sym_conv),
            @tactics.match_mp_tac(@arith.thm("MOD_UNIQ")),
            @tactics.first(
              @list.List(
                [q("0"), q("1")].map(witness => {
                  @logic.solve(seq([exists_q(witness), @int.asm_arith_tac]))
                }),
              ),
            ),
          ]),
        ]),
      ),
    ]),
  )
  let shift = [thm("ring_slot"), thm("ring_next")]
  let _ = lemma_q(
    "ring_newest",
    q(
      "∀ p : Num, p < 32768 → ring_next(p) < 32768 && ring_slot(ring_next(p), 0) == p",
    ),
    seq([
      gz_gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      rw(shift),
      gz_split([]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma_q(
    "ring_older",
    q(
      (
        #|∀ p : Num, ∀ i : Num,
        #|  p < 32768 && SUC(i) < 32768 →
        #|  ring_slot(ring_next(p), SUC(i)) == ring_slot(p, i) && !(ring_slot(p, i) == p)
      ),
    ),
    seq([
      gz_gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      rw(shift),
      gz_split([]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma_q(
    "ring_read_history",
    q(
      (
        #|∀ r : (Num) -> Word[8], ∀ p : Num, ∀ h : List[Word[8]], ∀ d : Num,
        #|  ring_tracks(r, p, h) && 1 <= d && d <= LENGTH(h) && d <= 32768 →
        #|  ring_read(r, p, d) == EL(d - 1, h)
      ),
    ),
    seq([
      rw([thm("ring_tracks"), thm("ring_read")]),
      gz_strip,
      @tactics.first_assum(@tactics.match_mp_tac),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma_q(
    "ring_history_exact",
    q(
      (
        #|∀ r : (Num) -> Word[8], ∀ p : Num, ∀ h : List[Word[8]], ring_tracks(r, p, h) →
        #|  ring_history(r, p, ring_len(LENGTH(h))) == take(ring_len(LENGTH(h)), h)
      ),
    ),
    seq([
      rw([thm("ring_tracks"), thm("ring_history")]),
      gz_strip,
      have_q(
        q("ring_len(LENGTH(h)) <= LENGTH(h) && ring_len(LENGTH(h)) <= 32768"),
        seq([rw([thm("ring_len")]), @class.cond_cases_tac, @int.asm_arith_tac]),
      ),
      @logic.split_conjs(),
      @simp.pure_once_rewrite_tac(ths([l("LIST_EQ")])),
      store_simp([l("LENGTH_LIST_OF_SEQ"), thm("length_take")]),
      gz_strip,
      store_simp([l("EL_LIST_OF_SEQ"), thm("el_take")]),
      @tactics.first_assum(@tactics.match_mp_tac),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "ring_push_tracks",
    q(
      (
        #|∀ r : (Num) -> Word[8], ∀ p : Num, ∀ h : List[Word[8]], ∀ x : Word[8],
        #|  ring_tracks(r, p, h) → ring_tracks(ring_push(r, p, x), ring_next(p), CONS(x, h))
      ),
    ),
    seq([
      rw([thm("ring_tracks")]),
      gz_gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      fixed_fact("ring_newest", [q("p")], arw([])),
      arw([]),
      @tactics.x_gen_tac(
        @kernel.mk_var("i", @quote.elab_type(@quote.qty("Num"))),
      ),
      @quote.with_inst(@nums.thm("num_CASES"), [q("i")], t0 => {
        @tactics.struct_cases_tac(t0)
      }),
      arw([thm("ring_push"), l("EL"), l("HD"), l("TL"), l("LENGTH")]),
      gz_strip,
      fixed_fact("ring_older", [q("p"), q("n")], arw([])),
      arw([]),
      @tactics.first_assum(@tactics.match_mp_tac),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
}

///|
fn ring_copy_rules() -> Unit raise {
  let l = @lists.thm
  lift_ring_start()
  def_q(
    "ring_load_dict",
    q(
      (
        #|ring_load_dict((r : (Num) -> Word[8]), (seed : List[Word[8]])) ==
        #|  ((i : Num) =>
        #|  if i < ring_len(LENGTH((seed : List[Word[8]]))) { EL(LENGTH(seed) -
        #|  ring_len(LENGTH((seed : List[Word[8]]))) + i, seed) } else { r(i) })
      ),
    ),
  )
  let _ = lemma_q(
    "ring_seed_slot",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ j : Num,
        #|  j < LENGTH(seed) && j < 32768 →
        #|  ring_slot(ring_start(seed), j) < ring_len(LENGTH(seed)) &&
        #|    LENGTH(seed) - ring_len(LENGTH(seed)) + ring_slot(ring_start(seed), j) ==
        #|    LENGTH(seed) - SUC(j)
      ),
    ),
    seq([
      gz_strip,
      rw(["ring_len", "ring_slot", "ring_start"].map(thm)),
      gz_split([]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma_q(
    "ring_dictionary",
    q(
      (
        #|∀ r : (Num) -> Word[8], ∀ seed : List[Word[8]],
        #|  ring_tracks(ring_load_dict(r, seed), ring_start(seed), REVERSE(seed))
      ),
    ),
    seq([
      rw([thm("ring_tracks"), l("LENGTH_REVERSE")]),
      gz_strip,
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([
              rw([thm("ring_start")]),
              @class.cond_cases_tac,
              @int.asm_arith_tac,
            ]),
          ),
          seq([
            fixed_fact("ring_seed_slot", [q("seed"), q("j")], arw([])),
            mp_at(thm("history_forward"), [q("REVERSE(seed)"), q("j")]),
            arw([
              thm("ring_load_dict"),
              l("REVERSE_REVERSE"),
              l("LENGTH_REVERSE"),
            ]),
            gz_strip,
            arw([]),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  def_q(
    "copy_one",
    q(
      (
        #|copy_one((d : Num), (h : List[Word[8]]), (seed : List[Word[8]])) ==
        #|  CONS(EL(d - 1, APPEND((h : List[Word[8]]), REVERSE((seed : List[Word[8]])))), h)
      ),
    ),
  )
  let recs = [thm("copy"), thm("seed_copy"), l("APPEND"), thm("copy_one")]
  let _ = lemma_q(
    "seed_copy_step",
    q(
      (
        #|∀ n : Num, ∀ d : Num, ∀ h : List[Word[8]], ∀ seed : List[Word[8]],
        #|  seed_copy(0, d, h, seed) == h &&
        #|    seed_copy(SUC(n), d, h, seed) == seed_copy(n, d, copy_one(d, h, seed), seed)
      ),
    ),
    rw(recs + [l("REVERSE_APPEND"), l("REVERSE_REVERSE"), thm("unseed_append")]),
  )
  prim_q(
    "ring_copy_match",
    q(
      (
        #|(ring_copy_match : (Num, Num, (Num) -> Word[8], Num,
        #|  List[Word[8]]) -> ((Num) -> Word[8], Num, List[Word[8]]))(0, d, r, p, h) ==
        #|  (r, p, h) &&
        #|  ring_copy_match(SUC(n), d, r, p, h) ==
        #|  ring_copy_match(n, d,
        #|  ring_push((r : (Num) -> Word[8]), (p : Num),
        #|  ring_read((r : (Num) -> Word[8]), (p : Num), (d : Num))), ring_next(p),
        #|  CONS(ring_read((r : (Num) -> Word[8]), (p : Num), (d : Num)), h))
      ),
    ),
  )
  let _ = lemma_q(
    "ring_copy_seeded",
    q(
      (
        #|∀ n : Num, ∀ d : Num, ∀ h : List[Word[8]], ∀ seed : List[Word[8]],
        #|  ∀ r : (Num) -> Word[8], ∀ p : Num, ring_tracks(r, p, APPEND(h, REVERSE(seed))) &&
        #|    1 <= d && d <= 32768 && d <= LENGTH(h) + LENGTH(seed) →
        #|    SND(SND(ring_copy_match(n, d, r, p, h))) == seed_copy(n, d, h, seed) &&
        #|    ring_tracks(FST(ring_copy_match(n, d, r, p, h)),
        #|    FST(SND(ring_copy_match(n, d, r, p, h))),
        #|    APPEND(seed_copy(n, d, h, seed), REVERSE(seed)))
      ),
    ),
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([
          rw([
            thm("ring_copy_match"),
            thm("seed_copy_step"),
            @pair.thm("FST"),
            @pair.thm("SND"),
          ]),
          gz_strip,
          arw([]),
        ]),
        seq([
          gz_gen,
          @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
          fixed_fact(
            "ring_read_history",
            [
              q("(r : (Num) -> Word[8])"),
              q("p"),
              q("APPEND(h, REVERSE(seed))"),
              q("d"),
            ],
            arw([l("LENGTH_APPEND"), l("LENGTH_REVERSE")]),
          ),
          fixed_fact(
            "ring_push_tracks",
            [
              q("(r : (Num) -> Word[8])"),
              q("p"),
              q("APPEND(h, REVERSE(seed))"),
              q("ring_read((r : (Num) -> Word[8]), p, d)"),
            ],
            arw([]),
          ),
          @tactics.first_assum(t => {
            mp_at(t, [
              q("d"),
              q("CONS(ring_read((r : (Num) -> Word[8]), p, d), h)"),
              q("seed"),
              q(
                "ring_push((r : (Num) -> Word[8]), p, ring_read((r : (Num) -> Word[8]), p, d))",
              ),
              q("ring_next(p)"),
            ])
          }),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              seq([
                rw([l("LENGTH"), l("APPEND")]),
                @tactics.repeat_tac(@tactics.conj_tac),
                @tactics.first(
                  @list.List([
                    @tactics.first_assum(t => @tactics.accept_tac(t)),
                    @int.asm_arith_tac,
                  ]),
                ),
              ]),
              seq([
                arw([
                  thm("ring_copy_match"),
                  thm("seed_copy_step"),
                  thm("copy_one"),
                ]),
                gz_strip,
                arw([]),
              ]),
            ]),
          ),
        ]),
      ]),
    ),
    kind="theorem",
    doc="Each iteration observes the preceding writes. This includes overlap, wraparound and matches that cross the dictionary boundary.",
  )
}
