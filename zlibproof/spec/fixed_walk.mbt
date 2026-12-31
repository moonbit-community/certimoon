// A valid output describes its source bytes in forward order. Intermediate
// commands must stay within the bit and source bounds of this particular
// member. The last command ends the member without consuming the suffix.

///|
fn fixed_walk_rules() -> Unit raise {
  let l = @lists.thm
  def_q(
    "fast_range",
    q(
      (
        #|fast_range(input, seed, (xs : List[Word[8]]), s, stop, t) ==
        #|  (fast_emit(input, seed, s, stop, t) && cursor(s) < cursor(t) &&
        #|  cursor(t) <= 8 * LENGTH(input) && produced(s) <= produced(t) &&
        #|  produced(t) <= LENGTH(xs))
      ),
    ),
  )
  let _ = lemma_q(
    "fast_commit",
    q(
      (
        #|∀ input : List[Word[8]], ∀ seed : List[Word[8]], ∀ xs : List[Word[8]],
        #|∀ s : ZState, ∀ stop : Bool, ∀ t : ZState, ∀ cap : Num,
        #|  fast_range(input, seed, xs, s, stop, t) && LENGTH(xs) <= cap →
        #|  seed_step(seed, SOME(cap), 32768, input, s) ==
        #|    (if stop { Halt(Ok(REVERSE(history(t)), cursor(t))) } else { Next(t) })
      ),
    ),
    seq([
      rw([thm("fast_range")]),
      gz_strip,
      have_q(q("produced(t) <= cap"), @int.asm_arith_tac),
      rw([thm("seed_step")]),
      store_simp([thm("fast_emit_inverse")]),
      arw([
        @pair.thm("FST"),
        @pair.thm("SND"),
        thm("commit_command"),
        thm("advances"),
        thm("within_limit"),
      ]),
    ]),
  )
  prim_q(
    "fast_path",
    q(
      (
        #|fast_path(0, input, seed, xs, s, q) ==
        #|  fast_range(input, seed, xs, s, true, ZState(q, REVERSE(xs), Header)) &&
        #|  fast_path(SUC(k), input, seed, xs, s, q) ==
        #|  (∃ t : ZState, fast_range(input, seed, xs, s, false, t) &&
        #|  fast_path(k, input, seed, xs, t, q))
      ),
    ),
  )
  let _ = lemma_q(
    "fast_walk",
    q(
      (
        #|∀ k : Num, ∀ input : List[Word[8]], ∀ seed : List[Word[8]], ∀ xs : List[Word[8]],
        #|∀ s : ZState, ∀ q : Num, ∀ cap : Num, ∀ r : Num,
        #|  fast_path(k, input, seed, xs, s, q) && LENGTH(xs) <= cap →
        #|  seed_walk(SUC(k + r), seed, SOME(cap), 32768, input, s) == Ok(xs, q)
      ),
    ),
    @tactics.thenl(
      seq([
        @nums.induct_tac,
        rw([thm("fast_path"), @arith.thm("ADD_CLAUSES")]),
        gz_strip,
        @simp.once_rewrite_tac(ths([thm("seed_walk")])),
      ]),
      @list.List([
        seq([
          fixed_fact(
            "fast_commit",
            [
              q("input"),
              q("seed"),
              q("xs"),
              q("s"),
              q("true"),
              q("ZState(q, REVERSE(xs), Header)"),
              q("cap"),
            ],
            arw([]),
          ),
          arw([
            thm("resume_walk"),
            thm("history"),
            thm("cursor"),
            l("REVERSE_REVERSE"),
          ]),
        ]),
        seq([
          fixed_fact(
            "fast_commit",
            [
              q("input"),
              q("seed"),
              q("xs"),
              q("s"),
              q("false"),
              q("t"),
              q("cap"),
            ],
            arw([]),
          ),
          arw([thm("resume_walk")]),
          store_simp([]),
        ]),
      ]),
    ),
    kind="theorem",
  )
}

///|
fn fixed_inflate_rules() -> Unit raise {
  let l = @lists.thm
  def_q(
    "fast_wire",
    q(
      (
        #|fast_wire(seed, xs, w) ==
        #|  (∀ p : List[Word[8]], ∀ z : List[Word[8]], ∃ k : Num, ∃ q : Num,
        #|  k <= 8 * LENGTH(w) && DIV(q + 7, 8) == LENGTH(p) + LENGTH(w) &&
        #|  fast_path(k, APPEND((p : List[Word[8]]),
        #|  APPEND((w : List[Word[8]]), (z : List[Word[8]]))), seed, xs,
        #|  initial_state(8 * LENGTH((p : List[Word[8]]))), q))
      ),
    ),
    doc="A forward description of a complete member by its encoded fields at any byte-aligned embedding.",
  )
  let _ = lemma_q(
    "fast_inflate",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ xs : List[Word[8]], ∀ w : List[Word[8]],
        #|∀ p : List[Word[8]], ∀ z : List[Word[8]], ∀ cap : Num,
        #|  fast_wire(seed, xs, w) && LENGTH(xs) <= cap →
        #|    (∃ q : Num, inflate_raw_seeded(seed, SOME(cap), 32768, APPEND(p, APPEND(w, z)),
        #|    8 * LENGTH(p)) == Ok(xs, q) && DIV(q + 7, 8) == LENGTH(p) + LENGTH(w))
      ),
    ),
    seq([
      rw([thm("fast_wire")]),
      gz_strip,
      @tactics.first_x_assum(t => mp_at(t, [q("p"), q("z")])),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      exists_q(q("q")),
      mp_at(thm("fast_walk"), [
        q("k"),
        q("APPEND(p, APPEND(w, z))"),
        q("seed"),
        q("xs"),
        q("initial_state(8 * LENGTH(p))"),
        q("q"),
        q("cap"),
        q("8 * LENGTH(APPEND(p, APPEND(w, z))) - 8 * LENGTH(p) - k"),
      ]),
      have_q(
        q(
          (
            #|k + (8 * LENGTH(APPEND(p, APPEND(w, z))) - 8 * LENGTH(p) - k) ==
            #|  8 * LENGTH(APPEND(p, APPEND(w, z))) - 8 * LENGTH(p)
          ),
        ),
        seq([rw([l("LENGTH_APPEND")]), @int.asm_arith_tac]),
      ),
      arw([
        thm("inflate_raw_seeded"),
        arith_q(q("∀ n : Num, 1 + n == SUC(n)")),
      ]),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "fast_finish",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ xs : List[Word[8]], ∀ w : List[Word[8]],
        #|∀ p : List[Word[8]], ∀ z : List[Word[8]], ∀ cap : Num,
        #|  fast_wire(seed, xs, w) && LENGTH(xs) <= cap →
        #|  finish_flate(inflate_raw_seeded(seed, SOME(cap), 32768, APPEND(p, APPEND(w, z)),
        #|    8 * LENGTH(p))) == Ok(xs, LENGTH(p) + LENGTH(w))
      ),
    ),
    seq([
      gz_strip,
      fixed_fact(
        "fast_inflate",
        [q("seed"), q("xs"), q("w"), q("p"), q("z"), q("cap")],
        arw([]),
      ),
      arw([thm("finish_flate")]),
    ]),
  )
}
