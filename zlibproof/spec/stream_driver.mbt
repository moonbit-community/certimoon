// A driver sees a queue of chunks and the remaining wire bytes. The
// producer may request output at any point inside the first chunk. The
// two schedules u and v select how much input was accepted if output
// filled and how much output is ready otherwise. They need no fairness
// hypothesis. Only the caller's capacity schedule must be positive.

///|
fn stream_driver_rules() -> Unit raise {
  let l = @lists.thm
  lift_stream_flat()
  lift_stream_enc_inv(
    doc="The accepted prefix and the unconsumed input queue reconstruct the input. Delivered bytes and all bytes still to come reconstruct the wire.",
  )
  lift_stream_done()
  // p is ready output before capacity clipping. Equality can empty
  // pending exactly, in which case the call can still return NeedInput.
  lift_stream_wait()
  def_q(
    "stream_used",
    q(
      (
        #|stream_used((cs : List[List[Word[8]]]), b, n) ==
        #|  (if cs == NIL { NIL } else if b { take(n, HD(cs)) } else { HD(cs) })
      ),
    ),
  )
  def_q(
    "stream_queue",
    q(
      (
        #|stream_queue((cs : List[List[Word[8]]]), b, n) ==
        #|  (if cs == NIL { NIL } else if b { CONS(drop(n, HD(cs)), TL(cs)) } else { TL(cs) })
      ),
    ),
  )
  lift_stream_count()
  let pieces = [
      "stream_done", "stream_wait", "stream_count", "stream_used", "stream_queue",
      "stream_flat", "stream_enc_inv", "bulk_join", "length_drop",
    ].map(thm) +
    [
      l("HD"),
      l("TL"),
      l("NOT_CONS_NIL"),
      l("APPEND"),
      l("LENGTH"),
      l("APPEND_ASSOC"),
    ]
  let _ = lemma_q(
    "stream_step_progress",
    q(
      (
        #|∀ cs : List[List[Word[8]]], ∀ left : List[Word[8]], ∀ cap : Num, ∀ n : Num,
        #|∀ p : Num,
        #|  0 < cap && !stream_done(cs, left, cap) →
        #|  stream_enc_inv(stream_flat(cs), left,
        #|    stream_queue(cs, stream_wait(cs, left, cap, p), n),
        #|    drop(stream_count(left, cap, stream_wait(cs, left, cap, p), p), left),
        #|    stream_used(cs, stream_wait(cs, left, cap, p), n),
        #|    take(stream_count(left, cap, stream_wait(cs, left, cap, p), p), left)) &&
        #|    LENGTH(stream_queue(cs, stream_wait(cs, left, cap, p), n)) +
        #|    LENGTH(drop(stream_count(left, cap, stream_wait(cs, left, cap, p), p),
        #|    left)) < LENGTH(cs) + LENGTH(left) &&
        #|    stream_count(left, cap, stream_wait(cs, left, cap, p), p) <= cap &&
        #|    stream_count(left, cap, stream_wait(cs, left, cap, p), p) <= LENGTH(left)
      ),
    ),
    seq([
      gz_gen,
      @quote.with_inst(@ind_types.cases("list"), [q("cs")], t0 => {
        @tactics.struct_cases_tac(t0)
      }),
      rw(pieces),
      gz_split(pieces),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "stream_accept_chunk",
    q(
      (
        #|∀ chunk : List[Word[8]], ∀ cs : List[List[Word[8]]], ∀ left : List[Word[8]],
        #|∀ cap : Num, ∀ n : Num, ∀ p : Num,
        #|  p <= cap && p <= LENGTH(left) →
        #|  !stream_wait(CONS(chunk, cs), left, cap, p) &&
        #|    stream_count(left, cap, stream_wait(CONS(chunk, cs), left, cap, p), p) == p &&
        #|    stream_used(CONS(chunk, cs), stream_wait(CONS(chunk, cs), left, cap, p), n) ==
        #|    chunk &&
        #|    stream_queue(CONS(chunk, cs), stream_wait(CONS(chunk, cs), left, cap, p), n) ==
        #|    cs
      ),
    ),
    seq([
      gz_gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      have_q(q("!(cap < p)"), @int.asm_arith_tac),
      arw(pieces),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "stream_retry_suffix",
    q(
      (
        #|∀ chunk : List[Word[8]], ∀ cs : List[List[Word[8]]], ∀ left : List[Word[8]],
        #|∀ cap : Num, ∀ n : Num, ∀ p : Num,
        #|  cap < p && cap <= LENGTH(left) && n <= LENGTH(chunk) →
        #|  stream_wait(CONS(chunk, cs), left, cap, p) &&
        #|    stream_count(left, cap, stream_wait(CONS(chunk, cs), left, cap, p), p) == cap &&
        #|    LENGTH(stream_used(CONS(chunk, cs), stream_wait(CONS(chunk, cs), left, cap, p),
        #|    n)) == n &&
        #|    stream_queue(CONS(chunk, cs), stream_wait(CONS(chunk, cs), left, cap, p), n) ==
        #|    CONS(drop(n, chunk), cs)
      ),
    ),
    seq([
      gz_gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @simp.asm_simp_tac(ths(pieces + [thm("length_take")])),
    ]),
    kind="theorem",
  )
  lift_stream_join()
  prim_q(
    "stream_drive",
    q(
      (
        #|stream_drive(0, cs, left, caps, u, v, i) ==
        #|  ((NIL, NIL, 0) : (List[Word[8]], List[Word[8]], Num)) &&
        #|  stream_drive(SUC(fuel), cs, left, caps, u, v, i) ==
        #|  (if stream_done(cs, left,
        #|  caps(i)) { (NIL, left,
        #|  1) } else { stream_join(stream_used(cs, stream_wait(cs, left, caps(i), v(i)),
        #|  u(i)), take(stream_count(left, caps(i), stream_wait(cs, left, caps(i), v(i)),
        #|  v(i)), left), stream_drive(fuel,
        #|  stream_queue(cs, stream_wait(cs, left, caps(i), v(i)), u(i)),
        #|  drop(stream_count(left, caps(i), stream_wait(cs, left, caps(i), v(i)), v(i)),
        #|  left), caps, u, v, SUC(i))) })
      ),
    ),
  )
  let next = seq([
    gz_strip,
    have_q(
      q("0 < (caps : (Num) -> Num)(i)"),
      @tactics.first_assum(t => @tactics.match_accept_tac(t)),
    ),
    fixed_fact(
      "stream_step_progress",
      [
        q("cs"),
        q("left"),
        q("(caps : (Num) -> Num)(i)"),
        q("(u : (Num) -> Num)(i)"),
        q("(v : (Num) -> Num)(i)"),
      ],
      arw([]),
    ),
    @tactics.first_x_assum(t => {
      mp_at(t, [
        q(
          (
            #|stream_queue(cs, stream_wait(cs, left, (caps : (Num) -> Num)(i),
            #|  (v : (Num) -> Num)(i)), (u : (Num) -> Num)(i))
          ),
        ),
        q(
          (
            #|drop(stream_count(left, (caps : (Num) -> Num)(i),
            #|  stream_wait(cs, left, (caps : (Num) -> Num)(i), (v : (Num) -> Num)(i)),
            #|  (v : (Num) -> Num)(i)), left)
          ),
        ),
        q("(caps : (Num) -> Num)"),
        q("(u : (Num) -> Num)"),
        q("(v : (Num) -> Num)"),
        q("SUC(i)"),
      ])
    }),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([
        seq([arw([]), @int.asm_arith_tac]),
        seq([
          @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
          exists_q(q("SUC(steps)")),
          arw([
            thm("stream_join"),
            @pair.thm("PAIR_EQ"),
            @pair.thm("FST"),
            @pair.thm("SND"),
          ]),
          @tactics.first_x_assum(t => {
            if @logic.head_name(@kernel.concl(t)) == "stream_enc_inv" {
              @tactics.mp_tac(t)
            } else {
              @tactics.no_tac
            }
          }),
          rw([thm("stream_enc_inv")]),
          @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.first(
            @list.List([
              @tactics.first_assum(t => @tactics.accept_tac(@equal.gsym(t))),
              @int.asm_arith_tac,
            ]),
          ),
        ]),
      ]),
    ),
  ])
  let _ = lemma_q(
    "stream_driver_termination",
    q(
      (
        #|∀ fuel : Num, ∀ cs : List[List[Word[8]]], ∀ left : List[Word[8]],
        #|  ∀ caps : (Num) -> Num, ∀ u : (Num) -> Num, ∀ v : (Num) -> Num, ∀ i : Num,
        #|    (∀ j : Num, 0 < caps(j)) && LENGTH(cs) + LENGTH(left) < fuel →
        #|    (∃ steps : Num, stream_drive(fuel, cs, left, caps, u, v, i) ==
        #|    (stream_flat(cs), left, steps) && 0 < steps && steps <= fuel)
      ),
    ),
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([gz_gen, rw([arith_q(q("∀ n : Num, !(n < 0)"))])]),
        @tactics.thenl(
          seq([
            gz_gen,
            @simp.once_rewrite_tac(ths([thm("stream_drive")])),
            @class.cond_cases_tac,
          ]),
          @list.List([
            seq([
              @tactics.first_x_assum(t => @tactics.mp_tac(t)),
              rw([thm("stream_done")]),
              gz_strip,
              exists_q(q("1")),
              arw([thm("stream_flat")]),
              @int.arith_tac,
            ]),
            next,
          ]),
        ),
      ]),
    ),
    kind="theorem",
    doc="Every positive capacity schedule terminates within one call per chunk, one per wire byte and one final call. Empty chunks also count.",
  )
}
