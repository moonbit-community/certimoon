// A continuation denotes a decoder on the bytes still to come. Its budget
// is the *remaining* capacity. It returns just the as-yet undelivered
// output and counts only newly needed input. A step factors this function
// at one observable I/O boundary, without referring to its past inputs.

///|
fn decode_observations() -> Unit raise {
  let l = @lists.thm
  let cases = @quote.with_inst(@ind_types.cases("decodeResult"), [q("r")], t0 => {
    @tactics.struct_cases_tac(t0)
  })
  lift_streamDecState(
    doc="Residual semantics, total bit cursor, low-order reservoir and remaining bit count, and output credit from already consumed input.",
  )
  lift_dec_resume()
  lift_dec_bits()
  lift_dec_hold()
  lift_dec_width()
  lift_dec_credit()
  def_q(
    "dec_start",
    q(
      (
        #|dec_start((seed : List[Word[8]])) ==
        #|  DecCont((z : List[Word[8]]) => (lim : Num) =>
        #|  spec_flate_dict_into(seed, z, lim), 0, 0, 0, 0)
      ),
    ),
  )
  lift_dec_exact()
  let _ = lemma_q(
    "dec_exact_bytes",
    q(
      (
        #|∀ s : StreamDecState, ∀ used : Num,
        #|  dec_exact(s, used) →
        #|  DIV(dec_bits(s) + 7, 8) == used
      ),
    ),
    seq([
      rw([thm("dec_exact")]),
      gz_strip,
      mp_at(thm("align_byte_bounds"), [q("dec_bits(s)")]),
      rw([thm("align_byte")]),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "dec_reservoir",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ n : Num,
        #|  p + n == 8 * LENGTH(input) && n < 8 →
        #|  le_bits(input, p, n) < EXP(2, n) && DIV(p + 7, 8) == LENGTH(input)
      ),
    ),
    seq([
      gz_gen,
      rw([thm("le_bits_bound")]),
      mp_at(thm("align_byte_bounds"), [q("p")]),
      rw([thm("align_byte")]),
      @int.arith_tac,
    ]),
  )
  // lift and cut are inverses at an admissible demand. Error observations
  // remain errors, even when output was delivered before the error.
  lift_dec_lift()
  prim_q(
    "dec_cut",
    q(
      (
        #|dec_cut(Ok(ys, k), (x : List[Word[8]]), (y : List[Word[8]])) ==
        #|  Ok(drop(LENGTH(y), ys), k - LENGTH(x)) && dec_cut(Invalid, x, y) == Invalid &&
        #|  dec_cut(OutputFull, x, y) == OutputFull &&
        #|  dec_cut(Exhausted, x, y) == Exhausted &&
        #|  dec_cut(UnsupportedDictionary, x, y) == UnsupportedDictionary &&
        #|  dec_cut(ChecksumMismatch, x, y) == ChecksumMismatch &&
        #|  dec_cut(NeedDictionary(id), x, y) == NeedDictionary(id) &&
        #|  dec_cut(WrongDictionary(id), x, y) == WrongDictionary(id)
      ),
    ),
    on="decodeResult",
  )
  prim_q(
    "dec_can_split",
    q(
      (
        #|dec_can_split(Ok(ys, k), (x : List[Word[8]]), (y : List[Word[8]])) ==
        #|  (LENGTH(x) <= k && take(LENGTH(y), ys) == y && LENGTH(y) <= LENGTH(ys)) &&
        #|  dec_can_split(Invalid, x, y) == true && dec_can_split(OutputFull, x, y) == true &&
        #|  dec_can_split(Exhausted, x, y) == true &&
        #|  dec_can_split(UnsupportedDictionary, x, y) == true &&
        #|  dec_can_split(ChecksumMismatch, x, y) == true &&
        #|  dec_can_split(NeedDictionary(id), x, y) == true &&
        #|  dec_can_split(WrongDictionary(id), x, y) == true
      ),
    ),
    on="decodeResult",
  )
  let _ = lemma_q(
    "dec_lift_empty",
    q("∀ r : DecodeResult, dec_lift(r, NIL, NIL) == r"),
    seq([
      gz_gen,
      cases,
      rw([thm("dec_lift"), l("LENGTH"), l("APPEND"), @arith.thm("ADD_CLAUSES")]),
    ]),
  )
  let _ = lemma_q(
    "dec_lift_compose",
    q(
      (
        #|∀ r : DecodeResult, ∀ x : List[Word[8]], ∀ y : List[Word[8]], ∀ c : List[Word[8]],
        #|∀ out : List[Word[8]],
        #|  dec_lift(dec_lift(r, x, y), c, out) == dec_lift(r, APPEND(c, x), APPEND(out, y))
      ),
    ),
    seq([
      gz_gen,
      cases,
      rw([
        thm("dec_lift"),
        l("APPEND_ASSOC"),
        l("LENGTH_APPEND"),
        @arith.thm("ADD_ASSOC"),
      ]),
    ]),
  )
  let _ = lemma_q(
    "dec_lift_cut",
    q(
      (
        #|∀ r : DecodeResult, ∀ x : List[Word[8]], ∀ y : List[Word[8]],
        #|  dec_can_split(r, x, y) →
        #|  dec_lift(dec_cut(r, x, y), x, y) == r
      ),
    ),
    seq([
      gz_gen,
      cases,
      rw(
        [thm("dec_can_split"), thm("dec_cut"), thm("dec_lift")] + result_rules(),
      ),
      gz_strip,
      @tactics.first(
        @list.List([
          @logic.solve(@int.asm_arith_tac),
          seq([mp_at(thm("bulk_join"), [q("a0"), q("LENGTH(y)")]), arw([])]),
        ]),
      ),
    ]),
  )
  def_q(
    "dec_next",
    q(
      (
        #|dec_next((s : StreamDecState), (x : List[Word[8]]), (y : List[Word[8]]), p, v, n,
        #|  a) == DecCont((z : List[Word[8]]) => (lim : Num) =>
        #|  dec_cut(dec_resume(s, APPEND(x, z), LENGTH(y) + lim), x, y), p, v, n, a)
      ),
    ),
  )
  def_q(
    "dec_demand",
    q(
      (
        #|dec_demand((s : StreamDecState), (x : List[Word[8]]), (y : List[Word[8]])) ==
        #|  (∀ z : List[Word[8]], ∀ cap : Num,
        #|  dec_can_split(dec_resume(s, APPEND(x, z), LENGTH(y) + cap), x, y))
      ),
    ),
    doc="Every successful extension consumes at least x and begins with y. No promise is made about the output of unsuccessful extensions.",
  )
  def_q(
    "dec_agrees",
    q(
      (
        #|dec_agrees((seed : List[Word[8]]), (c : List[Word[8]]), (out : List[Word[8]]),
        #|  (s : StreamDecState)) ==
        #|  (dec_exact(s, LENGTH(c)) &&
        #|  (∀ z : List[Word[8]], ∀ cap : Num,
        #|  spec_flate_dict_into(seed, APPEND(c, z), LENGTH(out) + cap) ==
        #|  dec_lift(dec_resume(s, z, cap), c, out)))
      ),
    ),
  )
  let _ = lemma_q(
    "dec_initial_agrees",
    q("∀ seed : List[Word[8]], dec_agrees(seed, NIL, NIL, dec_start(seed))"),
    seq([
      rw(
        [
          "dec_agrees", "dec_start", "dec_resume", "dec_exact", "dec_bits", "dec_width",
          "dec_hold", "dec_lift_empty",
        ].map(thm) +
        [l("LENGTH"), l("APPEND"), @arith.thm("ADD_CLAUSES")],
      ),
      store_calc,
      rw([]),
    ]),
  )
  let _ = lemma_q(
    "dec_preserve",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ c : List[Word[8]], ∀ out : List[Word[8]],
        #|∀ s : StreamDecState, ∀ x : List[Word[8]], ∀ y : List[Word[8]], ∀ p : Num,
        #|∀ v : Num, ∀ n : Num, ∀ a : Num,
        #|  dec_agrees(seed, c, out, s) && dec_demand(s, x, y) &&
        #|    dec_exact(dec_next(s, x, y, p, v, n, a), LENGTH(c) + LENGTH(x)) →
        #|  dec_agrees(seed, APPEND(c, x), APPEND(out, y), dec_next(s, x, y, p, v, n, a))
      ),
    ),
    seq([
      rw([thm("dec_agrees"), thm("dec_demand"), l("LENGTH_APPEND")]),
      gz_strip,
      @tactics.try_tac(@logic.solve(arw([]))),
      rw([
        thm("dec_next"),
        thm("dec_resume"),
        @equal.gsym(l("APPEND_ASSOC")),
        @equal.gsym(@arith.thm("ADD_ASSOC")),
      ]),
      store_simp([@equal.gsym(thm("dec_lift_compose")), thm("dec_lift_cut")]),
    ]),
    kind="theorem",
  )
}

///|
fn decode_traces() -> Unit raise {
  let l = @lists.thm
  def_q(
    "dec_update",
    q(
      (
        #|dec_update((s : StreamDecState), (x : List[Word[8]]), (y : List[Word[8]]),
        #|  (t : StreamDecState)) ==
        #|  (dec_demand(s, x, y) && dec_width(t) < 8 && dec_hold(t) < EXP(2, dec_width(t)) &&
        #|  dec_bits(t) + dec_width(t) == dec_bits(s) + dec_width(s) + 8 * LENGTH(x) &&
        #|  LENGTH(y) + dec_credit(t) <= dec_credit(s) + 2064 * LENGTH(x) &&
        #|  t == dec_next(s, x, y, dec_bits(t), dec_hold(t), dec_width(t), dec_credit(t)))
      ),
    ),
    doc="A consumed byte funds at most eight 258-byte copies. Unused credit permits draining a suspended copy with no fresh input.",
  )
  def_q(
    "dec_complete",
    q(
      (
        #|dec_complete((t : StreamDecState)) ==
        #|  (∀ z : List[Word[8]], ∀ lim : Num, dec_resume(t, z, lim) == Ok(NIL, 0))
      ),
    ),
  )
  def_q(
    "dec_reject",
    q(
      (
        #|dec_reject((t : StreamDecState), (z : List[Word[8]])) ==
        #|  (∀ lim : Num, dec_resume(t, z, lim) == Invalid)
      ),
    ),
  )
  def_q(
    "dec_step",
    q(
      (
        #|dec_step((s : StreamDecState), (chunk : List[Word[8]]), (cap : Num), (eof : Bool),
        #|  (rc : Num), (x : List[Word[8]]), (y : List[Word[8]]), (t : StreamDecState)) ==
        #|  (dec_update(s, x, y, t) && LENGTH(x) <= LENGTH(chunk) &&
        #|  take(LENGTH(x), chunk) == x && LENGTH(y) <= cap &&
        #|  ((rc == 1 && !eof && x == chunk) || (rc == 2 && LENGTH(y) == cap) ||
        #|  (rc == 0 && dec_complete(t)) ||
        #|  (rc == 4294967295 &&
        #|  ((eof && x == chunk && dec_reject(t, NIL)) ||
        #|  (∀ z : List[Word[8]], dec_reject(t, z))))))
      ),
    ),
    doc="An observation of one active call. A syntax error rejects every extension, whereas EOF need only reject the actual truncated prefix.",
  )
  let _ = lemma_q(
    "dec_update_agrees",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ c : List[Word[8]], ∀ out : List[Word[8]],
        #|∀ s : StreamDecState, ∀ x : List[Word[8]], ∀ y : List[Word[8]],
        #|∀ t : StreamDecState,
        #|  dec_agrees(seed, c, out, s) && dec_update(s, x, y, t) →
        #|  dec_agrees(seed, APPEND(c, x), APPEND(out, y), t)
      ),
    ),
    seq([
      rw([thm("dec_update")]),
      gz_gen,
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      mp_at(thm("dec_preserve"), [
        q("seed"),
        q("c"),
        q("out"),
        q("s"),
        q("x"),
        q("y"),
        q("dec_bits(t)"),
        q("dec_hold(t)"),
        q("dec_width(t)"),
        q("dec_credit(t)"),
      ]),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.try_tac(
              @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            ),
            undisch_q(q("dec_agrees(seed, c, out, s)")),
            rw(
              [
                "dec_agrees", "dec_exact", "dec_next", "dec_bits", "dec_hold", "dec_width",
              ].map(thm),
            ),
            gz_strip,
            @tactics.first(
              @list.List([
                @tactics.first_assum(t => @tactics.accept_tac(t)),
                @int.asm_arith_tac,
              ]),
            ),
          ]),
          seq([
            @tactics.first_assum(u => @tactics.subst1_tac(@equal.gsym(u))),
            rw([]),
          ]),
        ]),
      ),
    ]),
  )
  def_q(
    "dec_trace",
    q(
      (
        #|dec_trace((seed : List[Word[8]]), (c : List[Word[8]]), (out : List[Word[8]]),
        #|  (s : StreamDecState)) ==
        #|  (∀ pred : (List[Word[8]], List[Word[8]], StreamDecState) -> Bool,
        #|  pred(NIL, NIL, dec_start(seed)) &&
        #|  (∀ c : List[Word[8]], ∀ out : List[Word[8]], ∀ s : StreamDecState,
        #|  ∀ x : List[Word[8]], ∀ y : List[Word[8]], ∀ t : StreamDecState,
        #|  ∀ chunk : List[Word[8]], ∀ cap : Num, ∀ eof : Bool, ∀ rc : Num, pred(c, out, s) &&
        #|  dec_step(s, chunk, cap, eof, rc, x, y, t) →
        #|  pred(APPEND(c, x), APPEND(out, y), t)) → pred(c, out, s))
      ),
    ),
    doc="Least relation closed under finite schedules of observations. The two byte strings record only the consumed input and the emitted output.",
  )
  let _ = lemma_q(
    "dec_trace_start",
    q("∀ seed : List[Word[8]], dec_trace(seed, NIL, NIL, dec_start(seed))"),
    seq([rw([thm("dec_trace")]), gz_strip, arw([])]),
  )
  let _ = lemma_q(
    "dec_trace_next",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ c : List[Word[8]], ∀ out : List[Word[8]],
        #|∀ s : StreamDecState, ∀ x : List[Word[8]], ∀ y : List[Word[8]],
        #|∀ t : StreamDecState, ∀ chunk : List[Word[8]], ∀ cap : Num, ∀ eof : Bool,
        #|∀ rc : Num,
        #|  dec_trace(seed, c, out, s) && dec_step(s, chunk, cap, eof, rc, x, y, t) →
        #|  dec_trace(seed, APPEND(c, x), APPEND(out, y), t)
      ),
    ),
    seq([
      rw([thm("dec_trace")]),
      gz_strip,
      @tactics.first_assum(@tactics.match_mp_tac),
      @quote.exists_l_tac([q("s"), q("chunk"), q("cap"), q("eof"), q("rc")]),
      arw([]),
      @tactics.first_assum(u => {
        @quote.with_inst(
          u,
          [q("(pred : (List[Word[8]], List[Word[8]], StreamDecState) -> Bool)")],
          t0 => @tactics.match_mp_tac(t0),
        )
      }),
      arw([]),
    ]),
  )
  let _ = lemma_q(
    "dec_trace_agrees",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ c : List[Word[8]], ∀ out : List[Word[8]],
        #|∀ s : StreamDecState,
        #|  dec_trace(seed, c, out, s) →
        #|  dec_agrees(seed, c, out, s)
      ),
    ),
    seq([
      rw([thm("dec_trace")]),
      gz_gen,
      @tactics.disch_then(u => {
        @quote.with_inst(u, [q("dec_agrees(seed)")], t0 => {
          @tactics.match_mp_tac(t0)
        })
      }),
      rw([thm("dec_initial_agrees")]),
      gz_gen,
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      @tactics.match_mp_tac(thm("dec_update_agrees")),
      exists_q(q("s")),
      arw([]),
      @tactics.first_assum(u => {
        @tactics.accept_tac(
          @bool.conjunct1(@simp.rewrite_rule(ths([thm("dec_step")]))(u)),
        )
      }),
    ]),
  )
  let _ = lemma_q(
    "dec_chunk_invariance",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ c : List[Word[8]], ∀ out : List[Word[8]],
        #|∀ s : StreamDecState,
        #|  dec_trace(seed, c, out, s) →
        #|    dec_width(s) < 8 && dec_hold(s) < EXP(2, dec_width(s)) &&
        #|    DIV(dec_bits(s) + 7, 8) == LENGTH(c) &&
        #|    (∀ z : List[Word[8]], ∀ cap : Num,
        #|    spec_flate_dict_into(seed, APPEND(c, z), LENGTH(out) + cap) ==
        #|    dec_lift(dec_resume(s, z, cap), c, out))
      ),
    ),
    seq([
      gz_strip,
      fixed_fact(
        "dec_trace_agrees",
        [q("seed"), q("c"), q("out"), q("s")],
        arw([]),
      ),
      mp_at(thm("dec_exact_bytes"), [q("s"), q("LENGTH(c)")]),
      undisch_q(q("dec_agrees(seed, c, out, s)")),
      rw([thm("dec_agrees"), thm("dec_exact")]),
      gz_strip,
      arw([]),
      @tactics.first_assum(@tactics.match_mp_tac),
      arw([]),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "dec_trace_complete",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ c : List[Word[8]], ∀ out : List[Word[8]],
        #|∀ s : StreamDecState,
        #|  dec_trace(seed, c, out, s) && dec_complete(s) →
        #|    (∀ z : List[Word[8]], ∀ cap : Num,
        #|    spec_flate_dict_into(seed, APPEND(c, z), LENGTH(out) + cap) ==
        #|    Ok(out, LENGTH(c)))
      ),
    ),
    seq([
      rw([thm("dec_complete")]),
      gz_strip,
      fixed_fact(
        "dec_chunk_invariance",
        [q("seed"), q("c"), q("out"), q("s")],
        arw([]),
      ),
      arw([thm("dec_lift"), l("APPEND_NIL"), @arith.thm("ADD_CLAUSES")]),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "dec_trace_reject",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ c : List[Word[8]], ∀ out : List[Word[8]],
        #|∀ s : StreamDecState, ∀ z : List[Word[8]],
        #|  dec_trace(seed, c, out, s) && dec_reject(s, z) →
        #|    (∀ cap : Num, spec_flate_dict_into(seed, APPEND(c, z), LENGTH(out) + cap) ==
        #|    Invalid)
      ),
    ),
    seq([
      rw([thm("dec_reject")]),
      gz_strip,
      fixed_fact(
        "dec_chunk_invariance",
        [q("seed"), q("c"), q("out"), q("s")],
        arw([]),
      ),
      arw([thm("dec_lift")]),
    ]),
    kind="theorem",
  )
}

///|
fn decode_schedules() -> Unit raise {
  let l = @lists.thm
  lift_dec_rank()
  def_q(
    "dec_offer",
    q(
      (
        #|dec_offer((cs : List[List[Word[8]]])) == (if cs == NIL { NIL } else { HD(cs) })
      ),
    ),
  )
  def_q(
    "dec_scheduled",
    q(
      (
        #|dec_scheduled((s : StreamDecState), (cs : List[List[Word[8]]]), (cap : Num),
        #|  (rc : Num), (x : List[Word[8]]), (y : List[Word[8]]), (t : StreamDecState)) ==
        #|  (0 < cap && dec_step(s, dec_offer(cs), cap, cs == NIL, rc, x, y, t))
      ),
    ),
    doc="The empty queue supplies one final empty slice with EOF. NeedOutput retries only the unconsumed suffix.",
  )
  let _ = lemma_q(
    "dec_retry",
    q(
      (
        #|∀ s : StreamDecState, ∀ cs : List[List[Word[8]]], ∀ cap : Num, ∀ rc : Num,
        #|∀ x : List[Word[8]], ∀ y : List[Word[8]], ∀ t : StreamDecState,
        #|  dec_scheduled(s, cs, cap, rc, x, y, t) && (rc == 1 || rc == 2) →
        #|  LENGTH(y) + dec_credit(t) <= dec_credit(s) + 2064 * LENGTH(x) &&
        #|    LENGTH(x) <= LENGTH(dec_offer(cs)) && take(LENGTH(x), dec_offer(cs)) == x &&
        #|    ((rc == 1 && !(cs == NIL) && x == dec_offer(cs)) || (rc == 2 && 0 < LENGTH(y)))
      ),
    ),
    seq([
      rw([thm("dec_scheduled"), thm("dec_step")]),
      gz_strip,
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.first_assum(u => {
        if @logic.head_name(@kernel.concl(u)) == "dec_update" {
          @tactics.mp_tac(@simp.rewrite_rule(ths([thm("dec_update")]))(u))
        } else {
          @tactics.no_tac
        }
      }),
      gz_strip,
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
  let simp = [
      "dec_offer", "dec_rank", "stream_queue", "stream_flat", "length_drop",
    ].map(thm) +
    [
      l("LENGTH"),
      l("HD"),
      l("TL"),
      l("NOT_CONS_NIL"),
      l("LENGTH_APPEND"),
      arith_q(q("!(1 == 2)")),
    ]
  let _ = lemma_q(
    "dec_rank_decreases",
    q(
      (
        #|∀ s : StreamDecState, ∀ cs : List[List[Word[8]]], ∀ cap : Num, ∀ rc : Num,
        #|∀ x : List[Word[8]], ∀ y : List[Word[8]], ∀ t : StreamDecState,
        #|  dec_scheduled(s, cs, cap, rc, x, y, t) && (rc == 1 || rc == 2) →
        #|  dec_rank(t, stream_queue(cs, rc == 2, LENGTH(x))) < dec_rank(s, cs)
      ),
    ),
    seq([
      gz_gen,
      @tactics.disch_tac,
      mp_at(thm("dec_retry"), [
        q("s"),
        q("cs"),
        q("cap"),
        q("rc"),
        q("x"),
        q("y"),
        q("t"),
      ]),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          arw([]),
          seq([
            @quote.with_inst(@ind_types.cases("list"), [q("cs")], t0 => {
              @tactics.struct_cases_tac(t0)
            }),
            rw(simp),
            gz_strip,
            arw(simp),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  prim_q(
    "dec_waits",
    q(
      (
        #|(dec_waits : (Num, StreamDecState, List[List[Word[8]]]) -> Bool)(0, s, cs) ==
        #|  true && dec_waits(SUC(n), s, cs) ==
        #|  (∃ cap : Num, ∃ rc : Num, ∃ x : List[Word[8]], ∃ y : List[Word[8]],
        #|  ∃ t : StreamDecState,
        #|  (dec_scheduled(s, cs, cap, rc, x, y, t) && (rc == 1 || rc == 2)) &&
        #|  dec_waits(n, t, stream_queue(cs, rc == 2, LENGTH(x))))
      ),
    ),
    doc="Some schedule can make n consecutive nonterminal calls. The capacity and the accepted prefix may change on every call.",
  )
  let _ = lemma_q(
    "dec_wait_bound",
    q(
      (
        #|∀ n : Num, ∀ s : StreamDecState, ∀ cs : List[List[Word[8]]],
        #|  dec_waits(n, s, cs) →
        #|  n <= dec_rank(s, cs)
      ),
    ),
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([@arith.thm("LE_0")]),
        seq([
          rw([thm("dec_waits")]),
          gz_strip,
          fixed_fact(
            "dec_rank_decreases",
            [q("s"), q("cs"), q("cap"), q("rc"), q("x"), q("y"), q("t")],
            arw([]),
          ),
          @tactics.first_assum(u => {
            mp_at(u, [q("t"), q("stream_queue(cs, rc == 2, LENGTH(x))")])
          }),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([arw([]), @int.asm_arith_tac]),
          ),
        ]),
      ]),
    ),
    kind="theorem",
  )
  let _ = lemma_q(
    "dec_driver_termination",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ cs : List[List[Word[8]]], ∀ n : Num,
        #|  dec_waits(n, dec_start(seed), cs) →
        #|  n <= LENGTH(cs) + 2064 * LENGTH(stream_flat(cs))
      ),
    ),
    seq([
      gz_gen,
      mp_at(thm("dec_wait_bound"), [q("n"), q("dec_start(seed)"), q("cs")]),
      rw([
        thm("dec_rank"),
        thm("dec_start"),
        thm("dec_credit"),
        @arith.thm("ADD_CLAUSES"),
      ]),
    ]),
    kind="theorem",
  )
}
