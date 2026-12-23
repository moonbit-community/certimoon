// Connect the numeric result of Continue to the driver on a nonempty
// queue. A producer reports the amount it wrote plus any bytes still
// pending. This distinguishes an exact fit from a blocked drain.

///|
fn schedule_rules() -> Unit raise {
  let r = "(r : \{reply_ty})"
  let b = "(cap : Num)"
  let produced = "(cap-se_room(r))"
  let p = "(\{produced}+se_pending(r))"
  let _ = lemma(
    "se_continue_counts",
    "∀ n : Num, ∀ cap : Num, ∀ len : Num, ∀ r : \{reply_ty}, " +
    "se_result(n,cap,0,r) && \{produced} <= len → " +
    "((se_status(r) == 1 && se_left(r) == 0 && !(cap < \{p}) && \{p} == \{produced} && \{p} <= len) || " +
    "(se_status(r) == 2 && se_room(r) == 0 && cap < \{p} && cap <= len && se_left(r) <= n))",
    seq([rw([thm("se_result")]), @int.arith_tac]),
  )
  let left = "(left : \{bs})"
  let chunk = "(chunk : \{bs})"
  let cs = "CONS(chunk,cs)"
  let wait = "stream_wait(\{cs},left,cap,\{p})"
  let taken = "LENGTH(chunk)-se_left(r)"
  let q = "stream_queue(\{cs},\{wait},\{taken})"
  let _ = lemma(
    "se_schedule_continue",
    "∀ chunk : \{bs}, ∀ cs : List[\{bs}], ∀ left : \{bs}, " +
    "∀ cap : Num, ∀ r : \{reply_ty}, se_result(LENGTH(chunk),cap,0,r) && \{produced} <= LENGTH(left) → " +
    "(\{wait} == (se_status(r) == 2)) && stream_count(left,cap,\{wait},\{p}) == \{produced} && " +
    "LENGTH(stream_used(\{cs},\{wait},\{taken})) == \{taken} && " +
    "\{q} == (if se_status(r) == 2 { CONS(drop(\{taken},chunk),cs) } else { cs })",
    seq([
      gen,
      @tactics.disch_then(t => {
        @tactics.strip_assume_tac(
          @bool.mp(
            at("se_continue_counts", [
              "LENGTH(\{chunk})",
              b,
              "LENGTH(\{left})",
              r,
            ]),
            t,
          ),
        )
      }),
      @simp.asm_simp_tac(
        ths(
          [
            "stream_wait", "stream_count", "stream_used", "stream_queue", "length_take",
          ].map(thm) +
          [
            @lists.thm("HD"),
            @lists.thm("TL"),
            @lists.thm("NOT_CONS_NIL"),
            arith("!(1 == 2)"),
            arith("∀ n : Num, n-0 == n"),
            arith("∀ n : Num, ∀ k : Num, n-k <= n"),
          ],
        ),
      ),
      @tactics.repeat_tac(@class.cond_cases_tac),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "se_schedule_finish",
    "∀ left : \{bs}, ∀ cap : Num, ∀ r : \{reply_ty}, " +
    "se_result(0,cap,1,r) && \{p} <= LENGTH(left) && " +
    "(se_status(r) == 0 → LENGTH(left) == \{produced}) → " +
    "(stream_done(NIL,left,cap) == (se_status(r) == 0)) && " +
    "(se_status(r) == 2 → \{produced} == cap && cap < LENGTH(left))",
    seq([rw([thm("stream_done"), thm("se_result")]), @int.arith_tac]),
    kind="theorem",
  )
}

///|
fn checksum_rules() -> Unit raise {
  let xs = "(xs : \{bs})"
  let ys = "(ys : \{bs})"
  let vars = "∀ xs : \{bs}, ∀ ys : \{bs}, "
  let _ = lemma(
    "se_adler_append",
    vars + "adler32_seed_update(adler32(xs),ys) == adler32(APPEND(xs,ys))",
    seq([
      gen,
      @tactics.mp_tac(at("adler32_seed_append", ["1", xs, ys])),
      rw([thm("adler32_seed_one")]),
      @tactics.disch_then(t => @tactics.accept_tac(@equal.sym(t))),
    ]),
  )
  let _ = lemma(
    "se_crc_append",
    vars + "crc32_public(crc32(xs),ys) == crc32(APPEND(xs,ys))",
    seq([
      gen,
      @tactics.mp_tac(
        at("crc32_public_append", ["(word(0) : Word[32])", xs, ys]),
      ),
      rw([thm("crc32_public_zero")]),
    ]),
  )
  let _ = lemma(
    "se_checksum_tail",
    vars +
    "store_be32(adler32_seed_update(adler32(xs),ys)) == store_be32(adler32(APPEND(xs,ys))) && " +
    "APPEND(serialise_i32(crc32_public(crc32(xs),ys))," +
    "serialise_i32(word_add(word(LENGTH(xs)),word(LENGTH(ys))))) == store_gtail(APPEND(xs,ys))",
    rw([
      thm("store_gtail"),
      thm("se_adler_append"),
      thm("se_crc_append"),
      @lists.thm("LENGTH_APPEND"),
      @words.thm("WORD_ADD"),
    ]),
    kind="theorem",
    doc="Only the accepted slice extends the checksum. Word addition wraps ISIZE even for streams exceeding four GiB.",
  )
}
