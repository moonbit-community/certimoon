// An outstanding stored run is a real truncation at EOF, including
// when there is no output space. The token alternatives are impossible
// in phase 4. Its input cursor is byte aligned.

///|
fn sd_stored_rejection() -> Unit raise {
  let s = sd_state
  let c = "(c : \{bs})"
  let t = "(t : StreamDecState)"
  let seed = "(seed : \{bs})"
  let h = "(h : \{bs})"
  let part = "(part : \{bs})"
  let p = "(p : Num)"
  let phase = "(phase : Phase)"
  let out = "(out : \{bs})"
  let token = "sd_token_prefix(\{s},\{c},\{seed},\{h},\{part},\{p},dec_bits(\{t}),(dd : \{sd_ns}),(ll : \{sd_ns}))"
  let _ = lemma(
    "sd_stored_rejection",
    "∀ state : \{bs}, ∀ t : StreamDecState, ∀ seed : \{bs}, ∀ c : \{bs}, ∀ out : \{bs}, " +
    "sd_residual(state,t,seed,c,out) && sd_running(state) && sd_at(state,12) == 4 → dec_reject(t,NIL)",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @logic.have(
        "0 < sd_at(\{s},80) && sd_at(\{s},52) == 0",
        seq([
          @tactics.undisch_tac(tm("sd_running(\{s})")),
          arw([thm("sd_running")]),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          rw([]),
          @tactics.disch_tac,
          @logic.split_conjs(),
          arw([]),
        ]),
      ),
      @logic.split_conjs(),
      @tactics.undisch_tac(tm("sd_residual(\{s},\{t},\{seed},\{c},\{out})")),
      rw([thm("sd_residual"), thm("dec_exact"), thm("sd_command")]),
      @tactics.thenl(
        @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
        @list.List([
          seq([
            @tactics.match_mp_tac(
              at("sd_stored_eof", [
                s,
                c,
                p,
                "dec_bits(\{t})",
                part,
                h,
                seed,
                "sd_at(\{s},44)",
                t,
              ]),
            ),
            @tactics.undisch_tac(
              tm(
                "sd_boundary(\{t},\{seed},sd_at(\{s},44),\{c},\{out},\{h},\{p},\{phase})",
              ),
            ),
            arw([]),
            @tactics.disch_tac,
            arw([]),
            @int.asm_arith_tac,
          ]),
          seq([
            @tactics.undisch_tac(tm(token)),
            arw([
              thm("sd_token_prefix"),
              thm("sd_distance_prefix"),
              arith("!(4 == 8)"),
              arith("!(4 == 9)"),
            ]),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

///|
/// Failure publishes a terminal header, so a partial field or search
/// may remain in scratch. The global bounds on those cells still hold.
fn sd_eof_header() -> Unit raise {
  let xs = sd_xs
  let phase = word("phase")
  let bad = word("word(11)")
  let rc = word("word(4294967295)")
  let cells = Array::makei(30, i => i * 4)
  let (before, active) = sd_header_stores(xs, [(12, phase)], cells)
  let (after, report) = sd_header_stores(xs, [(12, bad), (32, rc)], cells)
  let _ = lemma(
    "sd_eof_header",
    "∀ xs : \{bs}, ∀ phase : Word[32], 40960 <= LENGTH(xs) && sd_running(\{before}) → sd_valid(\{after})",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      active,
      report,
      @tactics.undisch_tac(tm("sd_running(\{before})")),
      arw(
        ["sd_running", "sd_common", "sd_private", "sd_valid"].map(thm) +
        [
          @words.word_reduce_conv(tm("val(\{bad})")),
          @words.word_reduce_conv(tm("val(\{rc})")),
          arith("!(11 == 1)"),
          arith("!(11 == 10)"),
          arith("1 <= 11"),
          arith("11 <= 22"),
        ],
      ),
      @tactics.disch_tac,
      @logic.split_conjs(),
      arw([]),
    ]),
  )
}
