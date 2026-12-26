// Turn a suspended point back into the requested call-level observation.
// The saved phase belongs to the loop and the EOF word to the caller.

///|
fn sd_point_exit() -> Unit raise {
  let s = sd_state
  let xs = sd_xs
  let v = "(v : StreamDecState)"
  let t = "(t : StreamDecState)"
  let chunk = "(chunk : \{bs})"
  let x = "(x : \{bs})"
  let y = "(y : \{bs})"
  let n = word("n")
  let cap = word("cap")
  let eof = word("eof")
  let phase = word("phase")
  let status = word("status")
  let last = "(last : Bool)"
  let view = "sd_write(\{xs},12,\{phase})"
  let next = sd_publish(xs, "phase", "status")
  let vars = "∀ state : \{bs}, ∀ xs : \{bs}, ∀ v : StreamDecState, ∀ chunk : \{bs}, " +
    "∀ n : Word[32], ∀ cap : Word[32], ∀ eof : Word[32], ∀ phase : Word[32], ∀ status : Word[32], ∀ last : Bool, " +
    "∀ x : \{bs}, ∀ y : \{bs}, ∀ t : StreamDecState, ∀ rank : Num, "
  let point = "sd_point(\{s},\{v},\{view},\{chunk},\{n},\{cap},\{eof},\{x},\{y},\{t},rank)"
  let ready = "40960 <= LENGTH(xs) && val(n) == LENGTH(chunk) && val(eof) == (if last { 1 } else { 0 })"
  let wait = "((val(status) == 1 && !last && x == chunk) || (val(status) == 2 && LENGTH(y) == val(cap)))"
  let ans = "sd_raw_answer(sd_rep,state,v,chunk,val(cap),last,val(status),\{next},x,y)"
  let fields = [0, 4, 8, 20, 24, 28, 36, 40, 44, 48, 52]
  let suffix = seq([
    @tactics.undisch_tac(tm("drop(40960,\{view}) == drop(40960,\{s})")),
    arw([]),
  ])
  let setup = seq([
    gen,
    @tactics.disch_tac,
    @logic.split_conjs(),
    sd_fact("sd_write_view", [xs, "12", phase], @int.asm_arith_tac),
    sd_fact("sd_write_suffix", [xs, "12", phase, "40960"], @int.asm_arith_tac),
    seq(
      fields.map(k => {
        sd_fact(
          "sd_write_other32",
          [xs, "12", phase, k.to_string()],
          @int.asm_arith_tac,
        )
      }),
    ),
    @tactics.undisch_tac(
      tm(point.replace_all(old=",rank)", new=",(rank : Num))")),
    ),
    rw([thm("sd_point")]),
    @tactics.disch_tac,
    @logic.split_conjs(),
  ])
  let _ = lemma(
    "sd_point_wait",
    vars +
    "\{point} && \{ready} && 2 <= val(phase) && val(phase) <= 9 && \{wait} → \{ans}",
    seq([
      setup,
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      sd_fact(
        "sd_running_report",
        [view, status],
        seq([arw([]), @int.asm_arith_tac]),
      ),
      @tactics.match_mp_tac(
        at("sd_account_answer", [
          xs,
          phase,
          status,
          v,
          t,
          chunk,
          "val(\{cap})",
          last,
          x,
          y,
          "(seed : \{bs})",
          "APPEND((base : \{bs}),\{x})",
          "(out : \{bs})",
          s,
        ]),
      ),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(
        @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
      ),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.try_tac(
        @logic.solve(
          seq([
            @tactics.undisch_tac(tm("sd_frame_same(\{s},\{view})")),
            arw([thm("sd_frame_same")]),
          ]),
        ),
      ),
      @tactics.try_tac(
        @logic.solve(
          seq([
            @tactics.conv_tac(@equal.sym_conv),
            @tactics.first_assum(u => @tactics.accept_tac(u)),
          ]),
        ),
      ),
      suffix,
    ]),
    kind="theorem",
  )
  let stop = "(val(phase) == 10 && val(status) == 0) || (val(phase) == 11 && val(status) == 4294967295)"
  let rc = "(if sd_at(\{view},12) == 10 { word(0) } else { word(4294967295) })"
  let actual = "sd_valid(sd_write(\{view},32,\{rc}))"
  let _ = lemma(
    "sd_point_terminal",
    vars + "\{point} && \{ready} && (\{stop}) → \{ans}",
    seq([
      setup,
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.try_tac(
        @logic.solve(
          seq([
            @tactics.undisch_tac(tm("sd_running(\{view})")),
            rw([thm("sd_running")]),
            @int.asm_arith_tac,
          ]),
        ),
      ),
      @logic.have(
        "\{status} == \{rc}",
        seq([
          @tactics.conv_tac(@equal.try_conv(@equal.sym_conv)),
          rw([@equal.gsym(@words.thm("VAL_EQ"))]),
          @class.cond_cases_tac,
          @tactics.conv_tac(@words.word_reduce_conv),
          @int.asm_arith_tac,
        ]),
      ),
      @logic.have(
        "sd_valid(\{next})",
        seq([@tactics.undisch_tac(tm(actual)), arw([])]),
      ),
      @tactics.match_mp_tac(
        at("sd_publish_answer", [
          xs,
          phase,
          status,
          v,
          t,
          chunk,
          "val(\{cap})",
          last,
          x,
          y,
          s,
        ]),
      ),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(
        @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
      ),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.try_tac(@logic.solve(suffix)),
      @tactics.try_tac(
        @logic.solve(
          seq([
            @tactics.undisch_tac(tm("sd_frame_same(\{s},\{view})")),
            arw([thm("sd_frame_same")]),
          ]),
        ),
      ),
      rw([thm("sd_finish_step")]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(
        @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
      ),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.try_tac(
        @logic.solve(
          seq([
            @tactics.conv_tac(@equal.sym_conv),
            @tactics.first_assum(u => @tactics.accept_tac(u)),
          ]),
        ),
      ),
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([
              @tactics.disj1_tac,
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.first_assum(u => @tactics.accept_tac(u)),
            ]),
          ),
          seq([
            @tactics.disj2_tac,
            @tactics.disj1_tac,
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.try_tac(
              @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
            ),
            @tactics.disj2_tac,
            @tactics.first_assum(u => @tactics.accept_tac(u)),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  let bad = word("word(11)")
  let failed = word("word(4294967295)")
  let image = sd_publish(xs, "word(11)", "word(4294967295)")
  let answer = "sd_raw_answer(sd_rep,state,v,chunk,val(cap),last,val(\{failed}),\{image},x,y)"
  let _ = lemma(
    "sd_point_truncated",
    vars.replace_all(old="∀ status : Word[32], ", new="") +
    "\{point} && \{ready} && 2 <= val(phase) && val(phase) <= 9 && last && x == chunk && dec_reject(t,NIL) → \{answer}",
    seq([
      setup,
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      sd_fact("sd_eof_header", [xs, phase], arw([])),
      @tactics.undisch_tac(
        tm(
          "sd_account(\{view},\{v},\{x},\{y},\{t},(seed : \{bs}),APPEND((base : \{bs}),x),(out : \{bs}))",
        ),
      ),
      rw([thm("sd_account"), thm("sd_residual")]),
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.match_mp_tac(
        at("sd_publish_answer", [
          xs,
          bad,
          failed,
          v,
          t,
          chunk,
          "val(\{cap})",
          last,
          x,
          y,
          s,
        ]),
      ),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(
        @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
      ),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.try_tac(@logic.solve(suffix)),
      @tactics.try_tac(@logic.solve(arw([]))),
      @tactics.try_tac(
        @logic.solve(
          seq([
            @tactics.undisch_tac(tm("sd_frame_same(\{s},\{view})")),
            arw([thm("sd_frame_same")]),
          ]),
        ),
      ),
      rw([
        thm("sd_finish_step"),
        @words.word_reduce_conv(tm("val(\{bad})")),
        @words.word_reduce_conv(tm("val(\{failed})")),
        arith("!(4294967295 == 0)"),
      ]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(
        @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
      ),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.try_tac(
        @logic.solve(
          seq([
            @tactics.conv_tac(@equal.sym_conv),
            @tactics.first_assum(u => @tactics.accept_tac(u)),
          ]),
        ),
      ),
      arw([]),
    ]),
    kind="theorem",
  )
}
