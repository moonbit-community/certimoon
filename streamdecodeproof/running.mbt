// Keep the active header checks available between instructions. The saved
// phase is overlaid from local 10. The status is chosen only at report.

///|
fn sd_header_stores(
  start : String,
  writes : Array[(Int32, String)],
  offsets : Array[Int32],
) -> (String, @tactics.Tactic) raise {
  let mut current = start
  let steps = []
  for j, (a, value) in writes {
    let args = [current, a.to_string(), value]
    steps.push(sd_fact("sd_write_view", args, @int.asm_arith_tac))
    for offset in offsets {
      if !writes[j:].to_owned().iter().any(z => z.0 == offset) {
        steps.push(
          sd_fact(
            "sd_write_other32",
            args + [offset.to_string()],
            @int.asm_arith_tac,
          ),
        )
      }
    }
    current = "sd_write(\{current},\{a},\{value})"
  }
  (current, seq(steps))
}

///|
fn sd_running_rules() -> Unit raise {
  let s = sd_state
  let phase = "sd_at(\{s},12)"
  let active = "2 <= \{phase} && \{phase} <= 9"
  let off = @logic.have(
    "!(\{phase} == 1) && !(\{phase} == 10) && !(\{phase} == 11)",
    @int.asm_arith_tac,
  )
  let _ = lemma(
    "sd_running_valid",
    "∀ state : \{bs}, \{active} → (sd_valid(state) == (sd_running(state) && (sd_at(state,32) == 1 || sd_at(state,32) == 2)))",
    seq([
      strip,
      off,
      @logic.split_conjs(),
      arw([thm("sd_valid"), thm("sd_running")]),
      g => @tactics.accept_tac(@class.taut(g.1))(g),
    ]),
  )
  let fields = Array::makei(30, i => i * 4)
  let eof = word("eof")
  let status = word("status")
  let zero = word("word(0)")
  let two = word("word(2)")
  let stores = [(0, zero), (4, zero), (20, eof)]
  let (resumed, reset) = sd_header_stores(s, stores, fields)
  let (published, report) = sd_header_stores(s, [(32, status)], fields)
  let deps = ["sd_running", "sd_common", "sd_private"].map(thm)
  let _ = lemma(
    "sd_running_resume",
    "∀ state : \{bs}, ∀ eof : Word[32], 40960 <= LENGTH(state) && val(eof) <= 1 && sd_running(state) → " +
    "sd_running(\{resumed}) && sd_at(\{resumed},12) == \{phase} && sd_at(\{resumed},40) == sd_at(state,40) && " +
    "sd_at(\{resumed},20) == val(eof) && LENGTH(\{resumed}) == LENGTH(state) && sd_write(\{resumed},12,word(\{phase})) == \{resumed}",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      reset,
      @tactics.mp_tac(at("sd_write_same", [resumed, "12"])),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, seq([arw([]), @tactics.disch_tac])]),
      ),
      @tactics.undisch_tac(tm("sd_running(\{s})")),
      arw(deps),
      @tactics.disch_tac,
      @logic.split_conjs(),
      arw([]),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "sd_running_report",
    "∀ state : \{bs}, ∀ status : Word[32], 40960 <= LENGTH(state) && sd_running(state) && (val(status) == 1 || val(status) == 2) → sd_valid(\{published})",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      report,
      @logic.have(
        active,
        seq([
          @tactics.undisch_tac(tm("sd_running(\{s})")),
          rw([thm("sd_running")]),
          strip,
          arw([]),
        ]),
      ),
      sd_fact("sd_running_valid", [published], arw([])),
      @tactics.undisch_tac(tm("sd_running(\{s})")),
      arw(deps),
    ]),
    kind="theorem",
  )
  let tail = "(tail : \{bs})"
  let seed = "(seed : \{bs})"
  let init = "APPEND(sd_initial,\{tail})"
  let n = "ring_len(LENGTH(\{seed}))"
  let pos = "ring_start(\{seed})"
  let writes = [
    (56, word("word(\{n})")),
    (60, word("word(\{pos})")),
    (20, eof),
    (12, two),
  ]
  let (_, setup) = sd_header_stores(init, writes, fields)
  let view = "sd_seed_view(\{tail},\{seed},\{eof})"
  let _ = lemma(
    "sd_running_seed",
    "∀ tail : \{bs}, ∀ seed : \{bs}, ∀ eof : Word[32], 40704 <= LENGTH(tail) && val(eof) <= 1 → " +
    "sd_running(\{view}) && sd_at(\{view},40) == 0 && sd_at(\{view},12) == 2 && " +
    "sd_at(\{view},8) == 0 && sd_at(\{view},24) == 0 && sd_at(\{view},28) == 0 && sd_at(\{view},36) == 0 && sd_at(\{view},44) == 32768",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.mp_tac(at("sd_seed_length", [seed])),
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact("sd_val_word", [n], @int.asm_arith_tac),
      sd_fact("sd_val_word", [pos], @int.asm_arith_tac),
      @logic.have(
        "LENGTH(\{init}) == 256+LENGTH(tail)",
        rw([@lists.thm("LENGTH_APPEND"), thm("sd_initial_length")]),
      ),
      setup,
      arw(
        deps +
        [
          thm("sd_seed_view"),
          thm("sd_initial_cells"),
          @words.word_reduce_conv(tm("val(\{two})")),
        ],
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
      rw([thm("ring_len"), thm("ring_start")]),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, rw([])])),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
}
