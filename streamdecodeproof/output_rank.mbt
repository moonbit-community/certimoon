// The four signed operands of the stored minimum are nonnegative
// and bounded by the slice checks or the validator. The match case
// has only the count and destination operands.

///|
fn sd_output_rank() -> Unit raise {
  let cnt = word("c80")
  let pos = word("c60")
  let u = word("c0")
  let made = word("c4")
  let n = word("n")
  let cap = word("cap")
  let vars = "∀ n : Word[32], ∀ cap : Word[32], ∀ c0 : Word[32], ∀ c4 : Word[32], ∀ c60 : Word[32], ∀ c80 : Word[32], "
  let space = "word_sub(\{cap},\{made})"
  let input = "word_sub(\{n},\{u})"
  let room = "word_sub(\{word("word(32768)")},\{pos})"
  let base = "val(c4) < val(cap) && val(cap) < 2147483648 && 0 < val(c80) && val(c80) <= 65535"
  let extra = "val(c0) < val(n) && val(n) < 2147483648 && val(c60) < 32768"
  let mask = @words.word_reduce_conv(tm("val(\{word("word(32768)")})"))
  for stored in [false, true] {
    let k = "val(\{sd_copy_size(stored)})"
    let facts = [sd_fact("val_sub_nowrap", [cap, made], @int.asm_arith_tac)]
    if stored {
      facts.push(sd_fact("val_sub_nowrap", [n, u], @int.asm_arith_tac))
      facts.push(
        sd_fact(
          "val_sub_nowrap",
          [word("word(32768)"), pos],
          seq([rw([mask]), @int.asm_arith_tac]),
        ),
      )
      facts.push(@tactics.rule_assum_tac(@simp.rewrite_rule(ths([mask]))))
      facts.push(sd_fact("sd_min32_positive", [cnt, input], @int.asm_arith_tac))
      facts.push(
        sd_fact(
          "sd_min32_positive",
          [sd_min_word(cnt, input), space],
          @int.asm_arith_tac,
        ),
      )
      facts.push(
        sd_fact(
          "sd_min32_positive",
          [sd_min_word(sd_min_word(cnt, input), space), room],
          @int.asm_arith_tac,
        ),
      )
    } else {
      facts.push(sd_fact("sd_min32_positive", [cnt, space], @int.asm_arith_tac))
    }
    let _ = lemma(
      if stored {
        "sd_stored_size"
      } else {
        "sd_match_size"
      },
      vars +
      base +
      (if stored { " && " + extra } else { "" }) +
      " → 0 < \{k} && \{k} <= val(c80) && val(c4)+\{k} <= val(cap)" +
      (if stored {
        " && val(c0)+\{k} <= val(n) && val(c60)+\{k} <= 32768"
      } else {
        ""
      }),
      seq([
        gen,
        @tactics.disch_tac,
        @logic.split_conjs(),
        seq(facts),
        @int.asm_arith_tac,
      ]),
      kind="theorem",
    )
  }
  let work = "sd_work(val(n),val(cap),val(c0),val(c4),held,ph,sub)"
  let x = word("x")
  let k = word("k")
  let next = "sd_work(val(n),val(cap),val(word_add(c0,x)),val(word_add(c4,k)),held,next,mode)"
  let _ = lemma(
    "sd_output_decreases",
    vars +
    "∀ x : Word[32], ∀ k : Word[32], ∀ held : Num, ∀ ph : Num, ∀ sub : Num, ∀ next : Num, ∀ mode : Num, " +
    "val(c0)+val(x) <= val(n) && 0 < val(k) && val(c4)+val(k) <= val(cap) → \{next} < \{work}",
    seq([
      gen,
      @tactics.disch_tac,
      @tactics.mp_tac(@bool.ispec(tm(n), @words.thm("VAL_BOUND"))),
      @tactics.mp_tac(@bool.ispec(tm(cap), @words.thm("VAL_BOUND"))),
      rw([@words.thm("DIMINDEX_32")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      strip,
      sd_fact("val_add_nowrap", [u, x], @int.asm_arith_tac),
      sd_fact("val_add_nowrap", [made, k], @int.asm_arith_tac),
      @tactics.match_mp_tac(thm("sd_step_rank_decreases")),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  let words = [n, cap, u, made, pos, cnt]
  for path in ["literal", "match", "stored"] {
    let literal = path == "literal"
    let stored = path == "stored"
    let len = if literal { word("word(1)") } else { sd_copy_size(stored) }
    let read = if stored { len } else { word("word(0)") }
    let guard_ = if literal {
      "val(c0) <= val(n) && val(c4) < val(cap)"
    } else if stored {
      base + " && " + extra
    } else {
      base + " && val(c0) <= val(n)"
    }
    let count = if literal {
      @tactics.all_tac
    } else {
      sd_fact(
        if stored {
          "sd_stored_size"
        } else {
          "sd_match_size"
        },
        words,
        arw([]),
      )
    }
    let args = words +
      [read, len] +
      ["held", "ph", "sub", "next", "mode"].map(s => "(\{s} : Num)")
    let used = if stored { "word_add(c0,\{read})" } else { "c0" }
    let _ = lemma(
      "sd_" + path + "_decreases",
      vars +
      "∀ held : Num, ∀ ph : Num, ∀ sub : Num, ∀ next : Num, ∀ mode : Num, " +
      "\{guard_} → sd_work(val(n),val(cap),val(\{used}),val(word_add(c4,\{len})),held,next,mode) < \{work}",
      seq([
        strip,
        count,
        @tactics.mp_tac(at("sd_output_decreases", args)),
        rw([
          @words.thm("WORD_ADD_0"),
          @words.thm("VAL_WORD_0"),
          @arith.thm("ADD_CLAUSES"),
        ]),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            seq([@tactics.conv_tac(@words.word_reduce_conv), @int.asm_arith_tac]),
            @tactics.disch_then(t => @tactics.accept_tac(t)),
          ]),
        ),
      ]),
      kind="theorem",
    )
  }
}
