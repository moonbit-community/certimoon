// Normalize select at i32, so a sequence of selections is still a
// concrete numeric operand for the next symbolic instruction.

///|
fn field_rules() -> Unit raise {
  def(
    "zpick", "zpick((x : Word[32]),(y : Word[32]),b) == (if b { x } else { y })",
  )
  let pick = lemma(
    "zpick_value",
    "∀ x : Word[32], ∀ y : Word[32], ∀ b : Bool, (if wasm_bool(b) == word(0) { \{i32("y")} } else { \{i32("x")} }) == \{i32("zpick(x,y,b)")}",
    seq([
      gen(),
      rw([thm("wasm_bool_zero"), thm("zpick")]),
      @class.bool_cases_tac(tm("(b : Bool)")),
      rw([]),
    ]),
  )
  let rule = @kernel.inst_rule(
    @list.List([
      (tm(i32("x1")), tm("(x : Value)")),
      (tm(i32("y1")), tm("(y : Value)")),
      (tm("wasm_bool((b : Bool))"), tm("(c : Word[32])")),
    ]),
    @bool.spec_all(thm("zselect")),
  )
  @logic.record(
    "zselect32",
    @bool.gen_all(@simp.rewrite_rule(ths([pick]))(rule)),
  )
  let _ = lemma(
    "zwindow_word",
    "∀ x : Word[8], DIV(val(x),16) <= 7 → word_jshl((word(1) : Word[32]),word_add(word_jushr(word_zx(x),word(4)),word(8))) == word(EXP(2,DIV(val(x),16)+8)) && EXP(2,DIV(val(x),16)+8) <= 32768",
    seq([
      strip(),
      have("DIV(val((x : Word[8])),16)+8 < 32", @int.asm_arith_tac),
      have(
        "EXP(2,DIV(val((x : Word[8])),16)+8) <= EXP(2,15)",
        seq([rw([@arith.thm("LE_EXP")]), @int.asm_arith_tac]),
      ),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      rw([
        @words.thm("word_jushr"),
        @words.thm("word_ushr"),
        thm("val_byte_zx"),
        @words.thm("VAL_WORD"),
        @words.thm("DIMINDEX_32"),
      ]),
      calc(),
      strip(),
      asimp([
        @equal.gsym(@words.thm("WORD_ADD")),
        thm("zshl"),
        @arith.thm("MULT_CLAUSES"),
      ]),
    ]),
  )
  for
    (table, name, count, k, group, off, maxv) in [
      ("len", "length", 29, 2, 4, 3, 258),
      ("dist", "distance", 30, 1, 2, 1, 32768),
    ] {
    let idx = "(word(i) : Word[32])"
    let e = "zpick(word_sub(word_jushr(\{idx},word(\{k})),word(1)),word(0),word_uge(\{idx},word(\{2*group})))"
    let e = if k == 2 { "zpick(\{e},word(0),!(\{idx} == word(28)))" } else { e }
    let shift = "word_jshl(word_add(word_and(\{idx},word(\{group-1})),word(\{group})),\{e})"
    let base = "word_add(zpick(\{idx},\{shift},word_ult(\{idx},word(\{2*group}))),word(\{off}))"
    let base = if k == 2 {
      "zpick(word(258),\{base},\{idx} == word(28))"
    } else {
      base
    }
    let facts = (x : String, y : String) => {
      "\{e} == word(\{y}) && \{base} == word(\{x}) && \{y} <= 13 && 1 <= \{x} && \{x} + EXP(2,\{y}) <= \{maxv+1}"
    }
    let formula = name + "_formula(i)"
    let m = lemma(
      "z\{name}_words",
      "∀ i : Num, i < \{count} → " +
      facts("FST(\{formula})", "SND(\{formula})"),
      seq([
        @tactics.conv_tac(@calc_num.expand_cases_conv),
        rw([thm("zpick"), thm(name + "_formula")]),
        @tactics.repeat_tac(
          @tactics.changed_tac(
            seq([
              @tactics.conv_tac(@words.word_reduce_conv),
              calc(),
              rw([@pair.thm("FST"), @pair.thm("SND")]),
            ]),
          ),
        ),
      ]),
    )
    let _ = lemma(
      "z\{name}_field",
      "∀ i : Num, i < \{count} → " +
      facts("EL(i,\{table}_base)", "EL(i,\{table}_extra)"),
      seq([
        gen(),
        @tactics.disch_tac,
        @tactics.mp_tac(specialize(m, ["(i : Num)"])),
        asimp([
          thm(name + "_formula_correct"),
          @pair.thm("FST"),
          @pair.thm("SND"),
        ]),
      ]),
    )
  }
}
