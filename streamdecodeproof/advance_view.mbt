// Advance updates a saturated history length, a circular position, an
// in-slice byte count and a modulo-2^32 stream total. Only the latter
// addition may wrap at 32 bits.

///|
fn sd_advance_rules() -> Unit raise {
  let n = word("n")
  let hist = word("hist")
  let pos = word("pos")
  let made = word("made")
  let total = word("total")
  let sum = "word_add(\{hist},\{n})"
  let l = @lists.thm
  let w = @words.thm
  let mask = @equal.conv_rule(
    @calc_num.num_reduce_conv,
    at("val_low_mask", ["word_add(\{pos},\{n})", "15"]),
  )
  let _ = lemma(
    "sd_advance_length",
    "∀ hist : Word[32], ∀ n : Word[32], val(hist) <= 32768 && val(n) <= 32768 → " +
    "val(\{word(sd_adv_word(0))}) == ring_len(val(hist)+val(n))",
    seq([
      strip,
      sd_fact("val_add_nowrap", [hist, n], @int.asm_arith_tac),
      sd_fact("sd_ival_word", ["val(\{sum})"], @int.asm_arith_tac),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([w("WORD_VAL")]))),
      arw([w("WORD_IGT"), thm("ring_len")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([@int.thm("INT_OF_NUM_LT")]),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([])])),
      @tactics.conv_tac(@words.word_reduce_conv),
      @int.asm_arith_tac,
    ]),
  )
  let vals = (i : Int32) => "val(\{word(sd_adv_word(i))})"
  let _ = lemma(
    "sd_advance_view",
    "∀ hist : Word[32], ∀ pos : Word[32], ∀ made : Word[32], ∀ total : Word[32], ∀ n : Word[32], " +
    "∀ h : \{bs}, ∀ y : \{bs}, val(hist) == ring_len(LENGTH(h)) && val(pos) < 32768 && val(n) == LENGTH(y) && " +
    "val(n) <= 32768 && val(made)+val(n) < 2147483648 → " +
    "\{vals(0)} == ring_len(LENGTH(APPEND(REVERSE(y),h))) && \{vals(1)} == MOD(val(pos)+LENGTH(y),32768) && " +
    "\{vals(2)} == val(made)+LENGTH(y) && \{vals(3)} == MOD(val(total)+LENGTH(y),4294967296)",
    seq([
      strip,
      @logic.have(
        "val(\{hist}) <= 32768",
        seq([arw([thm("ring_len")]), @class.cond_cases_tac, @int.asm_arith_tac]),
      ),
      sd_fact("sd_advance_length", [hist, n], arw([])),
      sd_fact("val_add_nowrap", [pos, n], @int.asm_arith_tac),
      sd_fact("val_add_nowrap", [made, n], @int.asm_arith_tac),
      arw([
        mask,
        @bool.ispecl(@list.List([tm(total), tm(n)]), w("VAL_WORD_ADD")),
        w("DIMINDEX_32"),
        l("LENGTH_APPEND"),
        l("LENGTH_REVERSE"),
      ]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([thm("ring_len")]),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([])])),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
}
