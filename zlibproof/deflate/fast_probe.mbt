// Three-byte probe loads and single-literal fixed-Huffman cost rule.

///|
fn probe_rules() -> Unit raise {
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let j = "(j : Word[32])"
  let al = "(al : Num)"
  let fr = region(stars([fast_spans[0]], frame))
  for
    (name, rule, extra) in [
      ("enc_probe16", "enc_load16", []),
      ("enc_probe8", "st_load_byte_offset", ["(off : Num)"]),
    ] {
    let base = @equal.beta_rule(at(rule, [v, lc, src, xs, fr, j, al] + extra))
    let focus = @equal.once_depth_conv(@logic.focus_region(1))
    let view = @equal.conv_rule(
      @equal.rand_conv(@equal.thenc(@equal.rator_conv(focus), @equal.rand_conv(focus))),
      base,
    )
    @logic.record(
      name,
      @bool.gen_all(@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(view)),
    )
  }
}

///|
fn literal_arm() -> Unit raise {
  let w = @words.thm
  let b = "(b : Word[8])"
  let n = "val(\{b})"
  let _ = lemma(
    "enc_literal_price",
    "∀ b : Word[8], " +
    "word_add(wasm_bool(word_uge((word_zx(b) : Word[32]),word(144))),word(8)) == word(enc_token_cost(EmitByte(b)))",
    seq([
      gen(),
      @tactics.assume_tac(at("val_byte_bound", [b])),
      rw([thm("enc_literal_cost"), thm("fixed_width"), thm("val_uge")]),
      asimp([
        w("VAL_WORD_ZX"),
        w("DIMINDEX_8"),
        w("DIMINDEX_32"),
        arith("8 <= 32"),
      ]),
      val_words_tac(),
      rw([arith("∀ j : Num, (j >= 144) == !(j < 144)")]),
      @class.asm_cases_tac(tm("\{n} < 144")),
      arw([@wasm.thm("wasm_bool"), @equal.gsym(w("WORD_ADD"))]),
      calc(),
      rw([]),
    ]),
  )
}
