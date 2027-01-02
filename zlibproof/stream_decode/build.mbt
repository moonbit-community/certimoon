// Canonical Huffman builder acceptance predicate, count-zeroing rule,
// and width-byte bound lemma.

///|
fn sd_build_views() -> Unit raise {
  let sd_raw = "(raw : \{bs})"
  def(
    "sd_accept",
    "sd_accept(\{sd_lens},\{sd_depth},\{word("allow")}) == " +
    "(tree_complete(lens,depth) || (!(depth == 7) && tree_singleton(lens)) || (allow == word(1) && ALL((x : Num) => x == 0,lens)))",
  )
  let z = word("word(0)")
  let first = @bool.gen_all(
    @simp.rewrite_rule(
      ths([
        @words.thm("WORD_ADD_0"),
        @words.thm("VAL_WORD_0"),
        @arith.thm("ADD_CLAUSES"),
        @wasm.thm("take"),
        @wasm.thm("drop"),
        @lists.thm("APPEND"),
      ]),
    )(
      at("st_memory_fill_slice", [
        "(v : List[Value])",
        "(l : List[Value])",
        word("base"),
        sd_rows,
        "(fp : \{rty})",
        z,
        z,
        word("word(64)"),
      ]),
    ),
  )
  @logic.record(
    "sd_zero_counts",
    @equal.conv_rule(@words.word_reduce_conv, first),
  )
  let i = word("i")
  let d = word("lim")
  let read = "(word_zx(EL(val(\{i}),\{sd_raw})) : Word[32])"
  let _ = lemma(
    "sd_build_width",
    "∀ raw : \{bs}, ∀ lens : \{sd_ns}, ∀ lim : Word[32], ∀ i : Word[32], " +
    "sd_widths(raw,0,lens) && ALL((v : Num) => v <= val(lim),lens) && val(i) < LENGTH(lens) → " +
    "val(\{read}) == EL(val(i),lens) && val(\{read}) <= val(lim) && !word_ugt(\{read},lim)",
    seq([
      rw([
        thm("sd_widths"),
        thm("zbyte"),
        @arith.thm("ADD_CLAUSES"),
        @equal.gsym(@lists.thm("ALL_EL")),
        thm("val_ugt"),
        thm("val_byte_zx"),
      ]),
      gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @logic.have(
        "EL(val(\{i}),\{sd_lens}) <= val(\{d})",
        seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])]),
      ),
      @simp.asm_simp_tac(ths([])),
      @int.asm_arith_tac,
    ]),
  )
}
