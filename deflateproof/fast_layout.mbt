// The scratch interval has its own ownership. In particular neither
// the 40-byte control gap nor a longer workspace suffix is writable.

///|
let workspace_tape = "(tape : \{word_list})"

///|
fn scratch_layout(
  vars : String,
  joined : String,
  pending : String,
  rules : Array[@kernel.Thm],
) -> Unit raise {
  let m = "(m : \{mem_type})"
  let name = "enc_fast_regions(\{(image_args+[prefix_bytes]+dirty.map(as_word)+[workspace_tape,fast_slots]).join(",")})"
  let tp = "word_add(\{wp},word(64))"
  let hp = "word_add(\{wp},word(131136))"
  let start = "val(\{wp})"
  let args = "∀ tape : \{word_list}, ∀ slots : \{word_list}, "
  let size = "LENGTH(tape) == 32768 && LENGTH(slots) == 16384"
  let bounds = "196672 <= \{nw} && \{start}+\{nw} <= 4294967296"
  def("enc_fast_regions","\{name} == CONS((\{start}+64,words_bytes(tape)),"+
    "CONS((\{start}+131136,words_bytes(slots)),\{regions(prefix_bytes,dirty)}))",
    doc="The tape and hash heads occupy exactly work[64..196672). The caller's other workspace bytes stay in the same outside heap.")
  let _ = lemma("enc_scratch_extent",args+"∀ work : Word[32], ∀ nw : Num, \{size} && \{bounds} → "+
    "val(\{tp}) == \{start}+64 && val(\{hp}) == \{start}+131136 && "+
    "val(\{tp})+LENGTH(words_bytes(tape)) == val(\{hp}) && "+
    "val(\{hp})+LENGTH(words_bytes(slots)) == \{start}+196672 && val(\{hp})+65536 <= 4294967296",
    seq([strip(),get_fact("enc_dest",[wp,"64"]),get_fact("enc_dest",[wp,"131136"]),
      arw([thm("length_words_bytes")]),@int.asm_arith_tac]))
  let own = stars(["arr(val(\{tp}),\{workspace_tape})","arr(val(\{hp}),\{fast_slots})"],pending)
  let _ = lemma("enc_fast_layout",args+vars+"\{size} && \{bounds} → "+
    "region_image(\{name},(outside : \{heap}),\{m}) == \{own}(heap_of(m))",
    seq([gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      get_fact("enc_scratch_extent",[workspace_tape,fast_slots,wp,nw],tac=use_hypotheses()),
      have("!(\{short_work})",@int.asm_arith_tac),
      @class.asm_cases_tac(tm(joined)),arw([thm("enc_fast_regions"),thm("arr")]+rules)]),kind="theorem")
}
