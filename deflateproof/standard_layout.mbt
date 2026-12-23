// The chain table belongs to the outside heap in this encoder. The third
// private array starts after it. Only the six control cells are owned in
// the first 64 bytes, even on a successful call.

///|
let std_scratch = "(scratch : \{word_list})"

///|
let std_scratch0 = "(scratch0 : \{word_list})"

///|
let std_tree_ptr = "word_add(\{wp},word(327744))"

///|
fn std_private(tape : String,heads : String,scratch : String) -> Array[String] {
  fast_private(tape,heads)+["arr(val(\{std_tree_ptr}),\{scratch})"]
}

///|
fn std_regions(p : String,ws : Array[String],tape : String,heads : String,scratch : String) -> String {
  let args = image_args+[p]+ws.map(as_word)+[tape,heads,scratch]
  "enc_std_regions(\{args.join(",")})"
}

///|
fn standard_layout(vars : String,joined : String,pending : String,rules : Array[@kernel.Thm]) -> Unit raise {
  let region_ = std_regions(prefix_bytes,dirty,workspace_tape,fast_slots,std_scratch)
  let fast = (image_args+[prefix_bytes]+dirty.map(as_word)+[workspace_tape,fast_slots]).join(",")
  let start = "val(\{wp})"
  let args = "∀ tape : \{word_list}, ∀ slots : \{word_list}, ∀ scratch : \{word_list}, "
  let size = "LENGTH(tape) == 32768 && LENGTH(slots) == 16384 && LENGTH(scratch) == 8192"
  let bounds = "360512 <= \{nw} && \{start}+\{nw} <= 4294967296"
  def("enc_std_regions","\{region_} == CONS((\{start}+327744,words_bytes(scratch)),enc_fast_regions(\{fast}))",
    doc="Standard owns the six control words, token tape, hash heads and tree scratch. The gap, reserved links and suffix remain in the same outside heap.")
  let _ = lemma("enc_std_extent",args+"∀ work : Word[32], ∀ nw : Num, \{size} && \{bounds} → "+
    "val(\{block_tape_ptr}) == \{start}+64 && val(\{block_heads_ptr}) == \{start}+131136 && "+
    "val(\{std_tree_ptr}) == \{start}+327744 && val(\{std_tree_ptr})+LENGTH(words_bytes(scratch)) == \{start}+360512 && "+
    "val(\{std_tree_ptr})+32768 <= 4294967296",
    seq([strip(),get_fact("enc_dest",[wp,"64"]),get_fact("enc_dest",[wp,"131136"]),get_fact("enc_dest",[wp,"327744"]),
      arw([thm("length_words_bytes")]),@int.asm_arith_tac]))
  let own = stars(std_private(workspace_tape,fast_slots,std_scratch),pending)
  let _ = lemma("enc_std_layout",args+vars+"\{size} && \{bounds} → "+
    "region_image(\{region_},(outside : \{heap}),(m : \{mem_type})) == \{own}(heap_of(m))",
    seq([gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      get_fact("enc_std_extent",[workspace_tape,fast_slots,std_scratch,wp,nw],tac=use_hypotheses()),
      have("!(\{short_work})",@int.asm_arith_tac),
      @class.asm_cases_tac(tm(joined)),arw([thm("enc_std_regions"),thm("enc_fast_regions"),thm("arr")]+rules)]),kind="theorem")
}
