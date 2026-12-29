// T[k,j] is j after k+1 zero bytes. The packed table is in the exact
// order in which its initializer writes i32s, including the upper rows.

///|
let ws : String = "List[Word[32]]"

///|
fn algebra() -> Unit raise {
  def("crc32_public", "crc32_public((c : Word[32]),(xs : \{bs})) == word_not(crc_upd(word_not(c),xs))")
  let _ = lemma(
    "crc32_public_append",
    "∀ c : Word[32], ∀ xs : \{bs}, ∀ ys : \{bs}, crc32_public(crc32_public(c,xs),ys) == crc32_public(c,APPEND(xs,ys))",
    rw([thm("crc32_public"), thm("crc_upd_append"), @words.thm("WORD_NOT_NOT")]),
    kind="theorem",
  )
  let _ = lemma(
    "crc32_public_zero",
    "∀ xs : \{bs}, crc32_public(word(0),xs) == crc32(xs)",
    rw([thm("crc32_public"),thm("crc32")]),
  )
  def("crc_table_word","crc_table_word(k,j) == crc_bits(8*(k+1),(word(j) : Word[32]))")
  def("crc_entry","crc_entry(i) == crc_table_word(DIV(i,256),MOD(i,256))")
  def("crc_slices","crc_slices == list_of_seq(crc_entry,2048)")
  def("crc_table_ok","crc_table_ok((xs : \{bs})) == (xs == words_bytes(crc_slices))",
    doc="Eight consecutive rows of 256 little-endian words, exactly 8192 bytes.")
  let _ = lemma("crc_slices_length","LENGTH(crc_slices) == 2048",
    rw([thm("crc_slices"),@lists.thm("LENGTH_LIST_OF_SEQ")]))
  let _ = lemma("crc_table_size","LENGTH(words_bytes(crc_slices)) == 8192",
    seq([rw([thm("length_words_bytes"),thm("crc_slices_length")]),calc()]))
  let _ = lemma("crc_slices_el",
    "∀ i : Num, i < 2048 → EL(i,crc_slices) == crc_entry(i)",
    seq([strip(),asimp([thm("crc_slices"),@lists.thm("EL_LIST_OF_SEQ")])]))
  let div_rules = [@arith.thm("DIV_MULT_ADD"),@arith.thm("MOD_MULT_ADD"),
    @arith.thm("DIV_LT"),@arith.thm("MOD_LT"),@arith.thm("ADD_CLAUSES"),arith("!(256 == 0)")]
  let _ = lemma("crc_row0",
    "∀ j : Num, j < 256 → crc_entry(j) == crc_bits(8,word(j))",
    seq([strip(),asimp([thm("crc_entry"),thm("crc_table_word")]+div_rules),calc()]))
  let _ = lemma("crc_slices_at",
    "∀ k : Num, ∀ j : Word[32], k < 8 && val(j) < 256 → EL(val(j)+256*k,crc_slices) == crc_bits(8*(k+1),j)",
    seq([strip(),have("val((j : Word[32]))+256*(k : Num) < 2048",@int.asm_arith_tac),
      asimp([thm("crc_slices_el"), thm("crc_entry"),thm("crc_table_word"),@words.thm("WORD_VAL")]+div_rules)]))
  let _ = lemma("crc_slices_first_four",
    "∀ k : Num, ∀ j : Word[32], k < 4 && val(j) < 256 → EL(val(j)+256*k,crc_slices) == EL(val(j)+256*k,crc_tables)",
    seq([strip(),have("(k : Num) < 8",@int.asm_arith_tac),asimp([thm("crc_slices_at"),thm("crc_tables_el")])]))
  let _ = lemma("crc_shift_byte",
    "∀ c : Word[32], crc_bits(8,c) == word_xor(word_jushr(c,word(8)),crc_bits(8,word_and(c,word(255))))",
    seq([
      gen(),
      @tactics.conv_tac(@equal.land_conv(@equal.rand_conv(@simp.rewr_conv(at("word_byte_split",["(c : Word[32])"]))))),
      rw([thm("crc_bits_xor"),thm("crc_bits_shl8_8"),@words.thm("word_jushr"),
        @words.thm("DIMINDEX_32"),@words.thm("VAL_WORD")]),
      calc(),@tactics.match_accept_tac(@words.thm("WORD_XOR_SYM")),
    ]))
  let advance = (x : String) => "word_xor(word_jushr(\{x},word(8)),crc_table_word(0,val(word_and(\{x},word(255)))))"
  let _ = lemma("crc_table_recurrence",
    "∀ k : Num, ∀ j : Num, crc_table_word(k+1,j) == \{advance("crc_table_word(k,j)")}",
    seq([gen(),rw([thm("crc_table_word"),@words.thm("WORD_VAL"),
      arith("∀ k : Num, 8*(k+1+1) == 8*(k+1)+8"),thm("crc_bits_add")]),
      calc(),@tactics.match_accept_tac(thm("crc_shift_byte"))]),kind="theorem")
  let _ = lemma("crc_row_next",
    "∀ i : Num, crc_entry(i+256) == word_xor(word_jushr(crc_entry(i),word(8)),crc_entry(val(word_and(crc_entry(i),word(255)))))",
    seq([
      gen(),asimp([thm("crc_row0"),thm("val_and255"),@words.thm("WORD_VAL")]),
      have("DIV((i : Num)+256,256) == DIV(i,256)+1 && MOD(i+256,256) == MOD(i,256)",
        seq([@tactics.subst1_tac(arith("(i : Num)+256 == i+256*1")),
          asimp(div_rules+[@arith.thm("ADD_SYM")])])),
      arw([thm("crc_entry"),thm("crc_table_word"),
        arith("∀ k : Num, 8*(k+1+1) == 8*(k+1)+8"),thm("crc_bits_add")]),
      @tactics.match_accept_tac(thm("crc_shift_byte")),
    ]))
  let _ = lemma("crc_machine_bit",
    "∀ x : Word[32], word_xor(word_mul(word_and(x,word(1)),word(3988292384)),word_jushr(x,word(1))) == crc_bit(x)",
    seq([gen(),rw([thm("crc_bit"),@words.thm("WORD_AND_1"),@words.thm("word_jushr"),
      @words.thm("DIMINDEX_32"),@words.thm("VAL_WORD")]),calc(),@class.cond_cases_tac,
      arw([@equal.gsym(@words.thm("WORD_MUL")),@arith.thm("MULT_CLAUSES"),@words.thm("WORD_XOR_0")]),
      @tactics.match_accept_tac(@words.thm("WORD_XOR_SYM"))]))
  let mut steps = "x"
  let mut eight = "0"
  for _ in 0..<8 {
    steps = "crc_bit(\{steps})"
    eight = "SUC(\{eight})"
  }
  let _ = lemma("crc_eight_bits","∀ x : Word[32], \{steps} == crc_bits(8,x)",
    seq([gen(),@tactics.subst1_tac(arith("8 == \{eight}")),rw([thm("crc_bits")])]))
  prove_eight()
}

///|
fn xor4(x : String, k : Int) -> String {
  let terms = [0,8,16,24].mapi((i,s) => {
    let j = if s == 0 { x } else { "word_jushr(\{x},word(\{s}))" }
    let j = if s == 24 { j } else { "word_and(\{j},word(255))" }
    "crc_bits(\{8*(k+1-i)},\{j})"
  })
  "word_xor(word_xor(\{terms[0]},\{terms[1]}),word_xor(\{terms[2]},\{terms[3]}))"
}

///|
fn prove_eight() -> Unit raise {
  let _ = lemma("crc_bits64_tables",
    "∀ x : Word[32], crc_bits(64,x) == \{xor4("x",7)}",
    seq([gen(),
      @tactics.conv_tac(@equal.land_conv(@simp.rewr_conv(@equal.conv_rule(@calc_num.num_reduce_conv,at("crc_bits_add",["32","32","(x : Word[32])"]))))),
      @tactics.conv_tac(@equal.land_conv(@equal.rand_conv(@simp.rewr_conv(thm("crc_bits32_tables"))))),
      rw([thm("crc_bits_xor"),@equal.gsym(thm("crc_bits_add")),@words.thm("WORD_XOR_ASSOC")]),calc()]))
  let vars = "∀ c : Word[32], ∀ a : Word[32], ∀ b : Word[32], "
  let pair = "crc_bits(32,word_xor(crc_bits(32,word_xor(c,a)),b))"
  let _ = lemma("crc_eight_linear",
    vars + "\{pair} == word_xor(crc_bits(64,word_xor(c,a)),crc_bits(32,b))",
    seq([gen(),@tactics.conv_tac(@equal.land_conv(@simp.rewr_conv(thm("crc_bits_xor")))),
      rw([@equal.gsym(thm("crc_bits_add"))]),calc()]))
  let _ = lemma("crc_eight_tables",
    vars + "\{pair} == word_xor(\{xor4("word_xor(c,a)",7)},\{xor4("b",3)})",
    seq([gen(),@tactics.conv_tac(@equal.land_conv(@simp.rewr_conv(thm("crc_eight_linear")))),@tactics.conv_tac(@equal.land_conv(@equal.land_conv(@simp.rewr_conv(thm("crc_bits64_tables"))))),@tactics.conv_tac(@equal.land_conv(@equal.rand_conv(@simp.rewr_conv(thm("crc_bits32_tables"))))),rw([@words.thm("WORD_XOR_ASSOC")])]),
    kind="theorem")
}
