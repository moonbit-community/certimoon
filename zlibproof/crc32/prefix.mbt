// Group an arbitrary dirty prefix into words. No shape or value is
// required of the old bytes, and no table entry is evaluated here.

///|
fn prefix_rules() -> Unit raise {
  let _ = lemma("crc_pack_four",
    "∀ xs : \{bs}, LENGTH(xs) == 4 → serialise_i32(deserialise_i32(xs)) == xs",
    seq([strip(),
      @tactics.mp_tac(at("num_of_bytes_bound",["(xs : \{bs})"])),
      @tactics.mp_tac(at("le_bytes_num_of_bytes",["(xs : \{bs})"])),
      arw([@wasm.thm("serialise_i32"),@wasm.thm("deserialise_i32"),@words.thm("VAL_WORD"),@words.thm("DIMINDEX_32")]),
      calc(),strip(),asimp([@arith.thm("MOD_LT")])]))
  let _ = lemma("crc_pack_dirty",
    "∀ n : Num, ∀ xs : \{bs}, LENGTH(xs) == 4*n → (∃ ys : \{ws}, LENGTH(ys) == n && words_bytes(ys) == xs)",
    @tactics.thenl(@nums.induct_tac,@list.List([
      seq([rw([@arith.thm("MULT_CLAUSES"),@lists.thm("LENGTH_EQ_NIL")]),strip(),
        exs(["(NIL : \{ws})"]),arw([thm("words_bytes"),@lists.thm("LENGTH")])]),
      seq([strip(),
        have("LENGTH(drop(4,(xs : \{bs}))) == 4*(n : Num)",seq([rw([thm("length_drop")]),@int.asm_arith_tac])),
        have("LENGTH(take(4,(xs : \{bs}))) == 4",seq([@tactics.match_mp_tac(thm("length_take")),@int.asm_arith_tac])),
        @tactics.first_assum(t => {
          let ih = @bool.spec(tm("drop(4,(xs : \{bs}))"),t)
          @tactics.first_assum(l => @tactics.strip_assume_tac(@bool.mp(ih,l)))
        }),
        exs(["CONS(deserialise_i32(take(4,(xs : \{bs}))),(ys : \{ws}))"]),
        asimp([@lists.thm("LENGTH"),thm("words_bytes"),thm("crc_pack_four"),thm("bulk_join")])]),
    ])))
  let _ = lemma("crc_dirty_words",
    "∀ buf : \{bs}, 8192 <= LENGTH(buf) → (∃ xs : \{ws}, LENGTH(xs) == 2048 && words_bytes(xs) == take(8192,buf))",
    seq([strip(),@tactics.mp_tac(at("crc_pack_dirty",["2048","take(8192,(buf : \{bs}))"])),
      asimp([thm("length_take")]),calc(),rw([])]))
  def("crc_prefix","crc_prefix((xs : \{ws}),n) == (LENGTH(xs) == 2048 && (∀ i : Num, i < n → EL(i,xs) == crc_entry(i)))")
  let _ = lemma("crc_prefix_start","∀ xs : \{ws}, LENGTH(xs) == 2048 → crc_prefix(xs,0)",
    rw([thm("crc_prefix"),arith("∀ i : Num, !(i < 0)")]))
  let _ = lemma("crc_prefix_step",
    "∀ xs : \{ws}, ∀ n : Num, crc_prefix(xs,n) && n < 2048 → crc_prefix(list_update(xs,n,crc_entry(n)),n+1)",
    seq([rw([thm("crc_prefix"),thm("length_list_update")]),strip(),arw([]),strip(),
      @class.asm_cases_tac(tm("(i : Num) == (n : Num)")),
      asimp([thm("el_list_update"),thm("el_list_update_other")]),
      @tactics.first_x_assum(@tactics.match_mp_tac),@int.asm_arith_tac]))
  let _ = lemma("crc_prefix_done",
    "∀ xs : \{ws}, crc_prefix(xs,2048) → xs == crc_slices",
    seq([rw([thm("crc_prefix")]),strip(),@simp.pure_once_rewrite_tac(ths([@lists.thm("LIST_EQ")])),
      arw([thm("crc_slices_length")]),strip(),asimp([thm("crc_slices_el")])]))
  let _ = lemma("crc_prefix_row",
    "∀ xs : \{ws}, ∀ i : Num, crc_prefix(xs,i+256) && i < 1792 → word_xor(word_jushr(EL(i,xs),word(8)),EL(val(word_and(EL(i,xs),word(255))),xs)) == crc_entry(i+256)",
    seq([rw([thm("crc_prefix")]),strip(),
      have("(i : Num) < i+256",@int.arith_tac),
      have("val(word_and(crc_entry((i : Num)),word(255))) < i+256",
        seq([@tactics.mp_tac(at("val_and255",["crc_entry((i : Num))"])),@int.arith_tac])),
      asimp([thm("crc_row_next")])]))
}
