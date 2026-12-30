///|
/// The cursor i counts bytes consumed relative to off. In particular
/// off + i can point one byte past the last address when the slice ends.
fn cursor_rules() -> Unit raise {
  let nil = lemma("crc_empty_slice","∀ k : Num, take(k,(NIL : \{bs})) == NIL && drop(k,(NIL : \{bs})) == NIL",
    seq([@nums.induct_tac,rw([@wasm.thm("take"),@wasm.thm("drop")])]))
  let list_rules = [nil,@wasm.thm("take"),@wasm.thm("drop"),@lists.thm("APPEND"),@arith.thm("ADD_CLAUSES")]
  let _ = lemma("crc_take_more",
    "∀ xs : \{bs}, ∀ i : Num, ∀ k : Num, take(i+k,xs) == APPEND(take(i,xs),take(k,drop(i,xs)))",
    seq([@lists.list_induct_tac,@nums.induct_tac,arw(list_rules)]))
  let _ = lemma("crc_drop_more",
    "∀ xs : \{bs}, ∀ i : Num, ∀ k : Num, drop(k,drop(i,xs)) == drop(i+k,xs)",
    seq([@lists.list_induct_tac,@nums.induct_tac,arw(list_rules)]))
  let _ = lemma("crc_take_one",
    "∀ xs : \{bs}, ∀ i : Num, i < LENGTH(xs) → take(1,drop(i,xs)) == [EL(i,xs)]",
    seq([strip(),@simp.pure_once_rewrite_tac(ths([@lists.thm("LIST_EQ")])),
      have("(i : Num)+1 <= LENGTH((xs : \{bs}))",@int.asm_arith_tac),
      asimp([thm("bulk_slice_length"),@lists.thm("LENGTH")]),calc(),rw([]),strip(),
      have("(n : Num) == 0",@int.asm_arith_tac),@logic.subst_only("n"),
      have("1 <= LENGTH(drop((i : Num),(xs : \{bs})))",seq([rw([thm("length_drop")]),@int.asm_arith_tac])),
      asimp([thm("el_take"),thm("el_drop"),@arith.thm("ADD_CLAUSES"),arith("0 < 1")]),rw([@lists.thm("EL"),@lists.thm("HD")])]))
  def("crc_cursor","crc_cursor((c : Word[32]),(input : \{bs}),p,i) == crc_upd(word_not(c),take(i,drop(p,input)))")
  let vars = "∀ c : Word[32], ∀ input : \{bs}, ∀ p : Num, ∀ i : Num, "
  let _ = lemma("crc_cursor_start",
    "∀ c : Word[32], ∀ input : \{bs}, ∀ p : Num, crc_cursor(c,input,p,0) == word_not(c)",
    rw([thm("crc_cursor"),@wasm.thm("take"),thm("crc_upd")]))
  let _ = lemma("crc_cursor_one",
    vars+"p+i < LENGTH(input) → crc_cursor(c,input,p,i+1) == crc_byte(crc_cursor(c,input,p,i),EL(p+i,input))",
    seq([strip(),asimp([thm("crc_cursor"),thm("crc_take_more"),thm("crc_drop_more"),
      thm("crc_take_one"),thm("crc_upd_append"),thm("crc_upd")])]))
  let four = lemma("crc_cursor_four",
    vars+"p+i+4 <= LENGTH(input) → crc_cursor(c,input,p,i+4) == crc_bits(32,word_xor(crc_cursor(c,input,p,i),deserialise_i32(take(4,drop(p+i,input)))))",
    seq([strip(),rw([thm("crc_cursor"),thm("crc_take_more"),thm("crc_drop_more"),thm("crc_upd_append")]),
      @tactics.mp_tac(at("crc_upd_word",["take(4,drop((p : Num)+(i : Num),(input : \{bs})))",
        "crc_upd(word_not((c : Word[32])),take((i : Num),drop((p : Num),(input : \{bs}))))"])),
      asimp([thm("bulk_slice_length"),@wasm.thm("deserialise_i32")]),calc(),rw([])]))
  let x = "word_xor(crc_cursor(c,input,p,i),deserialise_i32(take(4,drop(p+i,input))))"
  let y = "deserialise_i32(take(4,drop(p+i+4,input)))"
  let _ = lemma("crc_cursor_eight",
    vars+"p+i+8 <= LENGTH(input) → crc_cursor(c,input,p,i+8) == word_xor(\{xor4(x,7)},\{xor4(y,3)})",
    seq([strip(),have("(p : Num)+(i : Num)+4 <= LENGTH((input : \{bs}))",@int.asm_arith_tac),
      have("(p : Num)+((i : Num)+4)+4 <= LENGTH((input : \{bs}))",@int.asm_arith_tac),
      @tactics.subst1_tac(arith("(i : Num)+8 == i+4+4")),
      asimp([four]),rw([@arith.thm("ADD_ASSOC"),thm("crc_eight_tables")])]))
  let s0 = "crc_cursor(c,input,p,i+1024)"
  let s1 = "crc_upd(word(0),take(1024,drop(p+i+1024,input)))"
  let s2 = "crc_upd(word(0),take(1024,drop(p+i+2048,input)))"
  let s3 = "crc_upd(word(0),take(1024,drop(p+i+3072,input)))"
  let _ = lemma("crc_combine_4way",
    vars + "p+i+4096 <= LENGTH(input) → crc_cursor(c,input,p,i+4096) == word_xor(crc_bits(8192,word_xor(crc_bits(8192,word_xor(crc_bits(8192,\{s0}),\{s1})),\{s2})),\{s3})",
    seq([strip(),
      have("((p : Num)+(i : Num)+1024)+1024 <= LENGTH((input : \{bs})) && (p+i+2048)+1024 <= LENGTH(input) && (p+i+3072)+1024 <= LENGTH(input)", @int.asm_arith_tac),
      have("LENGTH(take(1024,drop((p : Num)+(i : Num)+1024,(input : \{bs})))) == 1024 && LENGTH(take(1024,drop(p+i+2048,input))) == 1024 && LENGTH(take(1024,drop(p+i+3072,input))) == 1024",
        asimp([thm("bulk_slice_length")])),
      @tactics.subst1_tac(arith("(i : Num)+4096 == ((i+1024)+1024+1024)+1024")),
      rw([thm("crc_cursor"),thm("crc_take_more"),thm("crc_drop_more"),thm("crc_upd_append"),@arith.thm("ADD_ASSOC"),
        arith("∀ a : Num, a + 1024 + 1024 == a + 2048"),
        arith("∀ a : Num, a + 2048 + 1024 == a + 3072")]),
      @tactics.conv_tac(@equal.land_conv(@simp.rewr_conv(thm("crc_upd_split")))),
      @tactics.conv_tac(@equal.land_conv(@equal.land_conv(@equal.rand_conv(@simp.rewr_conv(thm("crc_upd_split")))))),
      @tactics.conv_tac(@equal.land_conv(@equal.land_conv(@equal.rand_conv(@equal.land_conv(@equal.rand_conv(@simp.rewr_conv(thm("crc_upd_split")))))))),
      asimp([]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]), kind="theorem")
}

///|
/// Resolve only byte indices generated by the kernel. Keeping these as
/// symbolic equalities avoids unrolling list_of_seq during execution.
fn lookup_rules() -> Unit raise {
  for high in [false,true] {
    let j = if high { "word_jushr((x : Word[32]),word(24))" } else { "word_and((x : Word[32]),word(255))" }
    let bound = thm(if high { "val_ushr24" } else { "val_and255" })
    let name = if high { "high" } else { "low" }
    let _ = lemma("crc_index_" + name,
      "∀ x : Word[32], ∀ base : Num, base+256 <= 2048 → val(\{j})+base < 2048",
      seq([strip(),@tactics.mp_tac(@bool.spec(tm("(x : Word[32])"),bound)),@int.asm_arith_tac]))
    for k in 0..<8 {
      if (k % 4 == 0) != high && !(k == 0 && !high) {
        continue
      }
      let _ = lemma("crc_lookup_\{name}\{k}",
        "∀ x : Word[32], EL(val(\{j})+\{256*k},crc_slices) == crc_bits(\{8*(k+1)},\{j})",
        seq([gen(),@tactics.mp_tac(at("crc_slices_at",[k.to_string(),j])),calc(),rw([bound])]))
    }
  }
  let _ = lemma("crc_word_decrement",
    "∀ n : Num, ∀ i : Num, ∀ k : Num, i+k <= n → word_sub((word(n-i) : Word[32]),word(k)) == word(n-(i+k))",
    seq([strip(),@tactics.subst1_tac(arith("∀ n : Num, ∀ i : Num, ∀ k : Num, i+k <= n → n-i == n-(i+k)+k") |> @bool.spec_all |> @bool.undisch),
      rw([thm("word_sub_add")])]))
}
