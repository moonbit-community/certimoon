// Safety of the run proposal. The two copies and the subsequent reads
// are word-aligned. Only the run count and the region bounds matter.

///|
fn rle_array_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let split = [@wasm.thm("take"),@wasm.thm("drop"),thm("words_bytes"),thm("enc_serial"),l("APPEND"),
    a("MULT_CLAUSES"),arith("∀ n : Num, 4+n == SUC(SUC(SUC(SUC(n))))")]
  let _ = lemma("enc_word_slices","∀ n : Num, ∀ slots : \{word_list}, "+
    "take(4*n,words_bytes(slots)) == words_bytes(take(n,slots)) && drop(4*n,words_bytes(slots)) == words_bytes(drop(n,slots))",
    seq([@nums.induct_tac,@lists.list_induct_tac,arw(split)]))
  let _ = lemma("enc_take_hd","∀ n : Num, ∀ slots : \{word_list}, ∀ more : \{word_list}, "+
    "0 < n && n <= LENGTH(slots) → HD(APPEND(take(n,slots),more)) == HD(slots)",
    seq([@nums.induct_tac,@lists.list_induct_tac,rw([@wasm.thm("take"),l("HD"),l("LENGTH"),l("APPEND"),
      arith("!(0 < 0)"),arith("∀ n : Num, !(SUC(n) <= 0)")])]))
  let dst = "(j : Num)"
  let src = "(k : Num)"
  let n = "(n : Num)"
  let shifted = "enc_word_copy(\{fast_slots},\{dst},\{src},\{n})"
  def("enc_word_copy",shifted+" == APPEND(take(j,slots),APPEND(take(n,drop(k,take(j,slots))),drop(n,drop(j,slots))))")
  let space = "0 < n && k+n <= j && j+n <= LENGTH(slots)"
  let _ = lemma("enc_word_copy_size","∀ slots : \{word_list}, ∀ j : Num, ∀ k : Num, ∀ n : Num, "+space+" → "+
    "LENGTH(\{shifted}) == LENGTH(slots) && HD(\{shifted}) == HD(slots)",
    seq([strip(),have("0 < \{dst} && j <= LENGTH(\{fast_slots}) && \{n} <= j-\{src}",@int.asm_arith_tac),@logic.split_conjs(),
      asimp([thm("enc_word_copy"),l("LENGTH_APPEND"),thm("enc_take_hd"),thm("length_take"),thm("length_drop")]),@int.asm_arith_tac]))
  let args = ["(v : List[Value])","(l : List[Value])",order_base,"words_bytes(\{fast_slots})","(fp : \{rty})"]
  let op = at("st_memory_copy_within",args+[dst,src,n].map(i=>as_word("word(4*\{i})")))
  let regs = ["word_add(base,word(4*j))","word_add(base,word(4*k))","word(4*n)"]
  let _ = lemma("enc_word_move","∀ v : List[Value], ∀ l : List[Value], ∀ base : Word[32], ∀ slots : \{word_list}, "+
    "∀ fp : \{rty}, ∀ j : Num, ∀ k : Num, ∀ n : Num, val(base)+32768 <= 4294967296 && LENGTH(slots) == 8192 && "+space+" → "+
    "sl_triple(st(APPEND(v,\{values(regs)}),l,\{region(order_mem(fast_slots))}),[Memory_copy],st(v,l,\{region(order_mem(shifted))}))",
    seq([strip(),@tactics.mp_tac(op),val_words_tac(),arw([thm("length_words_bytes"),thm("arr"),thm("enc_word_copy"),
      thm("words_bytes_append"),thm("enc_word_slices"),@class.thm("ETA_AX")]),calc(),
      @tactics.thenl(@tactics.ants_tac,@list.List([@int.asm_arith_tac,rw([])]))]))
}
///|
let rle_bounds = "val(\{order_base})+32768 <= 4294967296 && LENGTH(\{fast_slots}) == 8192"
///|
let rle_ptr = "word_add(\{order_base},word(6656+4*(i : Num)))"
///|
fn rle_moves() -> Unit raise {
  let w = @words.thm
  let vars = "∀ v : List[Value], ∀ l : List[Value], ∀ base : Word[32], ∀ slots : \{word_list}, ∀ fp : \{rty}, "
  let args = ["(v : List[Value])","(l : List[Value])",order_base,fast_slots,"(fp : \{rty})"]
  let i = "(i : Num)"
  let j = "(j : Num)"
  let pre = region(order_mem(fast_slots))
  for first in [true,false] {
    let addr = if first {"word_add(base,word(6656))"} else {"word_add(word_add(base,word(6656)),word_jshl(word(i),word(2)))"}
    let off = if first {"384"} else {"672"}
    let n = if first {i} else {j}
    let dst = if first {"1664"} else {"(1664+\{i})"}
    let reg = [addr,"word_add(base,word(\{if first {1536} else {2688}}))","word_jshl(word(\{n}),word(2))"]
    let hyp = " && 257 <= i && i <= 286"+(if first {""} else {" && 1 <= j && j <= 30"})
    let post = region(order_mem("enc_word_copy(\{fast_slots},\{dst},\{off},\{n})"))
    let use_ = at("enc_word_move",args+[dst,off,n])
    let _ = lemma(if first {"enc_run_literals"} else {"enc_run_distances"},vars+"∀ i : Num, "+(if first {""} else {"∀ j : Num, "})+
      rle_bounds+hyp+" → sl_triple(st(APPEND(v,\{values(reg)}),l,\{pre}),[Memory_copy],st(v,l,\{post}))",
      seq([strip(),@tactics.mp_tac(use_),@tactics.thenl(@tactics.ants_tac,@list.List([@int.asm_arith_tac,
        seq([asimp([thm("enc_shl"),arith("2 < 32"),@equal.gsym(w("WORD_ADD_ASSOC")),@equal.gsym(w("WORD_ADD")),
          arith("∀ n : Num, 4*(1664+n) == 6656+4*n")]),calc(),rw([])])]))]))
  }
  for first in [true,false] {
    let idx = if first {"1664+\{i}"} else {"1664+(\{i}+\{j})"}
    let ptr = if first {rle_ptr} else {"word_add(\{rle_ptr},word_jshl(word(j),word(2)))"}
    let post = values(["EL(\{idx},slots)"])
    let use_ = at("st_arr_load_offset",args+[as_word("word(\{idx})"),"0","0"])
    let _ = lemma(if first {"enc_run_read"} else {"enc_run_lookahead"},vars+"∀ i : Num, "+(if first {""} else {"∀ j : Num, "})+
      rle_bounds+" && "+(if first {"i"} else {"i+j"})+" < 316 → sl_triple(st(APPEND(v,\{values([ptr])}),l,\{pre}),"+
      "[Load(T_i32,NONE,0,0)],st(APPEND(v,\{post}),l,\{pre}))",
      seq([strip(),@tactics.mp_tac(use_),val_words_tac(),arw([@class.thm("ETA_AX"),@arith.thm("ADD_CLAUSES")]),calc(),
        asimp([thm("enc_shl"),arith("2 < 32"),@equal.gsym(w("WORD_ADD_ASSOC")),@equal.gsym(w("WORD_ADD")),
          arith("∀ n : Num, 4*(1664+n) == 6656+4*n"),arith("∀ n : Num, ∀ k : Num, 6656+4*(n+k) == 6656+4*n+4*k")]),calc(),
        rw([@arith.thm("ADD_CLAUSES"),arith("∀ n : Num, 4*(1664+n) == 6656+4*n"),arith("∀ n : Num, ∀ k : Num, 6656+4*(n+k) == 6656+4*n+4*k")]),
        @tactics.thenl(@tactics.ants_tac,@list.List([@int.asm_arith_tac,rw([])]))]))
  }
}
