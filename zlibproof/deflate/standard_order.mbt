// The CL proposal scans a byte permutation and uses the selected byte as
// a word index. Even an arbitrary byte addresses at most word 959 of the
// tree workspace. The proof needs no property of the proposed lengths.

///|
let order_base = "(base : Word[32])"
///|
fn order_mem(s : String) -> String {
  "star(arr(val(\{order_base}),\{s}),\{frame})"
}
///|
fn order_access() -> Unit raise {
  let args = ["(v : List[Value])","(l : List[Value])",order_base]
  let locals = ["(al : Num)","(off : Num)"]
  let p = "(fp : \{rty})"
  let read = at("st_load_byte_offset",args+["words_bytes(\{fast_slots})",p,"(j : Word[32])"]+locals)
  let write = at("st_arr_store_offset",args+[fast_slots,p,as_word(zero)]+locals+[as_word("x")])
  let bytes = @simp.pure_rewrite_rule(ths([@equal.gsym(thm("arr")),thm("length_words_bytes")]))(read)
  let words = @simp.rewrite_rule(ths([@words.thm("WORD_ADD_0"),@words.thm("VAL_WORD_0"),@arith.thm("ADD_CLAUSES")]))(
    @equal.conv_rule(@words.word_reduce_conv,write))
  @logic.record("enc_order_byte",@bool.gen_all(bytes))
  @logic.record("enc_scratch_store",@bool.gen_all(words))
  let _ = lemma("enc_scratch_saved","∀ slots : \{word_list}, ∀ n : Num, ∀ x : Word[32], "+
    "0 < n → HD(list_update(slots,n,x)) == HD(slots)",
    seq([@lists.list_induct_tac,@nums.induct_tac,rw([@wasm.thm("list_update"),@lists.thm("HD"),arith("!(0 < 0)")])]))
  let _ = lemma("enc_byte_index","∀ b : Word[8], val((word_zx(b) : Word[32])) < 256",
    seq([gen(),asimp([@words.thm("VAL_WORD_ZX"),@words.thm("DIMINDEX_8"),@words.thm("DIMINDEX_32"),arith("8 <= 32")]),
      @tactics.mp_tac(at("val_byte_bound",["(b : Word[8])"])),@int.arith_tac]))
}
///|
let order_constants : Array[Int] = [1184016,101254920,67831050,34407180,983310]
///|
fn order_written() -> String {
  let mut out = std_scratch0
  for j,v in order_constants { out="list_update(\{out},\{j+4},word(\{v}))" }
  out
}
///|
fn order_permutation() -> Unit raise {
  let l = @lists.thm
  let i = "(i : Num)"
  let code = hol_list(order_constants.map(n=>"word(\{n})"))
  let head = ["a0","a1","a2","a3"]
  let vs = head.map(a=>"∀ \{a} : Word[32], ").join("")
  let block = "APPEND(\{hol_list(head)},APPEND(\{code},\{freq_end}))"
  def("enc_cl_ordered","enc_cl_ordered(\{freq_front}) == (∀ i : Num, i < 19 → "+
    "EL(i+16,words_bytes(frontws)) == (word(EL(i,cl_order)) : Word[8]))")
  let sizes = [l("LENGTH"),l("LENGTH_MAP"),l("LENGTH_APPEND"),thm("length_words_bytes"),thm("rfc_table_sizes")]
  let perm = lemma("enc_cl_bytes",vs+"∀ endws : \{word_list}, enc_cl_ordered(\{block})",
    seq([rw([thm("enc_cl_ordered")]),strip(),
      rw([thm("words_bytes_append"),thm("enc_cl_permutation"),l("EL_APPEND")]+sizes),calc(),
      arw([arith("∀ i : Num, !(i+16 < 16) && i+16-16 == i")]),have("\{i} < 20",@int.asm_arith_tac),
      asimp([l("MAP_APPEND"),l("EL_MAP"),l("EL_APPEND")]+sizes),calc(),arw([])]))
  let peel : @tactics.Tactic = g=>{
    let cond = @basics.dest_imp(g.1).0
    let mut tail = @kernel.rand(@kernel.rand(@kernel.rator(cond)))
    while @logic.head_name(tail) == "CONS" { tail = @kernel.rand(tail) }
    @tactics.struct_cases_tac(@bool.ispec(tail,l("list_CASES")))(g)
  }
  let empty = solve(seq([rw([l("LENGTH")]),calc(),rw([])]))
  let digits = Array::makei(8,j=>arith("\{j+1} == SUC(\{j})"))
  let match_ = @simp.rewrite_rule(ths([l("APPEND")]))(perm)
  let _ = lemma("enc_order_written","∀ scratch0 : \{word_list}, LENGTH(scratch0) == 8192 → enc_cl_ordered(\{order_written()})",
    seq([gen()]+Array::make(9,seq([peel,@tactics.try_tac(empty)]))+[
      @tactics.disch_tac,rw([@wasm.thm("list_update")]+digits),rw([match_])]))
}
