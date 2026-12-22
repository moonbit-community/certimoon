///|
fn fast_regs(lc : Array[String]) -> String {
  lc.filter(s=>s.has_prefix("v")).map(s=>"∀ \{s} : Word[32], ").join("")+
    "∀ labs : List[\{sassn}], ∀ fp : \{rty}, "
}

///|
fn fast_preflight() -> Unit raise {
  let lc = Array::makei(37,i=>"v\{i}")
  lc[5] = "word(avail)"
  lc[16] = "word(needed)"
  let args = "∀ avail : Num, ∀ needed : Num, "+fast_regs(lc)
  let pre = "avail < 4294967296 && needed < 4294967296"
  let before = join_state(lc,pre,frame)
  let after = join_state(lc,"needed <= avail",frame)
  let failed = join_state(lc,"avail < needed",frame).replace_all(old="vs == NIL",new="vs == \{values([full])}")
  let check = seq([both([thm("wasm_bool_zero"),thm("val_ult")]),val_words_tac(),arw([]),@int.asm_arith_tac])
  let guard_ = fragment("fast_preflight",args,failed,before,
    field_ops("local.get 5\nlocal.get 16\ni32.lt_u",7),after,"labs",[seq([return_value(),check]),check])
  @logic.record("enc_fast_preflight_bound",@bool.gen_all(@bool.disch_all(guard_.term)),kind="lemma")
}

///|
fn fast_price() -> Unit raise {
  let w = @words.thm
  let a = @arith.thm
  let vars = "∀ n : Num, ∀ r : Num, ∀ b : Num, ∀ last : Bool, "
  let lc = Array::makei(37,i=>"v\{i}")
  lc[3] = "word(n)"
  lc[7] = "wasm_bool(last)"
  lc[11] = "word(r)"
  lc[17] = "word(b)"
  let pre = "n <= 32768 && r < 8 && b <= 1048586"
  let before = join_state(lc,pre,frame)
  let args = vars+"∀ rp : \{sassn}, "+fast_regs(lc)
  lc[16] = "word(FST(fast_cost(last,r,n,b)))"
  lc[17] = "word(r+b)"
  lc[24] = "wasm_bool(fast_use_fixed(r,n,b))"
  let after = join_state(lc,pre,frame)
  let _ = lemma("enc_choose_bool","∀ a : Bool, ∀ b : Bool, word_and(wasm_bool(a),wasm_bool(b)) == wasm_bool(a && b)",
    seq([gen(),@class.bool_cases_tac(tm("(a : Bool)")),@class.bool_cases_tac(tm("(b : Bool)")),
      rw([@wasm.thm("wasm_bool")]),@tactics.conv_tac(@words.word_reduce_conv),rw([])]))
  let _ = lemma("enc_shift_3","∀ n : Num, n < 4294967296 → word_jushr((word(n) : Word[32]),word(3)) == word(DIV(n,8))",
    seq([strip(),rw([w("word_jushr"),w("word_ushr"),w("DIMINDEX_32")]),val_words_tac(),calc(),rw([])]))
  let _ = lemma("enc_scale_8","∀ n : Num, word_jshl((word(n) : Word[32]),word(3)) == word(8*n)",
    seq([gen(),asimp([thm("enc_shl"),arith("3 < 32")]),calc(),rw([])]))
  let normalize = [@equal.gsym(w("WORD_ADD")),@equal.gsym(w("WORD_MUL")),thm("enc_scale_8"),
    thm("enc_choose_bool"),thm("wasm_bool_zero"),thm("val_ult"),thm("val_ugt"),arith("∀ r : Num, (r > 5) == (5 < r)")]
  let shr = [thm("enc_shift_3"),a("MULT_CLAUSES"),a("ADD_CLAUSES"),@pair.thm("FST")]
  let bool_add = lemma("enc_bool_add","∀ n : Num, ∀ b : Bool, word_add((word(n) : Word[32]),wasm_bool(b)) == word(n+(if b { 1 } else { 0 }))",
    seq([gen(),@class.bool_cases_tac(tm("(b : Bool)")),rw([@wasm.thm("wasm_bool"),w("WORD_ADD")])]))
  let vc = seq([both(normalize+[bool_add]),val_words_tac(),
    both(normalize+[bool_add]),val_words_tac(),both(normalize),@logic.split_conjs(),
    arw([thm("fast_cost"),thm("fast_use_fixed"),thm("fast_stored_size")]+shr),
    @class.asm_cases_tac(tm("(last : Bool)")),arw([@wasm.thm("wasm_bool")]+normalize+shr),
    have("(r : Num)+(b : Num)+7 < 4294967296 && r+b < 4294967296",@int.asm_arith_tac),
    @logic.split_conjs(),asimp(shr)])
  let choose = fragment("fast_price",args,"rp",before,
    field_ops("local.get 17\nlocal.get 3\ni32.const 5",35),after,"labs",[vc,vc])
  @logic.record("enc_fast_price_bound",@bool.gen_all(@bool.disch_all(choose.term)),kind="lemma")
  priced_link(vc)
}
