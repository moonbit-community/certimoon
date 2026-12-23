// The i32 stores address the next unused word. The suffix remains
// arbitrary, including when a later capacity check rejects the block.

///|
let fast_pool = "(pool : \{word_list})"

///|
let fast_tp = "(tp : Word[32])"

///|
fn tape_mem(ts : String, pool : String) -> String {
  "arr(val(\{fast_tp}),APPEND(MAP(enc_token_word,\{ts}),\{pool}))"
}

///|
fn tape_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let e = "APPEND(MAP(enc_token_word,\{fast_ts}),\{fast_pool})"
  let j = "LENGTH(\{fast_ts})"
  let _ = lemma("enc_tape_push","∀ ws : \{word_list}, ∀ pool : \{word_list}, ∀ x : Word[32], "+
    "!(LENGTH(pool) == 0) → list_update(APPEND(ws,pool),LENGTH(ws),x) == APPEND(ws,CONS(x,TL(pool))) && "+
    "LENGTH(TL(pool))+1 == LENGTH(pool)",
    seq([strip(),get_fact("nonempty_cons",[fast_pool],tac=arw([])),
      arw([thm("list_update_split"),l("TL"),l("LENGTH"),a("ADD1")])]))
  let _ = lemma("enc_tape_snoc","∀ ts : \{token_list}, ∀ pool : \{word_list}, ∀ u : FixedToken, "+
    "!(LENGTH(pool) == 0) → list_update(\{e},\{j},enc_token_word(u)) == "+
    "APPEND(MAP(enc_token_word,APPEND(ts,[u])),TL(pool)) && LENGTH(TL(pool))+1 == LENGTH(pool)",
    seq([gen(),@tactics.disch_tac,@tactics.mp_tac(at("enc_tape_push",["MAP(enc_token_word,\{fast_ts})",fast_pool,"enc_token_word(\{fast_u})"])),
      arw([l("LENGTH_MAP"),l("MAP_APPEND"),@equal.gsym(l("APPEND_ASSOC")),l("APPEND"),l("MAP")])]))
  let _ = lemma("enc_tape_el","∀ ts : \{token_list}, ∀ pool : \{word_list}, ∀ i : Num, "+
    "i < LENGTH(ts) → EL(i,\{e}) == enc_token_word(EL(i,ts))",
    seq([strip(),arw([l("EL_APPEND"),l("LENGTH_MAP")]),asimp([l("EL_MAP")])]))
  let lc = Array::makei(37,k=>"v\{k}")
  let next = "APPEND(\{fast_ts},[\{fast_u}])"
  let qty = "LENGTH(\{fast_pool})"
  let req = "\{scan} && (i < \{chunk} && \{chunk} <= 32768 && 0 < n) && "+
    "enc_scan(hist,xs,i+n,\{next}) && \{j}+\{qty} == 32768 && val(tp)+131072 <= 4294967296"
  lc[9] = "word(i)"
  lc[15] = "word(n)"
  lc[17] = "word(enc_price(ts))"
  lc[19] = "enc_token_word(u)"
  lc[20] = "word(LENGTH(ts))"
  lc[33] = "tp"
  let args = scan_vars+"∀ u : FixedToken, ∀ n : Num, ∀ tp : Word[32], ∀ pool : \{word_list}, ∀ rp : \{sassn}, "+fast_regs(lc)
  let mem = (ts : String,p : String)=>stars([tape_mem(ts,p)],frame)
  let pre = join_state(lc,req,mem(fast_ts,fast_pool)).replace_all(old="vs == NIL",
    new="vs == \{values(["word_add(word(enc_price(ts)),word(enc_token_cost(u)))"])}")
  lc[9] = "word(i+n)"
  lc[17] = "word(enc_price(\{next}))"
  lc[20] = "word(LENGTH(\{next}))"
  let post = join_state(lc,"enc_scan(hist,xs,i+n,\{next}) && LENGTH(\{next})+LENGTH(TL(pool)) == 32768 && "+
    "\{chunk}-(i+n) < \{chunk}-i",mem(next,"TL(\{fast_pool})"))
  let open_ = seq([get_fact("enc_scan_size",scan_args,tac=arw([])),have("!(\{qty} == 0)",@int.asm_arith_tac)])
  let write = seq([open_,rw([l("LENGTH_APPEND"),l("LENGTH_MAP")]),val_words_tac(),calc(),@int.asm_arith_tac])
  let close = seq([open_,get_fact("enc_tape_snoc",[fast_ts,fast_pool,fast_u],tac=arw([])),take_star(),
    arw([thm("enc_price_snoc"),@equal.gsym(@words.thm("WORD_ADD")),l("LENGTH_APPEND"),l("LENGTH"),a("ADD1")]),
    val_words_tac(),calc(),arw([a("ADD_CLAUSES")]),@tactics.disch_tac,arw([]),@int.asm_arith_tac])
  let ops = field_ops("local.set 17\nlocal.get 33\nlocal.get 20",16)
  let push = fragment("fast_token_store",args,"rp",pre,ops,post,"labs",[write,close])
  @logic.record("enc_fast_token_store_bound",@bool.gen_all(@bool.disch_all(push.term)),kind="lemma")
}
