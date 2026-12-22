// The tape cursor, including the extra pass for a distance, is bounded
// by twice the token count plus the final EOB.

///|
fn feed_tape() -> Unit raise {
  let l = @lists.thm
  let w = @words.thm
  let vars = "∀ k : Num, ∀ front : \{word_list}, ∀ ws : \{word_list}, ∀ prev : Word[32], ∀ tail : \{fast_fields_ty}, "
  let ws = feed_words
  let front = feed_head
  let tail = feed_tail
  let prev = feed_prev
  let j = "LENGTH(\{front})"
  let p = "(value : Word[32])"
  let k = "(k : Num)"
  let next = (word : String)=>"APPEND(\{front},CONS(\{word},\{ws}))"
  let start = (steps : String,word : String,fs : String)=>"enc_feed(\{steps},\{next(word)},\{j},false,\{prev},\{fs})"
  let pre = (word : String)=>"enc_feed(\{k},\{next(word)},\{j}+1,false,\{word},\{tail})"
  let _ = lemma("enc_feed_read","∀ front : \{word_list}, ∀ ws : \{word_list}, ∀ value : Word[32], "+
    "LENGTH(front) <= LENGTH(\{next(p)}) && LENGTH(front)+1 <= LENGTH(\{next(p)}) && "+
    "!(LENGTH(front) == LENGTH(\{next(p)})) && EL(LENGTH(front),\{next(p)}) == value",
    seq([rw([l("LENGTH_APPEND"),l("LENGTH"),l("EL_APPEND"),arith("∀ i : Num, !(i < i) && i-i == 0"),l("EL"),l("HD")]),@int.arith_tac]))
  let b = "(b : Word[8])"
  let lit = "enc_token_word(EmitByte(\{b}))"
  let target = (u : String)=>"APPEND(token_fields(\{u}),\{tail})"
  let _ = lemma("enc_feed_literal",vars+"∀ b : Word[8], \{pre(lit)} → "+
    start("SUC(k)",lit,target("EmitByte(\{b})")),
    seq([strip(),@tactics.assume_tac(at("val_byte_bound",[b])),
      rw([thm("enc_feed"),thm("enc_feed_read"),thm("token_fields"),l("APPEND")]),
      exs(["val(\{b})","0","0","0",tail]),get_fact("enc_plain_slice",["val(\{b})",tail]),
      have("!(val(\{b}) > 256)",@int.asm_arith_tac),
      both([thm("enc_plain_pack"),thm("enc_token_word"),w("word_zx")]),arw([]),calc(),arw([]),@int.asm_arith_tac]))
  let size = "LENGTH(\{xs})"
  let d = "(d : Num)"
  let li = "fixed_length_index(\{size})"
  let di = "fixed_distance_index(\{d})"
  let sc = "\{li}+257"
  let ll = "\{size}-FST(length_formula(\{li}))"
  let dd = "\{d}-FST(distance_formula(\{di}))"
  let right = "CONS((5,fixed_dist(\{di})),CONS((SND(distance_formula(\{di})),\{dd}),\{tail}))"
  let tok = "EmitMatch(\{xs},\{d})"
  let code = "enc_token_word(\{tok})"
  let args = [sc,ll,di,dd]
  let _ = lemma("enc_feed_match",vars+"∀ xs : \{bs}, ∀ d : Num, "+
    "3 <= LENGTH(xs) && LENGTH(xs) <= 258 && 1 <= d && d <= 32768 && \{pre(code)} → "+
    start("SUC(SUC(k))",code,target(tok)),
    seq([strip(),get_fact("enc_match_slices",[size,d,tail],tac=arw([])),get_fact("fixed_length_index_range",[size]),
      rw([thm("enc_feed"),thm("enc_feed_read"),thm("token_fields"),l("APPEND")]),
      exs(args+[right]),both([thm("enc_token_word"),arith("∀ j : Num, 257+j == j+257")]),arw([]),
      @tactics.thenl(@tactics.conj_tac,@list.List([
        seq([get_fact("length_formula_correct",[li]),get_fact("distance_formula_correct",[di]),
          @tactics.pop_assum(p=>@tactics.pop_assum(q=>both([p,q,@pair.thm("FST"),@pair.thm("SND")]))),arw([]),
          asimp([thm("length_formula_correct"),thm("distance_formula_correct"),@pair.thm("FST"),@pair.thm("SND")])]),
        seq([exs(args+[tail]),arw([])]),
      ]))]))
  prim("enc_pass","enc_pass(EmitByte(b),(k : Num)) == SUC(k) && enc_pass(EmitMatch(xs,d),k) == SUC(SUC(k))",on="fixedToken")
  prim("enc_passes","enc_passes((NIL : \{token_list})) == SUC(0) && enc_passes(CONS(u,ts)) == enc_pass(u,enc_passes(ts))",on="list")
  let u = "(h : FixedToken)"
  let _ = lemma("enc_passes_bound","∀ ts : \{token_list}, enc_passes(ts) <= 2*LENGTH(ts)+1",
    seq([@lists.list_induct_tac,rw([thm("enc_passes"),l("LENGTH")]),@tactics.try_tac(@int.arith_tac),
      @tactics.struct_cases_tac(@bool.spec(tm(u),@ind_types.cases("fixedToken"))),rw([thm("enc_pass")]),@int.asm_arith_tac]))
  let pre1 = "APPEND(\{front},[enc_token_word(\{u})])"
  let _ = lemma("enc_feed_tokens","∀ ts : \{token_list}, ∀ seed : \{bs}, ∀ prior : \{bs}, ∀ front : \{word_list}, ∀ prev : Word[32], "+
    "tokens_ok(ts,seed,prior) → enc_feed(enc_passes(ts),APPEND(front,MAP(enc_token_word,ts)),LENGTH(front),false,prev,APPEND(token_stream(ts),\{feed_end}))",
    @tactics.thenl(@lists.list_induct_tac,@list.List([
      rw(["enc_passes","tokens_ok","token_stream","enc_feed_end"].map(thm)+[l("MAP"),l("APPEND"),l("APPEND_NIL")]),
      seq([gen(),rw([thm("tokens_ok"),thm("token_stream"),thm("enc_passes"),l("MAP")]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
        @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.ispecl(@list.List([fast_seed_bytes,"token_push(\{u},\{fast_prior})",pre1,"enc_token_word(\{u})"].map(tm)),t))),
        arw([@equal.gsym(l("APPEND_ASSOC")),l("LENGTH_APPEND"),l("LENGTH"),l("APPEND"),arith("SUC(0) == 1")]),
        @tactics.undisch_tac(tm("token_ok(\{u},\{fast_seed_bytes},\{fast_prior})")),
        @tactics.struct_cases_tac(@bool.spec(tm(u),@ind_types.cases("fixedToken"))),strip(),
        both([thm("enc_pass"),thm("token_ok"),thm("match_span")]),@logic.split_conjs(),
        @tactics.first(@list.List([solve(seq([@tactics.match_mp_tac(thm("enc_feed_literal")),arw([])])),
          seq([@tactics.match_mp_tac(thm("enc_feed_match")),arw([])])]))]),
    ])),kind="theorem")
}
