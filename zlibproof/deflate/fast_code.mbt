// The price and token in locals 17 and 19 must come from the same
// length and distance. The match arm returns its price on the stack.

///|
fn fast_code() -> Unit raise {
  let w = @words.thm
  let n = "(n : Num)"
  let d = "(d : Num)"
  let word = (x : String)=>"(word(\{x}) : Word[32])"
  for (kind,base,high,j,c) in [("length",3,257,2,29),("distance",1,32768,1,30)] {
    let x = "(\{n}-\{base})"
    let i = "fixed_\{kind}_index(\{n})"
    let f = "\{kind}_formula(\{i})"
    let k = "SND(\{f})"
    let r = "\{n}-FST(\{f})"
    let z = "word_clz(word_or(\{word(x)},word(\{1<<j})))"
    let wk = word(k)
    let mask = "word_sub(word_jshl(\{word("1")},\{wk}),word(1))"
    let _ = lemma("enc_\{kind}_uint","∀ n : Num, \{base} <= n && n <= \{high} → "+
      "word_sub(\{word(c.to_string())},word(\{z})) == \{wk} && "+
      "word_add(word_jshl(\{wk},word(\{j})),word_jushr(\{word(x)},\{wk})) == \{word(i)} && "+
      "word_and(\{word(x)},\{mask}) == \{word(r)}",
      seq([gen(),@tactics.disch_tac,get_fact("enc_\{kind}_group",[n],tac=arw([])),
        @tactics.match_mp_tac(thm("enc_group_words")),calc(),arw([]),@int.asm_arith_tac]))
  }
  let li = "fixed_length_index(\{n})"
  let di = "fixed_distance_index(\{d})"
  let lk = "SND(length_formula(\{li}))"
  let dk = "SND(distance_formula(\{di}))"
  let lx = "(\{n}-FST(length_formula(\{li})))"
  let dx = "(\{d}-FST(distance_formula(\{di})))"
  let sym = "(\{li}+257)"
  let price = "\{lk}+\{dk}+(fixed_width(\{sym})+5)"
  let lc = Array::makei(37,i=>"v\{i}")
  lc[15] = word(n)
  lc[36] = word(d)
  let vars = "∀ n : Num, ∀ d : Num, ∀ rp : \{sassn}, "+fast_regs(lc)
  let req = "3 <= n && n <= 258 && 1 <= d && d <= 32768"
  let pre = join_state(lc,req,frame)
  lc[12] = word("\{n}-3")
  lc[13] = word(sym)
  lc[27] = word("\{d}-1")
  lc[28] = word(lk)
  let mask = "word_sub(word_jshl(\{word("1")},\{word(lk)}),word(1))"
  let cut = join_state(lc,"\{req} && word_and(\{lc[12]},\{mask}) == \{word(lx)}",frame)
  lc[12] = word(lx)
  lc[13] = word(sym)
  lc[19] = "enc_pack_token(\{sym},\{lx},\{di},\{dx})"
  lc[27] = word(dx)
  lc[28] = word(lk)
  lc[32] = word(dk)
  let total = "word_add(v17,word(\{price}))"
  let post = join_state(lc,"true",frame).replace_all(old="vs == NIL",new="vs == \{values([total])}")
  let litprice = lemma("enc_len_price","∀ i : Num, i < 29 → word_add(wasm_bool(word_uge(\{word("i+257")},word(280))),word(12)) == word(fixed_width(i+257)+5)",
    seq([strip(),rw([thm("val_uge"),thm("fixed_width"),@wasm.thm("wasm_bool")]),val_words_tac(),
      @tactics.repeat_tac(@class.cond_cases_tac),rw([@equal.gsym(w("WORD_ADD"))]),calc(),rw([]),@int.asm_arith_tac]))
  let (longest,regular,pack) = match_code_cases(litprice)
  let run = fragment("fast_match_code",vars,"rp",pre,
    field_ops("local.get 36\ni32.const 1\ni32.sub\nlocal.set 27",83),post,"labs",[longest,regular,pack],afters=[cut])
  @logic.record("enc_fast_match_code_bound",@bool.gen_all(@bool.disch_all(run.term)),kind="lemma")
}

///|
fn match_code_cases(litprice : @kernel.Thm) -> (@tactics.Tactic,@tactics.Tactic,@tactics.Tactic) raise {
  let w = @words.thm
  let n = "(n : Num)"
  let d = "(d : Num)"
  let li = "fixed_length_index(\{n})"
  let eq = @equal.gsym(w("VAL_EQ"))
  let add = @equal.gsym(w("WORD_ADD"))
  let setup = seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([eq]))),val_words_tac(),
    get_fact("enc_sub",[n,"3"]),get_fact("enc_sub",[d,"1"])])
  let regular = seq([setup,get_fact("enc_length_uint",[n]),arw([add]),arw([add])])
  let longest = seq([setup,have("(n : Num) == 258",@int.asm_arith_tac),@tactics.pop_assum(t=>@tactics.subst_all_tac(t)),arw([]),rw([thm("fixed_length_index"),thm("length_formula")]),calc(),
    rw([@pair.thm("FST"),@pair.thm("SND")]),calc(),@tactics.conv_tac(@words.word_reduce_conv),calc(),arw([])])
  let pack = seq([get_fact("enc_distance_uint",[d],tac=arw([])),
    get_fact("fixed_length_index_range",[n],tac=arw([])),
    @tactics.mp_tac(@bool.ispec(tm(li),litprice)),arw([]),@tactics.disch_tac,arw([add]),
    rw([thm("enc_pack_token"),w("word_jshl"),w("DIMINDEX_32"),w("VAL_WORD")]),calc(),arw([add])])
  (longest,regular,pack)
}
