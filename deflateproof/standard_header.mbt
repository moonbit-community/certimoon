// The constants are packed into five unaligned stores. Their serialization
// must be exactly the permutation read by cl_lengths, with one padding byte.

///|
fn std_cl_order() -> Unit raise {
  let l = @lists.thm
  let w = @words.thm
  let words = order_constants.map(n=>"word(\{n})")
  let _ = lemma("enc_cl_permutation","words_bytes(\{hol_list(words)}) == MAP((x : Num) => (word(x) : Word[8]),APPEND(cl_order,[0]))",
    seq([rw([thm("words_bytes"),thm("enc_serial"),thm("cl_order"),w("VAL_WORD"),w("DIMINDEX_32"),l("APPEND"),l("MAP")]),
      calc(),@tactics.conv_tac(@words.word_reduce_conv),rw([])]))
  let mem = (ws : Array[String])=>stars(ws.mapi((i,v)=>cell("base",16+4*i,v)),frame)
  let lc = ["base","v1"]
  let old = dirty[:5].to_owned()
  let vars = (old+["base"]).map(x=>"∀ \{x} : Word[32], ").join("")+"∀ rp : \{sassn}, "+fast_regs(lc)
  let before = join_state(lc,"true",mem(old))
  let after = join_state(lc,"true",mem(words))
  let stores = std_ops("cl_order_size")[:15].to_owned()
  let proof = fragment("std_cl_order",vars,"rp",before,stores,after,"labs",[seq([take_star(),rw(star_rules())])])
  std_record_bound("std_cl_order",proof)
}

///|
fn std_header_counts() -> Unit raise {
  let w = @words.thm
  let fields = ["nl","nd","nc"]
  let sizes = [257,1,4]
  let nums = fields.mapi((i,v)=>"((\{v} : Num)-\{sizes[i]})")
  let ws = nums.map(n=>"(word(\{n}) : Word[32])")
  let pack = (v : Array[String])=>"word_or(word_or(word_shl(\{v[0]},8),word(14)),word_or(word_shl(\{v[1]},13),word_shl(\{v[2]},18)))"
  let plain = (v : Array[String])=>"word_add(word(14),word_shl(word_add(\{v[0]},word_shl(word_add(\{v[1]},word_shl(\{v[2]},5)),5)),8))"
  let sample = Array::makei(3,i=>"(x\{i} : Word[32])")
  let masked = sample.map(x=>"word_and(\{x},word(31))")
  let test_ = @words.bitblast_rule(tm("\{pack(masked)} == \{plain(masked)}"))
  let cert = @kernel.inst_rule(@list.List(ws.mapi((i,x)=>(tm(x),tm(sample[i])))),test_)
  let masks = ws.map(x=>@equal.conv_rule(@calc_num.num_reduce_conv,
    @bool.ispecl(@list.List([tm(x),tm("5")]),@bool.conjunct1(w("WORD_AND_MASK_WORD")))))
  let bound = "257 <= nl && nl <= 286 && 1 <= nd && nd <= 30 && 4 <= nc && nc <= 19"
  let fact = nums.map(n=>"\{n} < 32").join(" && ")
  let vars = fields.map(s=>"∀ \{s} : Num, ").join("")
  let packed = "word(14+256*((nl-257)+32*((nd-1)+32*(nc-4))))"
  let _ = lemma("enc_header_packed",vars+bound+" → \{pack(ws)} == \{packed}",
    seq([strip(),have(fact,@int.asm_arith_tac),@logic.split_conjs(),@tactics.mp_tac(cert),
      rw(masks),val_words_tac(),asimp([@arith.thm("MOD_LT")]),
      rw([w("WORD_SHL_WORD"),@equal.gsym(w("WORD_ADD"))]),calc(),rw([])]))
  let lc = ["base","word(nl)","word(nd)","word(nc)","v4","v5","v6"]
  let args = vars+"∀ base : Word[32], ∀ old : Word[32], ∀ rp : \{sassn}, "+fast_regs(lc)
  let state = (v : String)=>join_state(lc,bound,stars([cell("base",4608,v)],frame))
  let vc = seq(fields.mapi((i,v)=>get_fact("enc_sub",["(\{v} : Num)",sizes[i].to_string()]))+
    [get_fact("enc_header_packed",fields.map(v=>"(\{v} : Num)")),take_star(),
      arw([w("word_jshl"),w("VAL_WORD"),w("DIMINDEX_32")]+star_rules()),calc(),arw([])])
  let ops = std_ops("prepare_header")
  let proof = fragment("std_header_counts",args,"rp",state("old"),ops[4:25].to_owned(),state(packed),"labs",[vc])
  std_record_bound("std_header_counts",proof)
}
