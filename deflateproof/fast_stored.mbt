// The stored arm shares the header append with the fixed arm. The first
// store emits the low byte of the old carry and BFINAL. A second byte
// is needed precisely when the three header bits cross a byte boundary.

///|
fn stored_arm() -> Unit raise {
  let l = @lists.thm
  let w = @words.thm
  let lc = Array::makei(37,i=>"v\{i}")
  lc[2] = "src"
  lc[3] = "word(LENGTH(xs))"
  lc[10] = "word_add(dst,word(\{pos}))"
  lc[11] = "word(r+3)"
  lc[14] = "word(x)"
  lc[8] = "work"
  lc[16] = "word(fast_stored_size(r,\{chunk}))"
  lc[23] = "word(LENGTH(\{fast_ts}))"
  lc[24] = zero
  let vars = dirty.map(m=>"∀ \{m} : Word[32], ").join("")+"∀ work : Word[32], ∀ ts : \{token_list}, ∀ src : Word[32], ∀ xs : \{bs}, ∀ r : Num, ∀ x : Num, ∀ dst : Word[32], ∀ buf : \{bs}, ∀ prefix : \{bs}, ∀ rp : \{sassn}, "+fast_regs(lc)
  let spill = "(5 < r)"
  let off = "(if \{spill} { 1 } else { 0 })"
  let ptr = "\{pos}+\{off}"
  let size = "fast_stored_size(r,\{chunk})"
  let req = "r < 8 && x < 256 && \{dest_bounds} && \{pos}+\{size} <= \{cap} && "+
    "0 < \{chunk} && \{chunk} <= 32768 && val(src)+\{chunk} <= 4294967296"
  let data = (p : String)=>[output(p),"pts(val(\{src}),\{xs})"]
  let mem = (p : String)=>stars(data(p)+controls(dirty),frame)
  let heap_pre = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{req}) && \{mem(prefix_bytes)}(h)"
  let pre = join_state(lc,req,mem(prefix_bytes))
  let exact = "st(NIL,\{values(lc)},\{heap_pre})"
  let first = "APPEND(\{prefix_bytes},[(word((x : Num)) : Word[8])])"
  let padded = "(if \{spill} { APPEND(\{first},[word(0)]) } else { \{first} })"
  lc[10] = "word_add(dst,word(\{ptr}))"
  let cut = join_state(lc,req,mem(padded))
  let wire = "APPEND(\{padded},APPEND(store_le16(\{chunk}),APPEND(store_le16(65535-\{chunk}),\{xs})))"
  lc[14] = zero
  let post = join_state(lc,"LENGTH(\{wire}) == \{pos}+\{size}",stars(controls(dirty)+data(wire),frame)).replace_all(old="vs == NIL",new="vs == \{values([zero])}")
  let size_rw = [thm("fast_stored_size"),l("LENGTH_APPEND"),l("LENGTH"),thm("enc_le16_length")]
  let gate = seq([both([thm("val_ugt"),thm("wasm_bool_zero"),thm("fast_stored_size")]),val_words_tac(),
    both([arith("∀ r : Num, (r+3 > 8) == (5 < r)")])])
  let add = [@equal.gsym(w("WORD_ADD_ASSOC")),@equal.gsym(w("WORD_ADD"))]
  let put = seq([both([thm("fast_stored_size")]),get_fact("enc_dest",[dst,pos]),arw([]),@int.asm_arith_tac])
  let more = seq([gate,arw([]),get_fact("enc_dest",[dst,"\{pos}+1"]),
    arw(add+size_rw),@int.asm_arith_tac])
  let aligned = seq([gate,take_star(),arw(add+[w("word_zx"),@arith.thm("ADD_CLAUSES")]),val_words_tac(),rw([])])
  let setup = seq([both([thm("fast_stored_size")]),get_fact("enc_dest",[dst,ptr]),
    get_fact("enc_sub",["65535",chunk]),arw([]),val_words_tac()])
  let lengths = seq([@class.asm_cases_tac(tm("5 < (r : Num)")),both(size_rw),arw(size_rw),@int.asm_arith_tac])
  let put_half = seq([setup,lengths])
  let copy = seq([setup,get_fact("enc_dest",["word_add(\{dst},word(\{ptr}))","5"]),arw([]),lengths])
  let done = seq([get_fact("enc_sub",["65535",chunk]),take_star(),arw([@equal.gsym(l("APPEND_ASSOC"))]),
    val_words_tac(),@tactics.disch_tac,rw(star_rules()),@tactics.rule_assum_tac(@simp.rewrite_rule(ths(star_rules()))),lengths])
  let arm = fast_arm()
  let i = arm.length()-28
  let parts = @basics.strip_comb(arm[i]).1.to_array()
  let block = @basics.list_mk_icomb("Block",@list.List([parts[0],parts[2]]))
  let body = fragment("fast_stored",vars,"rp",pre,[block],post,"labs",
    [put,more,aligned,aligned,put_half,put_half,copy,done],rules=["enc_put16"]+store_rules,afters=[cut])
  @logic.record("enc_fast_stored_bound",@bool.gen_all(@bool.disch_all(body.term)),kind="theorem")
  let framed = body.entry_as(exact)
  let select = stored_if(framed,parts)
  lc[11] = zero
  let ws = ["word_add(m0,word(\{chunk}))","word_add(m1,word(\{size}))",zero,zero,"word(LENGTH(\{fast_ts}))",zero]
  let final_ = join_state(lc,"LENGTH(\{wire}) == \{pos}+\{size}",stars(controls(ws)+data(wire),frame)).replace_all(
    old="vs == NIL",new="vs == \{values(["word(\{size})"])}")
  let write = fragment("fast_stored_commit",vars,"rp",post,arm[i+1:arm.length()-1].to_owned(),final_,"labs",
    [seq([take_star(),both([@equal.gsym(l("APPEND_ASSOC")),l("APPEND")]+star_rules()),arw([])])])
  let combined = select.then_(write)
  @logic.record("enc_fast_fallback",@bool.gen_all(combined.safe),kind="theorem")
  @logic.record("enc_fast_fallback_bound",@bool.gen_all(@bool.disch_all(combined.term)),kind="theorem")
}

///|
/// Specialize the extracted conditional at the selected stored type.
/// The unreachable fixed arm contains nested loops, so a structural
/// step count of the whole conditional would not suffice.
fn stored_if(body : Fragment, parts : Array[@kernel.Term]) -> Fragment raise {
  let a = @basics.strip_comb(@kernel.concl(body.safe)).1.to_array()
  let stack = @basics.strip_comb(a[5]).1.to_array()
  let test_ = stack+[tm(as_word(zero))]+parts
  let reduce = @simp.rewrite_rule(ths([@lists.thm("APPEND"),@arith.thm("MAX")]))
  let cond = @bool.ispecl(@list.List(a[:5].to_owned()+test_+[a[7],a[8]]),thm("sl_if_st_g"))
  let safe = @bool.mp(reduce(cond),reduce(body.safe))
  let inner = @kernel.rand(@kernel.concl(@logic.step_bound(parts[2])))
  let rule = @bool.ispecl(@list.List(a[1:4].to_owned()+test_+[tm("0"),inner]),thm("sl_term_if"))
  let bound = @equal.conv_rule(@calc_num.num_reduce_conv,reduce(rule))
  let term = @bool.mp(bound,reduce(body.term))
  {safe,term}
}
