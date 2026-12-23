// The first comparison at the current best length only rejects candidates.
// This loop always compares from byte zero, including for overlapping copies.

///|
fn chain_extend() -> Fragment raise {
  let k = "(k : Num)"
  let limit = "(limit : Num)"
  let lc = chain_registers()
  lc[9] = "word_add(src,word(i))"
  lc[7] = "temp"
  lc[8] = "index"
  lc[13] = "word(k)"
  lc[12] = "word(from)"
  lc[15] = "word(limit)"
  let args = fast_span_vars+"∀ i : Num, ∀ from : Num, ∀ limit : Num, ∀ r : Num, ∀ rp : \{sassn}, "+fast_regs(lc)
  let mem = stars(fast_spans,frame)
  let req = "\{fast_bounds} && from < \{search_cur} && 1 <= limit && limit <= 258 && i+limit <= \{chunk}"
  let matched = "enc_matched(hist,xs,i,from,k)"
  let state = (extra : String)=>state_lambda+
    "vs == NIL && (∃ k : Num, ∃ temp : Word[32], ∃ index : Word[32], \{req} && \{matched} && (\{extra}) && lc == \{values(lc)} && \{mem}(h))"
  let pre = state("k < limit && limit-k == r")
  let dec = state("k < limit && limit-k < r")
  let exit = state("k <= limit")
  let rules = [@equal.gsym(@words.thm("WORD_ADD")),thm("val_ult"),thm("wasm_bool_zero"),thm("enc_zx_eq")]
  let addr = seq([rw(rules),val_words_tac(),arw([]),@int.asm_arith_tac])
  let next = (ok : Bool)=>seq([both(rules),val_words_tac(),both(rules)]+(if ok {[
    get_fact("enc_matched_next",[fast_hist,xs,scan_i,"(from : Num)",k],tac=arw([@arith.thm("ADD_SYM")])),
  ]} else {[]})+[
    exs([if ok {"\{k}+1"} else {k}]),arw(rules),val_words_tac(),rw(rules),arw([]),@int.asm_arith_tac,
  ])
  let probes = chain_probes()
  let (_,code,_) = split_loop(@basics.strip_comb(probes[probes.length()-6]).1.to_array()[1])
  let ops = @basics.dest_list(code).to_array()
  let body = fragment("chain_extend_body",args,"rp",pre,ops,exit,"CONS(\{dec},labs)",
    [addr,addr,@int.arith_tac,next(true),next(true),next(false)],rules=["enc_window_load","enc_src_load"]+store_rules)
  let project = seq([strip(),arw([]),exs(["\{limit}-\{k}"]),@tactics.conj_tac,
    @tactics.first(@list.List([solve(@int.asm_arith_tac),seq([exs([k,"(temp : Word[32])","(index : Word[32])"]),arw([]),@int.asm_arith_tac])]))])
  let looped = body.ranked("chain_extend","r","258",state("k < limit"),project,project)
  std_record_bound("chain_extend",looped)
  looped
}
