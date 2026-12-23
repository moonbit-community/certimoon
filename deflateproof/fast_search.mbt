// Keep the checked candidate and comparison loop under the same exit
// label. Every rejection has k=0. A nonzero k carries exactly the
// witness needed by enc_scan_match, including for overlapping matches.

///|
fn search_regs() -> Array[String] {
  let regs = Array::makei(37,k=>"v\{k}")
  regs[0] = "hp"
  regs[1] = "word(LENGTH(hist))"
  regs[2] = "src"
  regs[3] = "word(LENGTH(xs))"
  regs[9] = "word(i)"
  regs[10] = "word_add(src,word(i))"
  regs[15] = zero
  regs[30] = "heads"
  regs
}

///|
let search_mem = "star(\{fast_spans[0]},star(\{fast_spans[1]},star(arr(val(\{fast_heads}),(updated : \{word_list})),\{frame})))"

///|
let search_req = "\{fast_bounds} && i < \{chunk} && val(heads)+65536 <= 4294967296 && LENGTH(updated) == 16384"

///|
let search_vars : String = fast_span_vars+"∀ heads : Word[32], ∀ i : Num, ∀ rp : \{sassn}, "

///|
let search_cur = "(LENGTH(\{fast_hist})+\{scan_i})"

///|
let search_dist = "(\{search_cur}-(from : Num))"

///|
fn search_exit() -> String {
  let lc = search_regs()
  lc[15] = "word(k)"
  let regs = [12,18,23,26,31,36]
  for j in regs { lc[j] = "t\{j}" }
  let temps = regs.map(j=>"∃ t\{j} : Word[32], ").join("")
  let valid = "3 <= k → (∃ from : Num, from < \{search_cur} && \{search_dist} <= 32768 && "+
    "t36 == word(\{search_dist}) && enc_matched(hist,xs,i,from,k))"
  state_lambda+"vs == NIL && (∃ updated : \{word_list}, ∃ k : Num, \{temps}\{search_req} && "+
    "k <= 258 && i+k <= \{chunk} && (\{valid}) && lc == \{values(lc)} && \{search_mem}(h))"
}

///|
fn search_ready(lc : Array[String],cond : String) -> String {
  state_lambda+"vs == NIL && (∃ updated : \{word_list}, ∃ k : Num, ∃ from : Num, ∃ limit : Num, "+
    "∃ temp : Word[32], ∃ index : Word[32], ∃ addr : Word[32], \{search_req} && "+
    "from < \{search_cur} && \{search_dist} <= 32768 && k < limit && limit <= 258 && i+limit <= \{chunk} && "+
    "enc_matched(hist,xs,i,from,k) && (\{cond}) && lc == \{values(lc)} && \{search_mem}(h))"
}

///|
fn search_compare_regs() -> Array[String] {
  let lc = search_regs()
  lc[12] = "temp"
  lc[15] = "word(k)"
  lc[18] = "index"
  lc[23] = "word(from)"
  lc[26] = "word(limit)"
  lc[31] = "addr"
  lc[36] = "word(\{search_dist})"
  lc
}

///|
fn search_loop() -> Fragment raise {
  let lc = search_compare_regs()
  let args = search_vars+"∀ r : Num, "+fast_regs(lc)
  let exit = search_exit()
  let pre = search_ready(lc,"limit-k == r")
  let dec = search_ready(lc,"limit-k < r")
  let ready = search_ready(lc,"true")
  let w = @words.thm
  let rewrite = [@equal.gsym(w("WORD_ADD")),thm("val_ugt"),thm("wasm_bool_zero"),thm("enc_zx_eq"),
    arith("∀ x : Num, ∀ y : Num, (x > y) == (y < x)")]
  let k = "(k : Num)"
  let prev = "(from : Num)"
  let limit = "(limit : Num)"
  let updated = "(updated : \{word_list})"
  let read = seq([rw(rewrite),val_words_tac(),arw([]),@int.asm_arith_tac])
  let after = seq([both(rewrite),val_words_tac(),both(rewrite)])
  let equal = seq([after,get_fact("enc_matched_next",[fast_hist,xs,scan_i,prev,k],tac=arw([]))])
  let close = (ok : Bool)=>seq([if ok {equal} else {after},
    exs([updated,if ok {"\{k}+1"} else {k}]),arw(rewrite),val_words_tac(),rw(rewrite),arw([]),
    @tactics.repeat_tac(@tactics.conj_tac),@tactics.first(@list.List([
      @int.asm_arith_tac,seq([@tactics.disch_tac,exs([prev]),arw([])]),
    ]))])
  let advance = seq([equal,exs([updated,"\{k}+1",prev,limit]),arw(rewrite),
    val_words_tac(),arw(rewrite),@int.asm_arith_tac])
  let ops = field_ops("local.get 15\nlocal.get 23\ni32.add\nlocal.tee 18",30)
  let body = fragment("fast_search_body",args,"rp",pre,ops,exit,"CONS(\{dec},CONS(\{exit},labs))",
    [read,read,@int.arith_tac,close(false),@int.arith_tac,advance,close(true)],rules=["enc_window_load","enc_src_load"]+store_rules)
  let project = seq([strip(),arw([]),exs(["\{limit}-\{k}"]),@tactics.conj_tac,
    @tactics.first(@list.List([solve(@int.asm_arith_tac),seq([exs([updated,k,prev,limit,"(temp : Word[32])","(index : Word[32])","(addr : Word[32])"]),arw([]),@int.asm_arith_tac])]))])
  body.ranked("fast_search","r","258",ready,project,project)
}

///|
fn search_link(probe : Fragment,pre : String,regs : Array[String]) -> Unit raise {
  let w = @words.thm
  let labels = "CONS(\{search_exit()},labs)"
  let args = search_vars+fast_regs(regs)
  let ready = search_ready(search_compare_regs(),"true")
  let updated = "(updated : \{word_list})"
  let raw = "val((raw : Word[32]))"
  let prev = "(\{raw}-1)"
  let avail = "(\{chunk}-\{scan_i})"
  let limit = "(if \{avail} >= 258 { 258 } else { \{avail} })"
  let checks = [thm("wasm_bool_zero"),thm("val_ule"),thm("val_ugt"),thm("val_uge")]
  let reject = seq([exs([updated,"0"]),arw([thm("enc_empty_stack"),@arith.thm("ADD_CLAUSES")]),calc(),arw([]),@int.asm_arith_tac])
  let ok = seq([both(checks+[@equal.gsym(w("VAL_EQ"))]),val_words_tac(),
    @tactics.mp_tac(at("enc_sub",[raw,"1"])),rw([w("WORD_VAL")]),
    @tactics.thenl(@tactics.ants_tac,@list.List([@int.asm_arith_tac,@tactics.disch_then(t=>both([t]+checks))])),
    val_words_tac(),@tactics.mp_tac(@bool.ispec(tm("(raw : Word[32])"),w("VAL_BOUND"))),
    rw([w("DIMINDEX_32")]),calc(),@tactics.disch_tac,val_words_tac(),
    get_fact("enc_sub",[search_cur,prev]),@tactics.pop_assum(t=>both([t]+checks)),val_words_tac(),
    exs([updated,"0",prev,limit]),arw([thm("enc_matched"),@arith.thm("LT")]),
    val_words_tac(),arw(checks),@class.cond_cases_tac,arw([]),val_words_tac(),@int.asm_arith_tac])
  let guard_ = fragment("fast_search_guard",args,"rp",pre,
    field_ops("local.get 23\ni32.eqz\nbr_if 0",24),ready,labels,
    [@int.arith_tac,reject,@int.arith_tac,reject,@int.arith_tac,reject,ok],rules=store_rules)
  let looped = search_loop()
  let req = "\{fast_bounds} && i < \{chunk} && val(heads)+65536 <= 4294967296 && LENGTH(slots) == 16384"
  let mem = stars(fast_spans+[heads_view(fast_slots)],frame)
  let exact = "st(NIL,\{values(search_regs())},(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{req}) && \{mem}(h))"
  let combined = probe.then_(guard_).then_(looped).entry_as(exact).block0()
  @logic.record("enc_fast_search_checked",@bool.gen_all(combined.safe),kind="theorem")
  @logic.record("enc_fast_search_checked_bound",@bool.gen_all(@bool.disch_all(combined.term)),kind="theorem")
}
