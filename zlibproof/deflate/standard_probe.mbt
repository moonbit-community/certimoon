// A successful candidate is certified by its compared bytes. No theorem
// about chain ordering, bucket contents or optimality is needed.

///|
let chain_best = "enc_chain_match(\{fast_hist},\{xs},\{scan_i},(n : Num),(delta : Word[32]))"

///|
let chain_n = "(n : Num)"

///|
let chain_d = "(delta : Word[32])"

///|
let chain_from = "(from : Num)"

///|
let chain_limit = "(limit : Num)"

///|
let chain_r = "(r : Num)"

///|
let chain_probe_req = "\{fast_bounds} && \{chain_bounds} && 3 <= limit && limit <= 258 && i+limit <= \{chunk}"

///|
let chain_active = "\{chain_probe_req} && 0 < r && r <= 64 && \{chain_best} && n < limit"

///|
let chain_checked = "\{chain_active} && from < \{search_cur} && \{search_dist} <= 32768"

///|
let chain_probe_vars : String = fast_span_vars+"∀ prev : Word[32], ∀ data : \{bs}, ∀ i : Num, ∀ limit : Num, ∀ rp : \{sassn}, "

///|
let chain_try_vars : String = chain_probe_vars+"∀ n : Num, ∀ delta : Word[32], ∀ from : Num, ∀ r : Num, "

///|
let chain_probe_temps : Array[Int] = [7,9,10]

///|
fn chain_match_rules() -> Unit raise {
  let vars = "∀ hist : \{bs}, ∀ xs : \{bs}, ∀ i : Num, "
  def("enc_chain_match","\{chain_best} == (n <= 258 && (3 <= n → (∃ from : Num, from < \{search_cur} && "+
    "\{search_dist} <= 32768 && delta == word(\{search_dist}) && i+n <= LENGTH(xs) && enc_matched(hist,xs,i,from,n))))")
  let _ = lemma("enc_chain_none",vars+"∀ delta : Word[32], enc_chain_match(hist,xs,i,2,delta)",
    seq([rw([thm("enc_chain_match")]),calc(),rw([])]))
  let _ = lemma("enc_chain_verified",vars+"∀ from : Num, ∀ k : Num, from < \{search_cur} && \{search_dist} <= 32768 && "+
    "k <= 258 && i+k <= LENGTH(xs) && enc_matched(hist,xs,i,from,k) → "+
    "enc_chain_match(hist,xs,i,k,word(\{search_dist}))",
    seq([strip(),arw([thm("enc_chain_match")]),@tactics.disch_tac,exs([chain_from]),arw([])]))
}

///|
fn chain_probe_regs() -> Array[String] {
  let lc = chain_registers()
  lc[6] = "word(n)"
  lc[11] = "word_add(src,word(i))"
  lc[8] = "word(from)"
  lc[12] = "word(limit)"
  lc[16] = "delta"
  lc[20] = "word(\{search_cur})"
  lc[23] = "prev"
  lc[26] = "word(r)"
  lc
}

///|
fn chain_probe_mem() -> String {
  stars(fast_spans+[chain_mem],frame)
}

///|
fn chain_temps(lc : Array[String],temps : Array[Int]) -> String {
  for j in temps {lc[j]="t\{j}"}
  temps.map(j=>"∃ t\{j} : Word[32], ").join("")
}

///|
fn chain_exit() -> String {
  let lc = chain_probe_regs()
  let temp = chain_temps(lc,chain_probe_temps+[8,26])
  state_lambda+"vs == NIL && (∃ n : Num, ∃ delta : Word[32], "+temp+
    "\{chain_probe_req} && \{chain_best} && lc == \{values(lc)} && \{chain_probe_mem()}(h))"
}

///|
fn chain_again(fuel : String) -> String {
  let lc = chain_probe_regs()
  let temp = chain_temps(lc,chain_probe_temps)
  lc[26] = "word(fuel)"
  state_lambda+"vs == NIL && (∃ n : Num, ∃ delta : Word[32], ∃ from : Num, ∃ fuel : Num, "+temp+
    "\{chain_probe_req} && \{chain_best} && n < limit && from < 65536 && 0 < fuel && fuel <= 64 && (\{fuel}) && "+
    "lc == \{values(lc)} && \{chain_probe_mem()}(h))"
}

///|
fn chain_continue() -> String {
  let lc = chain_probe_regs()
  let temp = chain_temps(lc,chain_probe_temps)
  state_lambda+"vs == NIL && (∃ n : Num, ∃ delta : Word[32], ∃ from : Num, "+temp+
    "\{chain_active} && from < 65536 && lc == \{values(lc)} && \{chain_probe_mem()}(h))"
}

///|
fn chain_labels() -> String {
  "CONS(\{chain_exit()},CONS(\{chain_again("fuel < r")},(labs : List[\{sassn}])))"
}

///|
fn chain_countdown() -> Fragment raise {
  let ops = chain_probes()
  let vars = chain_probe_vars+"∀ r : Num, "+fast_regs(chain_probe_regs())
  let again = seq([get_fact("enc_sub",[chain_r,"1"]),@tactics.pop_assum(t=>both([t,@equal.gsym(@words.thm("VAL_EQ"))])),val_words_tac(),
    exs([chain_n,chain_from,"\{chain_r}-1"]),arw([thm("enc_empty_stack")]),val_words_tac(),@int.asm_arith_tac])
  let done = seq([exs([chain_n]),arw([])])
  fragment("chain_countdown",vars,"rp",chain_continue(),ops[ops.length()-5:].to_owned(),chain_exit(),chain_labels(),
    [@int.arith_tac,again,done])
}

///|
fn chain_tested() -> String {
  let lc = chain_probe_regs()
  let temp = chain_temps(lc,[9,10])
  state_lambda+"∃ from : Num, ∃ flag : Word[32], "+temp+
    "vs == \{values(["flag"])} && lc == \{values(lc)} && \{chain_checked} && \{chain_probe_mem()}(h)"
}

///|
fn chain_guard() -> Fragment raise {
  let ops = chain_probes()
  let lc = chain_probe_regs()
  lc[8] = "word(link)"
  let vars = chain_probe_vars+"∀ n : Num, ∀ delta : Word[32], ∀ link : Num, ∀ r : Num, "+fast_regs(lc)
  let pre = join_state(lc,"\{chain_active} && link < 65536",chain_probe_mem())
  let idx = "val(word_jshl((word((link : Num)) : Word[32]),word(1)))"
  let word = "(deserialise_i32(sign_extend(U,4,take(2,drop(\{idx},\{chain_data})))))"
  let raw = "val(\{word})"
  let w = @words.thm
  let checks = [thm("wasm_bool_zero"),thm("val_ule"),thm("val_ugt"),@equal.gsym(w("WORD_ADD"))]
  let read = seq([get_fact("enc_chain_index",["(link : Num)"]),arw([])])
  let bail = seq([exs([chain_n]),arw([thm("enc_empty_stack")])])
  let check = seq([both(checks),val_words_tac(),
    @tactics.mp_tac(at("enc_sub",[search_cur,raw])),rw([w("WORD_VAL")]),
    @tactics.thenl(@tactics.ants_tac,@list.List([@int.asm_arith_tac,@tactics.disch_then(t=>both([t]+checks))])),
    val_words_tac()])
  let addr = seq([check,@tactics.mp_tac(@bool.ispec(tm(word),w("WORD_VAL"))),
    @tactics.disch_then(t=>@simp.once_rewrite_tac(ths([@equal.gsym(t)]))),rw([@equal.gsym(w("WORD_ADD")),w("WORD_VAL")]),
    val_words_tac(),arw([]),@int.asm_arith_tac])
  let close = seq([check,exs([raw]),arw([w("WORD_VAL")]),@int.asm_arith_tac])
  fragment("chain_guard",vars,"rp",pre,ops[:ops.length()-6].to_owned(),chain_tested(),chain_labels(),
    [read,@int.arith_tac,bail,@int.arith_tac,bail,addr,addr,close],
    rules=["enc_chain_load","enc_window_load","enc_chain_filter"]+store_rules)
}

///|
fn chain_improve(ext : Fragment) -> Fragment raise {
  let ops = chain_probes()
  let if_ops = @basics.dest_list(@basics.strip_comb(ops[ops.length()-6]).1.to_array()[1]).to_array()
  let start = if_ops[:2].to_owned()
  let finish = if_ops[3:].to_owned()
  let lc = chain_probe_regs()
  let vars = chain_try_vars+fast_regs(lc)
  let labs = "CONS(\{chain_continue()},\{chain_labels()})"
  let mem = chain_probe_mem()
  let pre = join_state(lc,chain_checked,mem)
  lc[7] = zero
  let ready = join_state(lc,chain_checked,mem)
  let init = fragment("chain_compare_start",vars,"rp",pre,start,ready,labs,[arw([])])
  let extra = region("(h : \{heap}) => (\{chain_checked}) && star(\{chain_mem},\{frame},h)")
  let looped = ext.subst(only_registers(lc)+[("(labs : List[\{sassn}])",labs),("(fp : \{rty})",extra)])
  let norm = [thm("st"),@equal.gsym(thm("star_assoc")),thm("star_pure_r"),@class.thm("ETA_AX")]
  let enter = seq([rw(norm),strip(),arw([]),exs(["0",as_word("v10"),as_word("v9")]),arw([thm("enc_matched"),@arith.thm("LT")]),@int.asm_arith_tac])
  let k = "(k : Num)"
  lc[7] = "word(k)"
  let post = join_state(lc,"\{chain_checked} && k <= limit && enc_matched(hist,xs,i,from,k)",mem)
  let update = seq([get_fact("enc_sub",[search_cur,chain_from]),
    get_fact("enc_chain_verified",[fast_hist,xs,scan_i,chain_from,k],tac=seq([arw([]),@int.asm_arith_tac])),
    both([thm("wasm_bool_zero"),thm("val_ule")]),val_words_tac()])
  let bail = seq([update,exs([k]),arw([thm("enc_empty_stack")])])
  let improve = seq([update,exs([k,chain_from]),arw([]),@int.asm_arith_tac])
  let keep = seq([exs([chain_n,chain_from]),arw([]),@int.asm_arith_tac])
  let check = fragment("chain_improve",chain_try_vars+"∀ k : Num, "+fast_regs(lc),"rp",post,finish,chain_continue(),labs,
    [@int.arith_tac,bail,@int.arith_tac,bail,improve,keep])
    .hide(["k : Num","v9 : Word[32]","v10 : Word[32]"])
  let restore = seq([rw(norm),strip(),exs([k,as_word("index"),as_word("temp")]),arw([])])
  init.then_(looped.pre(tm(ready),enter)).then_(check.pre(@logic.triple_l_terms(@kernel.concl(looped.safe)).2,restore))
}

///|
fn chain_probe() -> Fragment raise {
  let ext = chain_extend()
  let yes = chain_improve(ext)
  let lc = chain_probe_regs()
  let exact = "st(NIL,\{values(lc)},(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{chain_checked}) && \{chain_probe_mem()}(h))"
  let nz = rw([thm("st")])
  let z = seq([rw([thm("st")]),strip(),arw([]),exs([chain_n,chain_d,chain_from]+chain_probe_temps.map(j=>as_word("v\{j}"))),
    arw([]),@int.asm_arith_tac])
  let compare = guarded_if(yes,yes.skip(),exact,"flag",nz,z)
    .hide(["from : Num","flag : Word[32]","v9 : Word[32]","v10 : Word[32]"])
  let pick = seq([rw([thm("st"),@lists.thm("APPEND")]),strip(),
    exs([chain_from,as_word("flag"),as_word("t9"),as_word("t10")]),arw([])])
  let body = chain_guard().then_(compare.pre(tm(chain_tested()),pick)).then_(chain_countdown())
    .as_state().block0().hide(["n : Num","delta : Word[32]","link : Num"]+chain_probe_temps.map(j=>"v\{j} : Word[32]"))
  let fuel = "(fuel : Num)"
  let project = seq([rw([thm("st")]),strip(),arw([]),exs([fuel]),
    @tactics.thenl(@tactics.conj_tac,@list.List([@int.asm_arith_tac,
      seq([exs([chain_n,chain_d,chain_from]+chain_probe_temps.map(j=>as_word("t\{j}"))),arw([])])]))])
  let probe = body.ranked("chain_probe","r","64",chain_again("true"),project,project)
  std_record_bound("chain_probe",probe)
  probe
}
