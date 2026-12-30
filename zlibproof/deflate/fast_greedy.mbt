// A scanner iteration consumes a nonempty slice. The tape and price
// are updated from the same logical token, irrespective of which
// candidate was originally read from the hash table.

///|
let greedy_vars : String = fast_span_vars+"∀ heads : Word[32], ∀ tp : Word[32], ∀ r : Num, ∀ rp : \{sassn}, "

///|
let greedy_data : Array[String] = ["i : Num","ts : \{token_list}","pool : \{word_list}","slots : \{word_list}"]

///|
let greedy_temps : Array[Int] = [10,12,13,15,18,19,23,26,27,28,31,32,36]

///|
let greedy_ok : String = "\{fast_bounds} && val(\{fast_heads})+65536 <= 4294967296 && LENGTH(\{fast_slots}) == 16384 && "+
  "val(\{fast_tp})+131072 <= 4294967296 && LENGTH(\{fast_ts})+LENGTH(\{fast_pool}) == 32768 && \{scan}"

///|
fn greedy_regs() -> Array[String] {
  let lc = search_regs()
  lc[10] = "v10"
  lc[15] = "v15"
  lc[17] = "word(enc_price(ts))"
  lc[20] = "word(LENGTH(ts))"
  lc[33] = "tp"
  lc
}

///|
fn greedy_state(cond : String) -> String {
  let lc = greedy_regs()
  for j in greedy_temps { lc[j] = "t\{j}" }
  let vars = greedy_data+greedy_temps.map(j=>"t\{j} : Word[32]")
  let mem = stars(fast_spans+[heads_view(fast_slots),tape_mem(fast_ts,fast_pool)],frame)
  state_lambda+"vs == NIL && ("+vars.map(x=>"∃ \{x}, ").join("")+
    "\{greedy_ok} && (\{cond}) && lc == \{values(lc)} && \{mem}(h))"
}

///|
let greedy_piece = "take((n : Num),drop(\{scan_i},\{xs}))"

///|
let greedy_match = "EmitMatch(\{greedy_piece},(d : Num))"

///|
let greedy_valid : String = "1 <= d && d <= 32768 && LENGTH(\{greedy_piece}) == n && "+
  "enc_scan(hist,xs,i+n,APPEND(ts,[\{greedy_match}]))"

///|
fn greedy_step() -> Unit raise {
  greedy_iteration(token_step(false))
}

///|
/// Both scanners compile the same verified length/distance packing and
/// tariff calculation. Standard can have advanced by one deferred literal.
fn token_step(standard : Bool) -> Fragment raise {
  let l = @lists.thm
  let w = @words.thm
  let a = @arith.thm
  let n = "(n : Num)"
  let d = "(d : Num)"
  let lc = if standard {chain_tape_regs()} else {greedy_regs()}
  let (p,len,delta,tok) = if standard {(11,6,16,17)} else {(10,15,36,19)}
  let (x,sym,y,lkreg,dk) = if standard {(10,21,18,19,22)} else {(12,13,27,28,32)}
  if !standard {lc[p] = "word_add(src,word(i))"}
  lc[len] = "word(n)"
  lc[delta] = "word(d)"
  let vars = (if standard {chain_tape_vars+chain_tape_data.map(v=>"∀ \{v}, ").join("")} else {
    greedy_vars+greedy_data.map(v=>"∀ \{v}, ").join("")
  })+"∀ n : Num, ∀ d : Num, "+fast_regs(lc)
  let req = if standard {chain_live} else {"\{greedy_ok} && i < \{chunk} && \{chunk}-i == r"}
  let tape = tape_mem(fast_ts,fast_pool)
  let other = [fast_spans[0],if standard {chain_mem} else {heads_view(fast_slots)}]
  let pre_mem = stars([fast_spans[1],tape]+other,frame)
  let post_mem = stars([tape,fast_spans[1]]+other,frame)
  let pre = join_state(lc,"\{req} && n <= 258 && (3 <= n → \{greedy_valid})",pre_mem)
  lc[p] = "word_add(src,word(i))"
  let idx = "fixed_length_index(\{n})"
  let lk = "SND(length_formula(\{idx}))"
  let lx = "(\{n}-FST(length_formula(\{idx})))"
  lc[x] = "word(n-3)"
  lc[sym] = "word(\{idx}+257)"
  lc[y] = "word(d-1)"
  lc[lkreg] = "word(\{lk})"
  let mask = "word_sub(word_jshl((word(1) : Word[32]),word(\{lk})),word(1))"
  let cut = join_state(lc,"\{req} && 3 <= n && n <= 258 && \{greedy_valid} && "+
    "word_and(\{lc[x]},\{mask}) == word(\{lx})",pre_mem)
  let temps = [x,sym,y,lkreg,dk]
  for j in temps { lc[j] = "z\{j}" }
  lc[len] = "word(k)"
  lc[tok] = "enc_token_word(u)"
  let total = "word_add(word(enc_price(ts)),word(enc_token_cost(u)))"
  let priced = state_lambda+"∃ u : FixedToken, ∃ k : Num, "+temps.map(j=>"∃ z\{j} : Word[32], ").join("")+
    "vs == \{values([total])} && lc == \{values(lc)} && \{req} && 0 < k && "+
    "enc_scan(hist,xs,i+k,APPEND(ts,[u])) && \{post_mem}(h)"
  let (longest,regular,pack) = match_code_cases(thm("enc_len_price"))
  let check = seq([both([thm("val_ult"),thm("wasm_bool_zero")]),val_words_tac()])
  let literal = "EmitByte(EL(\{scan_i},\{xs}))"
  let read = seq([check,@int.asm_arith_tac])
  let emit = seq([check,get_fact("enc_scan_literal",scan_args,tac=arw([])),exs([literal,"1"]),
    take_star(),val_words_tac(),arw([thm("enc_literal_price"),thm("enc_token_word"),a("ADD_CLAUSES")]+star_rules()),calc(),rw([])])
  let match_ = seq([check,have("3 <= \{n}",@int.asm_arith_tac),
    @tactics.undisch_tac(tm("3 <= \{n} → \{greedy_valid}")),arw([]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t))])
  let code = seq([exs([greedy_match,n]),get_fact("enc_match_cost",[greedy_piece,d],tac=arw([])),
    take_star(),arw([thm("enc_token_word")]+star_rules()),@tactics.disch_tac,arw([]),pack,@int.asm_arith_tac])
  let open_ = seq([get_fact("enc_scan_size",scan_args,tac=arw([])),have("!(LENGTH(\{fast_pool}) == 0)",@int.asm_arith_tac)])
  let write = seq([open_,rw([l("LENGTH_APPEND"),l("LENGTH_MAP")]),val_words_tac(),calc(),@int.asm_arith_tac])
  let next = "APPEND(\{fast_ts},[\{fast_u}])"
  let k = "(k : Num)"
  let close = seq([open_,get_fact("enc_tape_snoc",[fast_ts,fast_pool,fast_u],tac=arw([])),
    get_fact("enc_scan_size",[fast_hist,xs,"\{scan_i}+\{k}",next],tac=arw([])),
    exs(["\{scan_i}+\{k}",next,"TL(\{fast_pool})"]+(if standard {[]} else {[fast_slots]})),take_star(),
    arw([thm("enc_empty_stack"),thm("enc_price_snoc"),@equal.gsym(w("WORD_ADD")),l("LENGTH_APPEND"),l("LENGTH"),a("ADD1")]+star_rules()),
    val_words_tac(),calc(),arw([a("ADD_CLAUSES")]+star_rules()),@tactics.disch_tac,arw([]),@int.asm_arith_tac])
  let ops = if standard {chain_cursor()[3:].to_owned()} else {field_ops("local.get 15\ni32.const 3\ni32.lt_u\nif (result i32)",117)}
  let state = if standard {chain_tape_state} else {greedy_state}
  let done = state("i == LENGTH(xs)")
  let dec = state("LENGTH(xs)-i < r")
  let name = if standard {"chain_token_step"} else {"fast_greedy_step"}
  let step = fragment(name,vars,"rp",pre,ops,done,"CONS(\{done},CONS(\{dec},labs))",
    [read,emit,seq([match_,longest]),seq([match_,regular]),code,write,@int.arith_tac,close],afters=[priced,cut],rules=store_rules)
  std_record_bound(name,step)
  step
}

///|
fn greedy_iteration(step : Fragment) -> Unit raise {
  let search = checked_fragment("enc_fast_search_checked")
  let done = greedy_state("i == LENGTH(xs)")
  let dec = greedy_state("LENGTH(xs)-i < r")
  let labels = "CONS(\{done},CONS(\{dec},(labs : List[\{sassn}])))"
  let keep = "\{scan} && val(\{fast_tp})+131072 <= 4294967296 && LENGTH(\{fast_ts})+LENGTH(\{fast_pool}) == 32768 && \{chunk}-\{scan_i} == (r : Num)"
  let tape = tape_mem(fast_ts,fast_pool)
  let extra = region("(h : \{heap}) => (\{keep}) && star(\{tape},\{frame},h)")
  let body = search.subst([
    (as_word("v17"),as_word("word(enc_price(\{fast_ts}))")),
    (as_word("v20"),as_word("word(LENGTH(\{fast_ts}))")),
    (as_word("v33"),fast_tp),("(fp : \{rty})",extra),("(labs : List[\{sassn}])",labels),
  ])
  let arg = @basics.strip_comb(@kernel.concl(body.safe)).1.to_array()
  let norm = [@equal.gsym(thm("star_assoc")),thm("star_pure_r"),thm("st"),@class.thm("ETA_AX")]
  let regs = [12,18,23,26,31]
  let eligible = step.hide(["slots : \{word_list}","n : Num","d : Num"]+regs.map(j=>"v\{j} : Word[32]"))
  let k = "(k : Num)"
  let distance = "val((t36 : Word[32]))"
  let link = seq([rw(norm),gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
    exs(["(updated : \{word_list})",k,distance]+regs.map(j=>as_word("t\{j}"))),
    arw([@words.thm("WORD_VAL")]),both(star_rules()),arw([]),
    @tactics.disch_tac,@tactics.first_x_assum(t=>@tactics.mp_tac(@bool.mp(t,@kernel.assume_rule(tm("3 <= \{k}"))))),
    @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
    get_fact("enc_scan_match",scan_args+["(from : Num)",k],tac=arw([])),arw([]),val_words_tac(),arw([])])
  let scan_step = body.then_(eligible.pre(arg[7],link))
  let lc = greedy_regs()
  let vars = greedy_vars+greedy_data.map(v=>"∀ \{v}, ").join("")+fast_regs(lc)
  let req = "\{greedy_ok} && i < \{chunk} && \{chunk}-i == r"
  let mem = stars(fast_spans+[heads_view(fast_slots),tape],frame)
  let before = join_state(lc,req,mem)
  lc[10] = "word_add(src,word(i))"
  lc[15] = zero
  let ready = join_state(lc,req,mem)
  let ops = field_ops("local.get 2\nlocal.get 9\ni32.add\nlocal.set 10\ni32.const 0\nlocal.set 15",6)
  let start = fragment("fast_greedy_cursor",vars,"rp",before,ops,ready,labels,[arw([])])
  let checked = start.then_(scan_step.pre(tm(ready),seq([rw(norm),strip(),arw([])])))
  @logic.record("enc_fast_greedy_iteration",@bool.gen_all(checked.safe),kind="theorem")
  @logic.record("enc_fast_greedy_iteration_bound",@bool.gen_all(@bool.disch_all(checked.term)),kind="theorem")
  greedy_loop(checked,vars)
}

///|
fn greedy_loop(checked : Fragment,vars : String) -> Unit raise {
  let req = "\{greedy_ok} && \{chunk}-i == r"
  let mem = stars(fast_spans+[heads_view(fast_slots),tape_mem(fast_ts,fast_pool)],frame)
  let lc = greedy_regs()
  let exact = "st(NIL,\{values(lc)},(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{req}) && \{mem}(h))"
  let test_ = "wasm_bool(\{scan_i} < \{chunk})"
  let prefix = join_state(lc,req,mem)
  let cut = join_state(lc,req,mem).replace_all(old="vs == NIL",new="vs == \{values([test_])}")
  let dec = greedy_state("LENGTH(xs)-i < r")
  let ops = field_ops("local.get 3\nlocal.get 9\ni32.le_u\ni32.eqz\nif\nlocal.get 2",4)
  let test_body = fragment("fast_greedy_more",vars,"rp",prefix,ops,cut,"CONS(\{dec},labs)",
    [seq([get_fact("enc_scan_size",scan_args,tac=arw([])),arw([thm("wasm_bool_zero"),thm("val_ule")]),
      val_words_tac(),rw([arith("∀ x : Num, ∀ y : Num, !(x <= y) == (y < x)")])])])
  let open_ = seq([both([thm("st"),thm("wasm_bool_zero")]),strip(),get_fact("enc_scan_size",scan_args,tac=arw([]))])
  let more = seq([open_,arw([])])
  let vals = [scan_i,fast_ts,fast_pool,fast_slots]
  let exit = seq([open_,arw([]),exs(vals+greedy_temps.map(j=>as_word("v\{j}"))),arw([]),@int.asm_arith_tac])
  let choose = guarded_if(checked,checked.skip(),exact,test_,more,exit)
  let ready = choose.pre(tm(cut),seq([rw([thm("st"),@lists.thm("APPEND")]),strip(),arw([])]))
  let iter = test_body.then_(ready).hide(greedy_data+greedy_temps.map(j=>"v\{j} : Word[32]"))
  let init = greedy_state("true")
  let rank = seq([strip(),get_fact("enc_scan_size",scan_args,tac=arw([])),arw([]),exs(["\{chunk}-\{scan_i}"]),
    @tactics.thenl(@tactics.conj_tac,@list.List([@int.asm_arith_tac,
      seq([exs(vals+greedy_temps.map(j=>as_word("t\{j}"))),arw([])])]))])
  let run = iter.ranked("fast_tokenize","r",chunk,init,rank,rank)
  @logic.record("enc_fast_tokenize_bound",@bool.gen_all(@bool.disch_all(run.term)),kind="theorem")
  scan_start(run)
}
