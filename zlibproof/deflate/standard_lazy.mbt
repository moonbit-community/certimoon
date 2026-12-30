// The optional second probe is at i+1. Only the previous verified match
// is live across that back edge. A winning lookahead first appends one
// literal and advances the replay prefix by exactly that byte.

///|
let chain_j = "(j : Num)"

///|
let chain_tape_ok : String = "\{fast_bounds} && \{chain_bounds} && val(\{fast_tp})+131072 <= 4294967296 && "+
  "LENGTH(\{fast_ts})+LENGTH(\{fast_pool}) == 32768 && \{scan}"

///|
let chain_live = "\{chain_tape_ok} && i < \{chunk} && \{chunk}-i <= r"

///|
let chain_pending : String = "\{chain_live} && i <= j && j <= i+1 && j < \{chunk} && "+
  "(!(i == j) → enc_chain_match(hist,xs,i,val((v27 : Word[32])),(v29 : Word[32])))"

///|
let chain_choice = "enc_chain_match(\{fast_hist},\{xs},\{chain_j},\{chain_n},\{chain_d})"

///|
let chain_tape_vars : String = fast_span_vars+"∀ prev : Word[32], ∀ data : \{bs}, ∀ tp : Word[32], ∀ r : Num, ∀ rp : \{sassn}, "

///|
let chain_look_vars : String = chain_tape_vars+"∀ i : Num, ∀ j : Num, ∀ ts : \{token_list}, ∀ pool : \{word_list}, ∀ fuel : Num, "

///|
let chain_look_temps : Array[Int] = [6,7,8,9,10,11,12,16,20,26,27,29]

///|
let chain_chosen_temps : Array[Int] = [7,8,9,10,11,12,13,17,20,26,27,29]

///|
fn chain_tape_regs() -> Array[String] {
  let lc = chain_registers()
  lc[5] = "word(i)"
  lc[14] = "word(enc_price(ts))"
  lc[15] = "word(LENGTH(\{fast_ts}))"
  lc[23] = "prev"
  lc[24] = "tp"
  lc
}

///|
fn chain_look_regs() -> Array[String] {
  let lc = chain_tape_regs()
  lc[13] = "word(j)"
  lc
}

///|
fn chain_tape_mem() -> String {
  stars([fast_spans[1],tape_mem(fast_ts,fast_pool),fast_spans[0],chain_mem],frame)
}

///|
fn chain_chosen() -> String {
  let lc = chain_tape_regs()
  lc[6] = "word(n)"
  lc[16] = "delta"
  let temps = chain_temps(lc,chain_chosen_temps)
  state_lambda+"vs == NIL && (∃ i : Num, ∃ ts : \{token_list}, ∃ pool : \{word_list}, ∃ n : Num, ∃ delta : Word[32], "+temps+
    "\{chain_live} && \{chain_best} && lc == \{values(lc)} && \{chain_tape_mem()}(h))"
}

///|
fn chain_retry(cond : String) -> String {
  let lc = chain_look_regs()
  let temps = chain_temps(lc,chain_look_temps)
  let fact = chain_pending.replace_all(old="v27",new="t27").replace_all(old="v29",new="t29")
  state_lambda+"vs == NIL && (∃ j : Num, "+temps+"\{fact} && (\{cond}) && lc == \{values(lc)} && \{chain_tape_mem()}(h))"
}

///|
fn chain_look_labels() -> String {
  "CONS(\{chain_chosen()},CONS(\{chain_retry("i+1-j < fuel")},(labs : List[\{sassn}])))"
}

///|
fn chain_decide() -> Fragment raise {
  let store = @equal.beta_rule(at("st_arr_store_offset",["(v : List[Value])","(l : List[Value])",fast_tp,fast_pool,
    region(stars([fast_spans[1]],frame)),as_word("j"),"0","0",as_word("x")]))
  let focus = @equal.once_depth_conv(@logic.focus_region(1))
  let view = @equal.conv_rule(@equal.rand_conv(@equal.thenc(@equal.rator_conv(focus),@equal.rand_conv(focus))),store)
  @logic.record("enc_lazy_store",@bool.gen_all(@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(view)))
  let (_,_,rest) = split_loop(@kernel.rand(chain_body(chain_cursor()[2])[0]))
  let lc = chain_look_regs()
  lc[6] = "word(n)"
  lc[16] = "delta"
  let vars = chain_look_vars+"∀ n : Num, ∀ delta : Word[32], "+fast_regs(lc)
  let req = "\{chain_pending} && i+1-j == fuel && \{chain_choice}"
  let mem = chain_tape_mem()
  let pre = join_state(lc,req,mem)
  let same = join_state(lc,"\{req} && i == j",mem)
  let l = @lists.thm
  let w = @words.thm
  let a = @arith.thm
  let cond = seq([both([thm("wasm_bool_zero"),@equal.gsym(w("VAL_EQ"))]),val_words_tac()])
  let later = seq([cond,have("\{chain_j} == \{scan_i}+1",@int.asm_arith_tac)])
  let first = seq([cond,arw([]),@int.asm_arith_tac])
  let read = seq([val_words_tac(),arw([]),@int.asm_arith_tac])
  let open_ = seq([get_fact("enc_scan_size",scan_args,tac=arw([])),have("!(LENGTH(\{fast_pool}) == 0)",@int.asm_arith_tac)])
  let write = seq([open_,rw([l("LENGTH_APPEND"),l("LENGTH_MAP")]),val_words_tac(),calc(),@int.asm_arith_tac])
  let literal = "EmitByte(EL(\{scan_i},\{xs}))"
  let next = "APPEND(\{fast_ts},[\{literal}])"
  let win = seq([later,open_,get_fact("enc_scan_literal",scan_args,tac=arw([])),
    get_fact("enc_tape_snoc",[fast_ts,fast_pool,literal],tac=arw([])),
    exs([chain_j,next,"TL(\{fast_pool})",chain_n]),take_star(),
    both([thm("enc_token_word"),thm("enc_literal_price"),thm("enc_price_snoc"),@equal.gsym(w("WORD_ADD")),l("LENGTH_APPEND"),l("LENGTH"),a("ADD1")]),
    val_words_tac(),calc(),arw([a("ADD_CLAUSES")]+star_rules()),@tactics.disch_tac,arw([]),@int.asm_arith_tac])
  let keep = seq([later,@tactics.first_x_assum(t=>@tactics.assume_tac(@bool.mp(t,@kernel.assume_rule(tm("!((i : Num) == (j : Num))"))))),exs([scan_i,fast_ts,fast_pool,"val((v27 : Word[32]))"]),arw([w("WORD_VAL")]),val_words_tac(),arw([]),@int.asm_arith_tac])
  let stop = seq([exs([chain_j,fast_ts,fast_pool,chain_n]),arw([thm("enc_empty_stack")])])
  let next_ = seq([both([thm("val_ugt"),thm("wasm_bool_zero"),@equal.gsym(w("WORD_ADD"))]),
    have("\{chain_n} <= 258",seq([@tactics.undisch_tac(tm(chain_choice)),rw([thm("enc_chain_match")]),strip(),arw([])])),
    val_words_tac(),exs(["\{chain_j}+1"]),arw([thm("enc_empty_stack")]),val_words_tac(),arw([]),@int.asm_arith_tac])
  let post = chain_chosen()
  fragment("chain_decision",vars,"rp",pre,rest[11:].to_owned(),post,chain_look_labels(),
    [read,write,win,keep,@int.arith_tac,seq([exs(["(i' : Num)","(ts' : \{token_list})","(pool' : \{word_list})","(n' : Num)"]),arw([thm("enc_empty_stack")])]),first,
      @int.arith_tac,stop,@int.arith_tac,stop,@int.arith_tac,stop,@int.arith_tac,next_],
    afters=[same,post],rules=["enc_lazy_store"]+store_rules)
}

///|
fn chain_filter() -> Fragment raise {
  let (_,_,rest) = split_loop(@kernel.rand(chain_body(chain_cursor()[2])[0]))
  let lc = chain_look_regs()
  lc[6] = "word(n)"
  lc[16] = "delta"
  let vars = chain_look_vars+"∀ n : Num, ∀ delta : Word[32], "+fast_regs(lc)
  let req = "\{chain_pending} && i+1-j == fuel && \{chain_choice}"
  let pre = join_state(lc,req,chain_tape_mem())
  let post = state_lambda+"∃ n : Num, vs == NIL && lc == \{values(lc)} && (\{req}) && \{chain_tape_mem()}(h)"
  let pass = (n : String)=>seq([exs([n]),arw([thm("enc_chain_none")])])
  let select_ = @tactics.thenl(@class.cond_cases_tac,@list.List([pass(chain_n),pass("2")]))
  let filter_ = fragment("chain_short_distance",vars,"rp",pre,rest[:11].to_owned(),post,chain_look_labels(),[select_],rules=store_rules)
  let choose = chain_decide().hide(["n : Num"])
  filter_.then_(choose.pre(tm(post),seq([strip(),exs([chain_n]),arw([])])))
}

///|
fn chain_look_start() -> Fragment raise {
  let (start,_,_) = split_loop(@kernel.rand(chain_body(chain_cursor()[2])[0]))
  let lc = chain_look_regs()
  let vars = chain_look_vars+fast_regs(lc)
  let req = "\{chain_pending} && i+1-j == fuel"
  let before = join_state(lc,req,chain_tape_mem())
  let avail = "(\{chunk}-\{chain_j})"
  let limit = "(if \{avail} >= 258 { 258 } else { \{avail} })"
  lc[6] = "word(2)"
  lc[11] = "word_add(src,word(j))"
  lc[8] = "word(LENGTH(hist)+j)"
  lc[12] = "word(limit)"
  lc[20] = lc[8]
  lc[26] = "word(budget)"
  let ready = state_lambda+"vs == NIL && (∃ limit : Num, ∃ budget : Num, lc == \{values(lc)} && \{req} && 3 <= limit && limit <= 258 && j+limit <= \{chunk} && 0 < budget && budget <= 64 && \{chain_tape_mem()}(h))"
  let short = seq([exs([scan_i,fast_ts,fast_pool,"2"]),arw([thm("enc_empty_stack"),thm("enc_chain_none")])])
  let checks = [thm("val_ult"),thm("val_uge"),thm("wasm_bool_zero"),@equal.gsym(@words.thm("WORD_ADD"))]
  let budget = "(if wasm_bool(!((word(\{scan_i}) : Word[32]) == word(\{chain_j}))) == word(0) { 32 } else { 12 })"
  let init = seq([get_fact("enc_sub",[chunk,chain_j]),@tactics.pop_assum(t=>both([t]+checks)),
    val_words_tac(),exs([limit,budget]),arw(checks),val_words_tac(),
    @tactics.repeat_tac(@class.cond_cases_tac),arw([]),@int.asm_arith_tac])
  fragment("chain_look_start",vars,"rp",before,start,ready,chain_look_labels(),
    [@int.arith_tac,short,init],rules=store_rules)
}

///|
fn chain_lazy() -> Fragment raise {
  let start = chain_look_start()
  let ready = @logic.triple_l_terms(@kernel.concl(start.safe)).2
  let regs = chain_look_regs()
  let keep = region("(h : \{heap}) => (\{chain_pending} && i+1-j == (fuel : Num)) && star(\{tape_mem(fast_ts,fast_pool)},\{frame},h)")
  let search = chain_probe().subst(only_registers(regs)+[
    (scan_i,chain_j),("(labs : List[\{sassn}])",chain_look_labels()),("(fp : \{rty})",keep),
  ])
  let norm = [@equal.gsym(thm("star_assoc")),thm("star_pure_r"),@class.thm("ETA_AX")]
  let enter = seq([rw(norm),strip(),arw([]),exs(["2",as_word("v16"),"\{fast_hlen}+\{chain_j}","(budget : Num)"]+
    chain_probe_temps.map(j=>as_word("v\{j}"))),both(star_rules()),arw([thm("enc_chain_none")]),@int.asm_arith_tac])
  let temps = [7,8,9,10,11,12,20,26]
  let finish = chain_filter().hide(["n : Num","delta : Word[32]"]+temps.map(j=>"v\{j} : Word[32]"))
  let restore = seq([rw(norm),strip(),exs([chain_n,chain_d,as_word("t7"),as_word("t8"),as_word("t9"),as_word("t10"),
    as_word("word_add(\{src},word(\{chain_j}))"),as_word("word(\{chain_limit})"),
    as_word("word(\{fast_hlen}+\{chain_j})"),as_word("t26")]),
    both(star_rules()),arw([])])
  let trial = search.then_(finish.pre(@logic.triple_l_terms(@kernel.concl(search.safe)).2,restore)).hide(["limit : Num"])
  let body = start.then_(trial.pre(ready,seq([strip(),exs([chain_limit]),enter])))
    .as_state().block0().hide(["j : Num"]+chain_look_temps.map(j=>"v\{j} : Word[32]"))
  let project = seq([rw([thm("st")]),strip(),arw([]),exs(["\{scan_i}+1-\{chain_j}"]),
    @tactics.thenl(@tactics.conj_tac,@list.List([@int.asm_arith_tac,seq([
      exs([chain_j]+chain_look_temps.map(j=>as_word("t\{j}"))),arw([])])]))])
  let lazy_ = body.ranked("chain_lazy","fuel","1",chain_retry("true"),project,project)
  std_record_bound("chain_lazy",lazy_)
  lazy_
}
