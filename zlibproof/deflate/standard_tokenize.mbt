// The outer loop ranks by remaining input. The nested lookahead can
// commit a literal, and the common packing step always consumes at
// least one more byte.

///|
let chain_tape_data : Array[String] = ["i : Num","ts : \{token_list}","pool : \{word_list}"]

///|
let chain_tape_temps : Array[Int] = [6,7,8,9,10,11,12,13,16,17,18,19,20,21,22,26,27,29]

///|
fn chain_tape_state(cond : String) -> String {
  let lc = chain_tape_regs()
  let temps = chain_temps(lc,chain_tape_temps)
  state_lambda+"vs == NIL && ("+chain_tape_data.map(x=>"∃ \{x}, ").join("")+temps+
    "\{chain_tape_ok} && (\{cond}) && lc == \{values(lc)} && \{chain_tape_mem()}(h))"
}

///|
fn chain_tokenize() -> Fragment raise {
  let done = chain_tape_state("i == LENGTH(xs)")
  let dec = chain_tape_state("LENGTH(xs)-i < r")
  let labs = "CONS(\{done},CONS(\{dec},(labs : List[\{sassn}])))"
  let lc = chain_tape_regs()
  let vars = chain_tape_vars+chain_tape_data.map(v=>"∀ \{v}, ").join("")+fast_regs(lc)
  let pre = join_state(lc,"\{chain_tape_ok} && i < \{chunk} && \{chunk}-i == r",chain_tape_mem())
  let init = seq([exs([scan_i]),arw([]),@int.asm_arith_tac])
  let cursor = fragment("chain_cursor",vars,"rp",pre,chain_cursor()[:2].to_owned(),chain_retry("true"),labs,[init])
  let look = chain_lazy().subst([("(labs : List[\{sassn}])",labs)])
  let pack = token_step(true).hide(chain_tape_data+["n : Num","d : Num"]+chain_chosen_temps.map(j=>"v\{j} : Word[32]"))
  let link = seq([rw([thm("enc_chain_match")]),strip(),
    exs([scan_i,fast_ts,fast_pool,chain_n,"val(\{chain_d})"]+chain_chosen_temps.map(j=>as_word("t\{j}"))),
    arw([@words.thm("WORD_VAL")]),@tactics.disch_tac,
    @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.mp(t,@kernel.assume_rule(tm("3 <= \{chain_n}"))))),
    @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
    get_fact("enc_scan_match",scan_args+[chain_from,chain_n],tac=arw([])),arw([]),val_words_tac(),arw([])])
  let body = cursor.then_(look).then_(pack.pre(tm(chain_chosen()),link))
  chain_outer(body,vars)
}

///|
fn chain_outer(checked : Fragment,vars : String) -> Fragment raise {
  let req = "\{chain_tape_ok} && \{chunk}-i == r"
  let mem = chain_tape_mem()
  let lc = chain_tape_regs()
  let exact = "st(NIL,\{values(lc)},(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{req}) && \{mem}(h))"
  let test_ = "wasm_bool(\{scan_i} < \{chunk})"
  let prefix = join_state(lc,req,mem)
  let cut = join_state(lc,req,mem).replace_all(old="vs == NIL",new="vs == \{values([test_])}")
  let dec = chain_tape_state("LENGTH(xs)-i < r")
  let ops = chain_body(chain_ops()[20])[:4].to_owned()
  let test_body = fragment("chain_more",vars,"rp",prefix,ops,cut,"CONS(\{dec},labs)",
    [seq([get_fact("enc_scan_size",scan_args,tac=arw([])),arw([thm("wasm_bool_zero"),thm("val_ule")]),
      val_words_tac(),rw([arith("∀ x : Num, ∀ y : Num, !(x <= y) == (y < x)")])])])
  let open_ = seq([both([thm("st"),thm("wasm_bool_zero")]),strip(),get_fact("enc_scan_size",scan_args,tac=arw([]))])
  let more = seq([open_,arw([])])
  let vals = [scan_i,fast_ts,fast_pool]
  let exit = seq([open_,arw([]),exs(vals+chain_tape_temps.map(j=>as_word("v\{j}"))),arw([]),@int.asm_arith_tac])
  let choose = guarded_if(checked,checked.skip(),exact,test_,more,exit)
  let ready = choose.pre(tm(cut),seq([rw([thm("st"),@lists.thm("APPEND")]),strip(),arw([])]))
  let iter = test_body.then_(ready).hide(chain_tape_data+chain_tape_temps.map(j=>"v\{j} : Word[32]"))
  let init = chain_tape_state("true")
  let rank = seq([strip(),get_fact("enc_scan_size",scan_args,tac=arw([])),arw([]),exs(["\{chunk}-\{scan_i}"]),
    @tactics.thenl(@tactics.conj_tac,@list.List([@int.asm_arith_tac,
      seq([exs(vals+chain_tape_temps.map(j=>as_word("t\{j}"))),arw([])])]))])
  let run = iter.ranked("chain_tokenize","r",chunk,init,rank,rank)
  @logic.record("enc_chain_tokenize_bound",@bool.gen_all(@bool.disch_all(run.term)),kind="theorem")
  run
}
