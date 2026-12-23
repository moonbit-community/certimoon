// Both successful and failed returns publish the actual token tape.
// The failure case also publishes the failed price comparison and keeps
// the original destination and all six original control words.

///|
let transaction_valid = "\{hand_ready} && LENGTH(\{fast_ts})+LENGTH(\{fast_pool}) == 32768"

///|
let transaction_space = "(\{cap}-LENGTH(\{wire_bytes}))"

///|
let transaction_input : String = "\{transaction_valid} && \{dest_bounds} && LENGTH(\{wire_bytes}) <= \{cap} && "+
  "val(\{fast_tp})+131072 <= 4294967296 && val(\{src})+\{chunk} <= 4294967296"

///|
fn transaction_exit() -> String {
  let failed = "!(\{block_room}) && vs == \{values([full])} && \{commit_mem(dirty,wire_bytes)}(h)"
  let words = ["word_add(m0,word(\{chunk}))","word_add(m1,word(\{block_charge}))","word(y)","word(s)",
    "word(LENGTH(\{fast_ts}))","wasm_bool(\{fast_choice})"]
  let ok = "\{block_room} && vs == \{values(["word(\{block_charge})"])} && "+
    "(∃ next : \{bs}, ∃ y : Num, ∃ s : Num, \{fast_plan} && \{commit_mem(words,packet_next)}(h))"
  state_lambda+"∃ ts : \{token_list}, ∃ pool : \{word_list}, \{transaction_valid} && ((\{failed}) || (\{ok}))"
}

///|
fn transaction_regs() -> Array[String] {
  let lc = commit_regs()
  lc[6] = "word(1)"
  lc[4] = block_target
  lc[5] = "word(\{transaction_space})"
  lc[10] = "v10"
  lc[11] = "word(\{wire_bits})"
  lc[14] = "word(\{wire_carry})"
  lc[16] = "v16"
  lc[17] = "word(\{fast_rate})"
  lc[24] = "v24"
  lc
}

///|
fn transaction_rules() -> Unit raise {
  let lc = transaction_regs()
  let regs = only_registers(lc)
  let mem = commit_mem(dirty,wire_bytes)
  let extra = region("(h : \{heap}) => (\{transaction_input}) && \{mem}(h)")
  let rp = transaction_exit()
  let input = join_state(lc,transaction_input,mem)
  let price = checked_fragment("enc_fast_select").subst(regs+[
    (packet_n,chunk),("(avail : Num)",transaction_space),("(r : Num)",wire_bits),
    ("(b : Num)",fast_rate),(emit_last,fast_stop),(packet_x,wire_carry),("(fp : \{rty})",extra),
  ])
  let entry = seq([strip(),get_fact("enc_scan_size",[fast_hist,xs,chunk,fast_ts],tac=use_hypotheses()),arw([]),@int.asm_arith_tac])
  let reject = seq([strip(),exs([fast_ts,fast_pool]),arw([]),@tactics.disj1_tac,arw([]),@int.asm_arith_tac])
  let selected = price.pre(tm(input),entry).returns(rp,reject)
  let keep = region("(h : \{heap}) => (\{transaction_valid} && \{block_room}) && \{frame}(h)")
  lc[17] = "word(\{wire_bits}+\{fast_rate})"
  let commit = checked_fragment("enc_fast_commit_plan").subst(only_registers(lc)+[
    ("(rp : \{sassn})",rp),("(fp : \{rty})",keep),
  ])
  let norm = [@equal.gsym(thm("star_assoc")),thm("star_pure_r"),@class.thm("ETA_AX")]
  let apply = seq([rw(norm),strip(),@class.asm_cases_tac(tm(fast_choice)),
    @tactics.first_x_assum(t=>if @logic.head_name(@kernel.concl(t)) == "<" {@tactics.mp_tac(t)} else {@tactics.no_tac}),
    arw([@arith.thm("MULT_CLAUSES"),@arith.thm("ADD_CLAUSES")]),strip(),arw([]),@int.asm_arith_tac])
  let link = selected.then_(commit.pre(@basics.strip_comb(@kernel.concl(selected.safe)).1.to_array()[7],apply))
  let pass = seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths(norm))),@logic.split_conjs(),
    exs([fast_ts,fast_pool]),arw([]),exs([packet_next,packet_y,packet_s]),both(star_rules()),arw([])])
  let finished = fast_transaction_guard(link.finish_return(pass))
  @logic.record("enc_fast_transaction",@bool.gen_all(finished.safe),kind="theorem")
  @logic.record("enc_fast_transaction_bound",@bool.gen_all(@bool.disch_all(finished.term)),kind="theorem")
}
