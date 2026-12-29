// Both commit paths have exactly the same code and postcondition.
// Private scratch is threaded explicitly. The rest of memory remains
// in fp, independently of address order.

///|
let block_charge = "FST(\{fast_bill})"

///|
let block_tag = "(if \{fast_choice} { \{hand_bits} } else { \{store_joined} })"

///|
let block_target = "word_add(\{dst},word(LENGTH(\{wire_bytes})))"

///|
let block_tape = "arr(val(\{fast_tp}),APPEND(MAP(enc_token_word,\{fast_ts}),\{fast_pool}))"

///|
let block_room = "LENGTH(\{wire_bytes})+\{block_charge} <= \{cap}"

///|
let block_checked : String = "\{hand_ready} && \{block_room} && \{dest_bounds} && val(\{src})+\{chunk} <= 4294967296 && "+
  "val(\{fast_tp})+131072 <= 4294967296 && LENGTH(\{fast_ts})+LENGTH(\{fast_pool}) == 32768 && \{block_tag} < EXP(2,\{wire_bits}+3)"

///|
fn commit_regs() -> Array[String] {
  let lc = Array::makei(37,i=>"v\{i}")
  lc[2] = src
  lc[3] = "word(\{chunk})"
  lc[7] = "wasm_bool(\{fast_stop})"
  lc[8] = wp
  lc[10] = block_target
  lc[11] = "word(\{wire_bits}+3)"
  lc[14] = "word(\{block_tag})"
  lc[16] = "word(\{block_charge})"
  lc[20] = "word(LENGTH(\{fast_ts}))"
  lc[24] = "wasm_bool(\{fast_choice})"
  lc[33] = fast_tp
  lc[34] = zero
  lc
}

///|
fn commit_mem(words : Array[String],p : String) -> String {
  stars(controls(words)+[block_tape,fast_spans[1],output(p)],frame)
}

///|
fn commit_exit() -> String {
  let words = ["word_add(m0,word(\{chunk}))","word_add(m1,word(\{block_charge}))","word(y)","word(s)",
    "word(LENGTH(\{fast_ts}))","wasm_bool(\{fast_choice})"]
  state_lambda+"vs == \{values(["word(\{block_charge})"])} && (∃ next : \{bs}, ∃ y : Num, ∃ s : Num, "+
    "\{fast_plan} && \{commit_mem(words,packet_next)}(h))"
}

///|
fn commit_cases() -> Unit raise {
  let lc = commit_regs()
  let before = join_state(lc,block_checked,commit_mem(dirty,wire_bytes)).replace_all(old="vs == NIL",new="vs == \{values([lc[24]])}")
  let regs = only_registers(lc)
  let norm = [thm("st"),@equal.gsym(thm("star_assoc")),thm("star_pure_r"),@class.thm("ETA_AX")]
  let l = @lists.thm
  let w = @wasm.thm
  let y = packet_y
  let s = packet_s
  let p = "(p : \{bs})"
  let fixed = ["(if \{fast_stop} && !(\{s} == 0) { APPEND(\{p},[word(\{y})]) } else { \{p} })",
    "(if \{fast_stop} { 0 } else { \{y} })","(if \{fast_stop} { 0 } else { \{s} })"]
  let stored = [store_wire,"0","0"]
  let bind = (values : Array[String],pred : String,rest : Array[String])=>
    region("(h : \{heap}) => (\{pred} && enc_plan(\{(hand_args+values).join(",")})) && \{stars(rest,frame)}(h)")
  let actual = "MAP(enc_token_word,\{fast_ts})"
  let fixed_fp = bind(fixed,fast_choice,[fast_spans[1]])
  let emission = checked_fragment("enc_fast_fixed_arm").subst(regs+[
    (feed_words,actual),("(k : Num)","enc_passes(\{fast_ts})"),(backlog_fs,hand_fields),
    (emit_last,fast_stop),(prefix_bytes,wire_bytes),(packet_n,"\{wire_bits}+3"),(packet_x,hand_bits),
    (wire_bytes,p),(wire_carry,y),(wire_bits,s),("(fp : \{rty})",fixed_fp),
  ])
  let post = commit_exit()
  let fixed_done = seq([rw(norm),strip(),arw([l("LENGTH_MAP"),w("wasm_bool")]),exs(fixed),
    both([l("LENGTH_MAP")]+star_rules()),arw([])])
  let actual_fixed = emission.post(post,fixed_done).hide(["p : \{bs}","y : Num","s : Num"])
  let enter = seq([rw(norm),strip(),get_fact("enc_writer_target",hand_args+[cap,as_word("v19")],tac=use_hypotheses()),
    exs([p,y,s]),both([l("LENGTH_MAP")]+star_rules()),arw([w("wasm_bool")]),@int.asm_arith_tac])
  let yes = actual_fixed.pre(tm(before),enter,assuming=tm(fast_choice))
  let no_fixed = "!(\{fast_choice})"
  let fallback_fp = bind(stored,no_fixed,[block_tape])
  let fallback = checked_fragment("enc_fast_fallback").subst(regs+[
    (prefix_bytes,wire_bytes),("(r : Num)",wire_bits),(packet_x,store_joined),("(fp : \{rty})",fallback_fp),
  ])
  let size = "fast_stored_size(\{wire_bits},\{chunk})"
  let cost = have("\{block_charge} == \{size}",arw([thm("fast_cost"),@pair.thm("FST")]))
  let done = seq([rw(norm),strip(),cost,arw([w("wasm_bool")]),exs(stored),
    both([thm("enc_padded"),@equal.gsym(l("APPEND_ASSOC")),l("LENGTH_MAP")]+star_rules()),arw([])])
  let start = seq([rw(norm),strip(),get_fact("enc_fallback_nonempty",[fast_hist,xs,fast_ts,wire_bits],tac=use_hypotheses()),
    get_fact("enc_store_header",[wire_bits,wire_carry,fast_stop],tac=use_hypotheses()),cost,@tactics.undisch_tac(tm(block_room)),@tactics.undisch_tac(tm("\{block_tag} < EXP(2,\{wire_bits}+3)")),
    both(star_rules()),arw([w("wasm_bool"),thm("enc_plan")]),strip(),arw([]),@int.asm_arith_tac])
  let no = fallback.post(post,done).pre(tm(before),start,assuming=tm(no_fixed))
  let run = combine_cases(fast_choice,yes,no)
  @logic.record("enc_fast_commit_plan",@bool.gen_all(run.safe),kind="theorem")
  @logic.record("enc_fast_commit_plan_bound",@bool.gen_all(@bool.disch_all(run.term)),kind="theorem")
}
