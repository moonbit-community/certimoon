// Only a final block may write a partially filled byte. Until that
// point the preflight reserves the extra byte in the unchanged frame.

///|
let emit_last = "(last : Bool)"

///|
let emit_flush = "(\{emit_last} && !(\{wire_bits} == 0))"

///|
let emit_room = "(\{emit_flush} → LENGTH(\{wire_bytes}) < \{cap})"

///|
let emit_chunk = "(if \{emit_flush} { APPEND(\{wire_bytes},[(word(\{wire_carry}) : Word[8])]) } else { \{wire_bytes} })"

///|
fn emit_output() -> Unit raise {
  let lc = emit_regs()
  lc[7] = "wasm_bool(last)"
  lc[9] = "v9"
  lc[19] = "v19"
  lc[34] = zero
  for j in emit_temps { lc[j] = "v\{j}" }
  let vars = emit_vars+"∀ prefix : \{bs}, ∀ n : Num, ∀ x : Num, ∀ fields : \{fast_fields_ty}, ∀ last : Bool, "+fast_regs(lc)
  let req = "\{emit_ready} && enc_feed(k,ws,0,false,v19,fields) && k <= 2*LENGTH(ws)+1 && \{emit_room}"
  let pre = join_state(lc,req,emit_mem(prefix_bytes))
  lc[9] = zero
  let ready = join_state(lc,req,emit_mem(prefix_bytes))
  let arm = fast_arm()
  let fixed = @basics.dest_list(@kernel.rand(@kernel.rator(arm[arm.length()-28]))).to_array()
  let begin = fragment("fast_emit_start",vars,"rp",pre,fixed[:2].to_owned(),ready,"labs",[arw([])])
  let frame2 = region("(h : \{heap}) => \{emit_room} && \{frame}(h)")
  let last = as_word("wasm_bool(\{emit_last})")
  let looped = checked_fragment("enc_fast_emit_loop").subst([(as_word("v7"),last),("(fp : \{rty})",frame2)])
  let norm = [@equal.gsym(thm("star_assoc")),thm("star_pure_r"),@class.thm("ETA_AX")]
  let initial = seq([rw(norm),strip(),arw([]),
    exs(["(k : Num)",prefix_bytes,packet_n,packet_x,"0","false",as_word("v19"),backlog_fs]+emit_temps.map(j=>as_word("v\{j}"))),
    arw([@wasm.thm("wasm_bool")])])
  let write = begin.then_(looped.pre(tm(ready),initial))
  let focus = region(stars([emit_table],frame))
  let fin = checked_fragment("enc_fast_finish").subst([
    ("(n : Num)",wire_bits),("(x : Num)",wire_carry),(prefix_bytes,wire_bytes),
    (as_word("v9"),as_word("word(LENGTH(\{feed_words})+1)")),
    (as_word("v20"),as_word("word(LENGTH(\{feed_words}))")),
    (as_word("v33"),fast_tp),(as_word("v34"),as_word(zero)),("(fp : \{rty})",focus),
  ])
  let temps = [19]+emit_temps
  for i in temps { lc[i] = "t\{i}" }
  lc[9] = "word(LENGTH(ws)+1)"
  lc[10] = "word_add(dst,word(LENGTH(wire)))"
  lc[11] = "word(rembits)"
  lc[14] = "word(if last { 0 } else { carry })"
  let result = values(["word(if last { 0 } else { rembits })"])
  let after = state_lambda+"vs == \{result} && ("+emit_hidden(temps)+"lc == \{values(lc)} && \{emit_mem(emit_chunk)}(h))"
  let done = seq([strip(),arw([]),exs(temps.map(j=>as_word("v\{j}"))),both(star_rules()),arw([])])
  let flush = fin.post(after,done).hide(temps.map(j=>"v\{j} : Word[32]"))
  let input = @basics.strip_comb(@kernel.concl(write.safe)).1.to_array()[7]
  let enter = seq([rw(norm),strip(),arw([]),exs([feed_prev]+emit_temps.map(j=>as_word("t\{j}"))),both(star_rules()),arw([])])
  let full = write.then_(flush.pre(input,enter))
  let ops = @basics.dest_list(@logic.triple_l_terms(@kernel.concl(full.safe)).1).to_array()
  guard ops.length() == fixed.length() && ops.mapi((j,op)=>@basics.aconv(op,fixed[j])).iter().all(b=>b) else {
    raise Failure("fixed emission does not match the release arm")
  }
  @logic.record("enc_fast_emit_output",@bool.gen_all(full.safe),kind="theorem")
  @logic.record("enc_fast_emit_output_bound",@bool.gen_all(@bool.disch_all(full.term)),kind="theorem")
}
