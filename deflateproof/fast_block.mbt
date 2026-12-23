// The entire active arm borrows two immutable spans and the output.
// On either return the table contents are private, but both scratch
// regions have their full original extent.

///|
let block_tape_ptr = "word_add(\{wp},word(64))"

///|
let block_heads_ptr = "word_add(\{wp},word(131136))"

///|
let block_old : Array[String] = ["m0","m1","word(\{wire_carry})","word(\{wire_bits})","m4","m5"]

///|
let block_stable = "\{dest_bounds} && LENGTH(\{wire_bytes}) <= \{cap} && \{wire_bits} < 8 && \{wire_carry} < EXP(2,\{wire_bits})"

///|
let block_input : String = "\{block_stable} && \{fast_bounds} && val(\{wp})+196672 <= 4294967296 && "+
  "LENGTH(\{fast_pool}) == 32768 && LENGTH(\{fast_slots}) == 16384"

///|
fn block_initial() -> Array[String] {
  [hp,"word(\{fast_hlen})",src,"word(\{chunk})",block_target,"word(\{transaction_space})","word(1)","wasm_bool(\{fast_stop})",wp]+Array::make(28,zero)
}

///|
fn block_start_mem() -> String {
  stars(controls(block_old)+fast_spans+[output(wire_bytes),"arr(val(\{block_tape_ptr}),\{fast_pool})",
    "arr(val(\{block_heads_ptr}),\{fast_slots})"],frame)
}

///|
fn block_scratch() -> String {
  region("(h : \{heap}) => LENGTH(\{fast_slots}) == 16384 && "+stars([fast_spans[0],"arr(val(\{block_heads_ptr}),\{fast_slots})"],frame)+"(h)")
}

///|
fn block_answer() -> String {
  let inner = transaction_exit().replace_all(old=fast_tp,new=block_tape_ptr)
    .replace_all(old=as_word("m2"),new=as_word(block_old[2]))
    .replace_all(old=as_word("m3"),new=as_word(block_old[3]))
    .replace_all(old=frame,new="(\{block_scratch()})(gs,ms)")
  state_lambda+"∃ slots : \{word_list}, (\{inner})(vs,lc,gs,ms,h)"
}

///|
fn tape_address() -> @kernel.Thm raise {
  let neg = @words.word_rule(tm("word_sub(\{wp},(k : Word[32])) == word_add(work,word_neg(k))"))
  @tactics.prove(tm("word_sub(\{wp},word(4294967232)) == word_add(work,word(64))"),
    seq([rw([@bool.gen_all(neg)]),@tactics.conv_tac(@words.word_reduce_conv),rw([])]))
}

///|
fn block_active() -> Unit raise {
  let regs = block_initial()
  let rp = block_answer()
  let lc = regs.copy()
  lc[9] = "word(\{chunk})"
  lc[30] = block_heads_ptr
  for i in greedy_temps { lc[i] = "v\{i}" }
  let tx = checked_fragment("enc_fast_transaction").subst(only_registers(lc)+[
    (fast_tp,as_word(block_tape_ptr)),(as_word("m2"),as_word(block_old[2])),(as_word("m3"),as_word(block_old[3])),
    ("(fp : \{rty})",block_scratch()),
  ])
  let tail = tx.returns(rp,seq([gen(),@tactics.disch_tac,exs([fast_slots]),arw([])]))
    .hide(["ts : \{token_list}","pool : \{word_list}","slots : \{word_list}"]+greedy_temps.map(j=>"v\{j} : Word[32]"))
  regs[11] = "word(\{wire_bits})"
  regs[14] = "word(\{wire_carry})"
  regs[17] = "word(10)"
  regs[33] = block_tape_ptr
  regs[30] = block_heads_ptr
  let extra = region("(h : \{heap}) => (\{block_stable}) && "+
    stars(controls(block_old)+[output(wire_bytes)],frame)+"(h)")
  let scan_ = checked_fragment("enc_fast_scan").subst(only_registers(regs)+[
    (fast_tp,as_word(block_tape_ptr)),(fast_heads,as_word(block_heads_ptr)),
    ("(rp : \{sassn})",rp),("(fp : \{rty})",extra),
  ])
  let norm = [@equal.gsym(thm("star_assoc")),thm("star_pure_r"),@class.thm("ETA_AX")]
  let after = @basics.strip_comb(@kernel.concl(scan_.safe)).1.to_array()[7]
  let enter = seq([rw(norm+[thm("st")]),strip(),@logic.subst_only("i"),exs([fast_ts,fast_pool,fast_slots]+greedy_temps.map(j=>as_word("t\{j}"))),
    both(star_rules()),arw([])])
  let mem = block_start_mem()
  let input = join_state(block_initial(),block_input,mem)
  let next = join_state(regs,block_input,mem)
  let vars = fast_span_vars+"∀ dst : Word[32], ∀ buf : \{bs}, ∀ work : Word[32], ∀ stop : Bool, ∀ wire : \{bs}, "+
    "∀ carry : Num, ∀ rembits : Num, ∀ pool : \{word_list}, ∀ slots : \{word_list}, "+
    ["m0","m1","m4","m5"].map(m=>"∀ \{m} : Word[32], ").join("")+"∀ labs : List[\{sassn}], ∀ fp : \{rty}, "
  let arm = fast_arm()
  regs[30] = zero
  let loaded = join_state(regs,block_input,mem)
  let pushed = loaded.replace_all(old="vs == NIL",new="vs == \{values([zero])}")
  let init = fragment("fast_block_loads",vars,rp,input,arm[:15].to_owned(),pushed,"labs",
    [seq([take_star(),both(star_rules()+[tape_address(),@wasm.thm("wasm_bool")]),@tactics.conv_tac(@words.word_reduce_conv),arw([])])],rules=store_rules).subst([])
  let prepare = seq([rw(norm),strip(),get_fact("enc_dest",[wp,"64"]),get_fact("enc_dest",[wp,"131136"]),
    both(star_rules()),arw([]),@int.asm_arith_tac])
  let setup = fragment("fast_block_heads",vars,rp,loaded,fast_scan_arm()[:4].to_owned(),next,"labs",[arw([])]).subst([])
  let parts = @basics.strip_comb(arm[15]).1.to_array()
  let scan_arm = setup.then_(scan_.pre(tm(next),prepare)).as_state().wrap_block(@kernel.rand(parts[0])).if_zero(parts)
  let full = init.then_(scan_arm.pre(tm(pushed),rw([thm("st"),@lists.thm("APPEND")]))).then_(tail.pre(after,enter))
  let ops = @basics.dest_list(@logic.triple_l_terms(@kernel.concl(full.safe)).1).to_array()
  guard ops.length() == arm.length() && ops.mapi((j,op)=>@basics.aconv(op,arm[j])).iter().all(b=>b) else {
    raise Failure("active encoder proof does not match release arm")
  }
  @logic.record("enc_fast_block_active",@bool.gen_all(full.safe),kind="theorem")
  @logic.record("enc_fast_block_active_bound",@bool.gen_all(@bool.disch_all(full.term)),kind="theorem")
  fast_block_code(full,vars,input)
}

///|
/// The active arm always returns. The Store suffix of the same native
/// function is trivially safe on the impossible fallthrough.
fn fast_block_code(run : Fragment,vars : String,input : String) -> Unit raise {
  let ops = @basics.dest_list(@wasm.code_of_wat(role("basic_block").wat)).to_array()
  let parts = @basics.strip_comb(ops[1]).1.to_array()
  let branch = run.as_state().wrap_block(@kernel.rand(parts[0])).if_one(parts)
  let mode = input.replace_all(old="vs == NIL",new="vs == \{values(["word(1)"])}")
  let get = fragment("fast_block_mode",vars,block_answer(),input,[ops[0]],mode,"labs",[arw([])]).subst([])
  let active = get.then_(branch.pre(tm(mode),rw([thm("st"),@lists.thm("APPEND")])))
  let a = @basics.strip_comb(@kernel.concl(active.safe)).1.to_array()
  let code = @lists.mk_list(@list.List(ops[2:].to_owned()),@kernel.type_of(ops[0]))
  let tail = @bool.ispecl(@list.List(a[:5].to_owned()+[code,a[4],a[8]]),thm("sl_false_g"))
  let body = active.then_({safe:tail,term:@logic.term_of_bound(ok_specs(),tail)})
  @logic.record("enc_encode_block_fast",@bool.gen_all(body.safe),kind="theorem")
  @logic.record("enc_encode_block_fast_bound",@bool.gen_all(@bool.disch_all(body.term)),kind="theorem")
}
