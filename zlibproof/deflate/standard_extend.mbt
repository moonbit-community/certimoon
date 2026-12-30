// The first comparison at the current best length only rejects candidates.
// This block compares four bytes at a time when the candidate span does not
// straddle the history boundary, then finishes any remaining bytes one by one.

///|
fn chain_extend() -> Fragment raise {
  let k = "(k : Num)"
  let limit = "(limit : Num)"
  let lc = chain_registers()
  lc[11] = "word_add(src,word(i))"
  lc[10] = "temp"
  lc[9] = "index"
  lc[7] = "word(k)"
  lc[8] = "word(from)"
  lc[12] = "word(limit)"
  let args = fast_span_vars+"∀ i : Num, ∀ from : Num, ∀ limit : Num, ∀ rp : \{sassn}, "+fast_regs(lc)
  let mem = stars(fast_spans,frame)
  let req = "\{fast_bounds} && from < \{search_cur} && 1 <= limit && limit <= 258 && i+limit <= \{chunk}"
  let matched = "enc_matched(hist,xs,i,from,k)"
  let state = (extra : String)=>state_lambda+
    "vs == NIL && (∃ k : Num, ∃ temp : Word[32], ∃ index : Word[32], \{req} && \{matched} && (\{extra}) && lc == \{values(lc)} && \{mem}(h))"
  let exit_diff = state("k <= limit")
  let w = @words.thm
  let rules = [@equal.gsym(w("WORD_ADD")),thm("val_ult"),thm("val_ule"),thm("val_ugt"),thm("val_uge"),thm("wasm_bool_zero"),thm("enc_zx_eq")]

  // Extract the `block $different` body inside `chain_probes()[len-6]`'s `if`:
  // if_body = [i32.const 0, local.set 7, Block([If_fast, Loop_bytes]), ...]
  let probes = chain_probes()
  let if_ops = @basics.dest_list(@basics.strip_comb(probes[probes.length()-6]).1.to_array()[1]).to_array()
  let diff_ops = chain_body(if_ops[2])
  // diff_ops[0] = local.get 1 .. i32.or; diff_ops[len-2] = If(fast); diff_ops[len-1] = Loop(bytes)
  let fast_cond_ops = diff_ops[:diff_ops.length()-2].to_owned()
  let fast_if_body = @basics.dest_list(@basics.strip_comb(diff_ops[diff_ops.length()-2]).1.to_array()[1]).to_array()
  // fast_if_body = [prep..local.set 9, Loop([Block(ext4_ops)]), local.get 7, local.get 12, i32.ge_u, br_if 1]
  let (ext4_prep,ext4_loop_code,ext4_tail) = split_loop(
    @basics.strip_comb(diff_ops[diff_ops.length()-2]).1.to_array()[1],
  )
  let ext4_ops = chain_body(@basics.dest_list(ext4_loop_code).to_array()[0])
  let byte_ops = @basics.dest_list(@kernel.rand(diff_ops[diff_ops.length()-1])).to_array()

  // 1. 4-byte comparison loop (`$ext4`), with `local 9 == q_ptr`.
  def("enc_same_span","enc_same_span((hist : \{bs}),(from : Num),(limit : Num)) == (LENGTH(hist) <= from || from+limit <= LENGTH(hist))")
  let q_ptr = "if from < LENGTH(hist) { word_add(hp,word(from)) } else { word_add(src,word_sub(word(from),word(LENGTH(hist)))) }"
  let lc4 = lc.copy()
  lc4[9] = q_ptr
  let fast_req = "\{req} && enc_same_span(hist,from,limit)"
  let state4 = (extra : String)=>state_lambda+
    "vs == NIL && (∃ k : Num, ∃ temp : Word[32], \{fast_req} && \{matched} && (\{extra}) && lc == \{values(lc4)} && \{mem}(h))"
  let ext4_pre = join_state(lc4,"\{fast_req} && \{matched} && k <= limit && limit-k == r",mem)
  let ext4_dec = state4("k <= limit && limit-k < r")
  let ext4_done = state4("k <= limit")
  let ext4_labs = "CONS(\{ext4_done},CONS(\{ext4_dec},labs))"
  let ext4_check = seq([both(rules),val_words_tac()])
  let ext4_bail = seq([ext4_check,exs([k]),arw([thm("enc_empty_stack")])])
  let ext4_read = seq([ext4_check,both([thm("enc_same_span")]),arw([]),@int.asm_arith_tac])
  let ext4_step = seq([ext4_check,
    get_fact("enc_matched_next4",[fast_hist,xs,scan_i,"(from : Num)",k],tac=seq([arw([]),@int.asm_arith_tac])),
    exs(["\{k}+4"]),arw([thm("enc_empty_stack"),@equal.gsym(w("WORD_ADD"))]),
    val_words_tac(),@int.asm_arith_tac,
  ])
  let ext4_body = fragment("chain_ext4_body",args+"∀ k : Num, ∀ temp : Word[32], ∀ r : Num, ",
    "rp",ext4_pre,ext4_ops,ext4_done,ext4_labs,
    [@int.arith_tac,ext4_bail,ext4_read,ext4_read,@int.arith_tac,ext4_bail,@int.arith_tac,ext4_step],
    rules=["enc_window_load32","enc_src_load32_k"]+store_rules)
    .as_state().block0().hide(["k : Num","temp : Word[32]"])
  let ext4_proj = seq([rw([thm("st")]),strip(),arw([]),exs(["\{limit}-\{k}"]),
    @tactics.thenl(@tactics.conj_tac,@list.List([@int.asm_arith_tac,
      seq([exs([k,"(temp : Word[32])"]),arw([])])]))])
  let ext4_loop = ext4_body.ranked("chain_ext4","r","258",ext4_done,ext4_proj,ext4_proj)
  std_record_bound("chain_ext4",ext4_loop)

  // 2. Fast branch inside `if`: prep -> ext4_loop -> br_if 1 (k >= limit).
  // Outer labels inside `block $different`: `CONS(exit_diff, labs)`.
  // Inside `if`: `CONS(if_post, CONS(exit_diff, labs))`.
  let diff_labs = "CONS(\{exit_diff},labs)"
  let fast_pre = state("\{fast_req} && k < limit")
  let fast_after = state("k < limit")
  let fast_labs = "CONS(\{fast_after},\{diff_labs})"
  let prep_post = state4("k < limit")
  let prep = fragment("chain_ext4_prep",args,"rp",fast_pre,ext4_prep,prep_post,fast_labs,
    [seq([exs([k]),
      rw([thm("wasm_bool_zero"),thm("val_ugt"),arith("∀ a : Num, ∀ b : Num, (a > b) == (b < a)")]),
      @tactics.repeat_tac(@class.cond_cases_tac),
      val_words_tac(),arw([]),@int.asm_arith_tac])],
    rules=store_rules)
  let ext4_in = ext4_loop.subst([("(labs : List[\{sassn}])",fast_labs)])
  let ext4_enter = seq([strip(),arw([]),exs([k,"(temp : Word[32])"]),arw([]),@int.asm_arith_tac])
  let tail_check = seq([both(rules),val_words_tac()])
  let tail_done = seq([tail_check,exs([k]),arw([thm("enc_empty_stack")])])
  let tail_cont = seq([tail_check,exs([k]),arw([]),@int.asm_arith_tac])
  let tail = fragment("chain_ext4_tail",args,"rp",ext4_done,ext4_tail,fast_after,fast_labs,
    [@int.arith_tac,tail_done,tail_cont],rules=store_rules)
  let fast_yes = prep.then_(ext4_in.pre(tm(prep_post),ext4_enter)).then_(tail)

  // 3. Condition test + guarded_if for fast 4-byte path.
  let entry_vars = args+"∀ k : Num, ∀ temp : Word[32], ∀ index : Word[32], "
  let entry = join_state(lc,"\{req} && \{matched} && k < limit",mem)
  let flag = "wasm_bool(enc_same_span(hist,from,limit))"
  let cut = entry.replace_all(old="vs == NIL",new="vs == \{values([flag])}")
  let cond_tac = seq([
    rw([thm("enc_same_span"),@wasm.thm("wasm_bool"),thm("val_ule"),@equal.gsym(w("WORD_ADD"))]),
    @tactics.repeat_tac(@class.cond_cases_tac),
    @tactics.conv_tac(@words.word_reduce_conv),
    val_words_tac(),arw([]),@int.asm_arith_tac,
  ])
  let cond_frag = fragment("chain_ext4_cond",entry_vars,"rp",entry,fast_cond_ops,cut,diff_labs,[cond_tac],rules=store_rules)
  let exact_if = "st(NIL,\{values(lc)},(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{req} && \{matched} && k < limit) && \{mem}(h))"
  let fast_ok = seq([both([thm("st"),thm("wasm_bool_zero")]),strip(),arw([]),
    exs([k,"(temp : Word[32])","(index : Word[32])"]),arw([])])
  let fast_skip = seq([both([thm("st"),thm("wasm_bool_zero")]),strip(),arw([]),
    exs([k,"(temp : Word[32])","(index : Word[32])"]),arw([])])
  let fast_branch = guarded_if(fast_yes,fast_yes.skip(),exact_if,flag,fast_ok,fast_skip)
  let fast_step = cond_frag.then_(
    fast_branch.pre(tm(cut),seq([rw([thm("st"),@lists.thm("APPEND")]),strip(),arw([])])),
  )
  ignore(fast_if_body)

  // 4. Byte-by-byte tail loop (`$extend`).
  let b_pre = state("k < limit && limit-k == r")
  let b_dec = state("k < limit && limit-k < r")
  let addr = seq([rw(rules),val_words_tac(),arw([]),@int.asm_arith_tac])
  let next = (ok : Bool)=>seq([both(rules),val_words_tac(),both(rules)]+(if ok {[
    get_fact("enc_matched_next",[fast_hist,xs,scan_i,"(from : Num)",k],tac=arw([@arith.thm("ADD_SYM")])),
  ]} else {[]})+[
    exs([if ok {"\{k}+1"} else {k}]),arw([thm("enc_empty_stack")]+rules),val_words_tac(),rw(rules),arw([]),@int.asm_arith_tac,
  ])
  let b_body = fragment("chain_extend_body",args+"∀ r : Num, ","rp",b_pre,byte_ops,exit_diff,"CONS(\{b_dec},\{diff_labs})",
    [addr,addr,@int.arith_tac,next(false),@int.arith_tac,next(true),next(true)],rules=["enc_window_load","enc_chain_filter"]+store_rules)
  let b_proj = seq([strip(),arw([]),exs(["\{limit}-\{k}"]),@tactics.conj_tac,
    @tactics.first(@list.List([solve(@int.asm_arith_tac),seq([exs([k,"(temp : Word[32])","(index : Word[32])"]),arw([]),@int.asm_arith_tac])]))])
  let b_loop = b_body.ranked("chain_extend_bytes","r","258",fast_after,b_proj,b_proj)
  std_record_bound("chain_extend_bytes",b_loop)

  // 5. Wrap `fast_step ; b_loop` in `block $different`!
  let whole = fast_step.then_(b_loop).as_state().block0().hide(["k : Num","temp : Word[32]","index : Word[32]"])
  @logic.record("enc_chain_extend",@bool.gen_all(whole.safe))
  std_record_bound("chain_extend",whole)
  whole
}
