// The dynamic proposal may discard its trees, but its rejection must
// return the same scan witness and the saved word at the scratch base.

///|
fn std_retry_spec() -> FunctionSpec {
  let regs = std_scan_regs()[:9].to_owned()
  regs[1] = std_count
  let f = function_spec("std_basic_block",std_try_spec().vars,regs,28,"("+std_cached()+")",zero,frame,requires=std_ready)
  {..f,post:std_block_post(false)}
}

///|
fn std_retry_code(f : FunctionSpec) -> Fragment raise {
  let q = body_post("(\{f.post})")
  let lc = std_scan_regs()
  lc[1] = std_count
  let vars = (f.binders()+candidate_vars+["scratch : \{word_list}","labs : List[\{sassn}]"]).map(v=>"∀ \{v}, ").join("")
  let req = "\{std_ready} && \{candidate_scan} && LENGTH(\{std_scratch}) == 8192 && HD(scratch) == \{candidate_price}"
  let keep = [fast_spans[0],"arr(val(\{block_heads_ptr}),\{fast_slots})","arr(val(\{std_tree_ptr}),\{std_scratch})"]
  let bits = cell("work",327744,"HD(\{std_scratch})")
  let rest = "arr(val(\{std_tree_ptr})+4,TL(\{std_scratch}))"
  let mem = stars(controls(block_old)+fast_spans+[output(wire_bytes)]+fast_private(candidate_tape,fast_slots)+[bits,rest],frame)
  let pre = join_state(lc,req,mem)
  let arm = fast_arm()
  lc[11] = "word(\{wire_bits})"
  lc[14] = "word(\{wire_carry})"
  lc[17] = "word(10)"
  lc[33] = block_tape_ptr
  let ready = join_state(lc,req,mem)
  let one = ready.replace_all(old="vs == NIL",new="vs == \{values(["word(1)"])}")
  let loads = fragment("std_retry_loads",vars,q,pre,arm[:15].to_owned(),one,"labs",
    [seq([take_star(),both(star_rules()+[tape_address(),@wasm.thm("wasm_bool")]),@tactics.conv_tac(@words.word_reduce_conv),arw([])])],rules=store_rules).subst([])
  let parts = @basics.strip_comb(arm[15]).1.to_array()
  lc[17] = candidate_price
  lc[20] = std_count
  let next = join_state(lc,req,mem)
  let read = fragment("std_retry_tape",vars,q,ready,@basics.dest_list(parts[1]).to_array(),next,"labs",
    [seq([take_star(),arw(star_rules())])],rules=store_rules).subst([])
    .as_state().wrap_block(@kernel.rand(parts[0])).if_one(parts)
  let init = loads.then_(read.pre(tm(one),rw([thm("st"),@lists.thm("APPEND")])))
  let extra = region("(h : \{heap}) => (zfact : Bool) && LENGTH(\{fast_slots}) == 16384 && "+
    "LENGTH(\{std_scratch}) == 8192 && \{stars(keep,frame)}(h)")
  let tx = checked_fragment("enc_fast_transaction").subst(only_registers(lc)+[
    (fast_tp,as_word(block_tape_ptr)),(as_word("m2"),as_word(block_old[2])),(as_word("m3"),as_word(block_old[3])),
    ("(fp : \{rty})",extra),
  ])
  let norm = [@equal.gsym(thm("star_assoc")),thm("star_pure_r"),@class.thm("ETA_AX")]
  let enter = seq([rw(norm),strip(),get_fact("enc_std_scratch_head",[wp,std_scratch],tac=use_hypotheses()),
    get_fact("enc_dest",[wp,"64"]),take_star(),arw(star_rules()),strip(),arw([]),@int.asm_arith_tac])
  let close = (tail : Array[String])=>seq([exs([fast_rate,candidate_tape,fast_slots,std_scratch]+tail),
    @tactics.try_tac(get_fact("enc_std_fallback",plan_values,tac=use_hypotheses())),both(star_rules()),
    arw([@lists.thm("LENGTH_APPEND"),@lists.thm("LENGTH_MAP")])])
  let exit = @tactics.thenl(seq([rw(norm),strip()]),@list.List([close([nil,"0","0",as_word("m4"),as_word("m5")]),
    close([packet_next,packet_y,packet_s,as_word("word(LENGTH(\{fast_ts}))"),as_word("wasm_bool(\{fast_choice})")])]))
  let active = init.then_(tx.pre(tm(next),enter).returns(q,exit))
  let ops = std_ops("basic_block")
  let outer = @basics.strip_comb(ops[1]).1.to_array()
  let branch = active.as_state().wrap_block(@kernel.rand(outer[0])).if_one(outer,value=2)
  let mode = pre.replace_all(old="vs == NIL",new="vs == \{values(["word(2)"])}")
  let get = fragment("std_retry_mode",vars,q,pre,[ops[0]],mode,"labs",[arw([])]).subst([])
  let checked = get.then_(branch.pre(tm(mode),rw([thm("st"),@lists.thm("APPEND")])))
  let a = @basics.strip_comb(@kernel.concl(checked.safe)).1.to_array()
  let rest_ = @lists.mk_list(@list.List(ops[2:].to_owned()),@kernel.type_of(ops[0]))
  let tail = @bool.ispecl(@list.List(a[:5].to_owned()+[rest_,a[4],a[8]]),thm("sl_false_g"))
  let body = checked.then_({safe:tail,term:@logic.term_of_bound(ok_specs(),tail)})
    .hide(candidate_vars+["scratch : \{word_list}"])
  let p = body_pre("(\{f.pre})","(args : List[Value])",f.zeros())
  let entry = seq([strip(),get_fact("enc_std_scratch_head",[wp,std_scratch],tac=use_hypotheses()),
    exs([fast_ts,fast_pool,fast_slots,std_scratch]),take_star(),arw([@lists.thm("APPEND")]+star_rules())])
  body.pre(tm(p),entry).subst([("(labs : List[\{sassn}])","[\{q}]"),("(G : \{@logic.specs_ty})","\{f.scope}_spec(\{inst})")])
}
