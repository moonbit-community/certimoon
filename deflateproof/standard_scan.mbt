// The proposal pass stops immediately after tokenization. The price it
// saves and the count it returns refer to the same tape, regardless of
// what hash heads were present at entry.

///|
fn std_scan_regs() -> Array[String] {
  let regs = block_initial()
  regs[6] = "word(2)"
  regs
}

///|
fn std_scan_mem() -> String {
  stars([cell("work",327744,"saved")],block_start_mem())
}

///|
fn std_scan_result() -> String {
  let tape = tape_mem(fast_ts,fast_pool).replace_all(old=fast_tp,new=block_tape_ptr)
  let mem = stars(controls(block_old)+fast_spans+[output(wire_bytes),tape,
    "arr(val(\{block_heads_ptr}),\{fast_slots})",cell("work",327744,"word(enc_price(ts))")],frame)
  state_lambda+"∃ ts : \{token_list}, ∃ pool : \{word_list}, ∃ slots : \{word_list}, "+
    "vs == \{values(["word(LENGTH(\{fast_ts}))"])} && \{hand_scan} && "+
    "LENGTH(\{fast_ts})+LENGTH(\{fast_pool}) == 32768 && LENGTH(\{fast_slots}) == 16384 && \{mem}(h)"
}

///|
fn std_scan_spec() -> FunctionSpec {
  let before = std_scan_mem().replace_all(old=fast_pool,new=fast_tape0).replace_all(old=fast_slots,new=fast_heads0)
  let req = "(zfact : Bool) && \{block_stable} && \{fast_bounds} && val(\{wp})+360512 <= 4294967296 && \{fast_space(fast_tape0,fast_heads0)}"
  let f = function_spec("std_basic_block",fast_args+["saved"],std_scan_regs()[:9].to_owned(),28,before,zero,frame,requires=req)
  let post = std_scan_result().replace_all(old=state_lambda,new="(vs : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => (zfact : Bool) && (")+")"
  {..f,post}
}

///|
fn std_scan_code() -> Fragment raise {
  let arm = fast_arm()
  let regs = std_scan_regs()
  let result = std_scan_result()
  let vars = fast_span_vars+"∀ dst : Word[32], ∀ buf : \{bs}, ∀ work : Word[32], ∀ stop : Bool, ∀ wire : \{bs}, "+
    "∀ carry : Num, ∀ rembits : Num, ∀ pool : \{word_list}, ∀ slots : \{word_list}, "+
    ["m0","m1","m4","m5","saved"].map(m=>"∀ \{m} : Word[32], ").join("")+"∀ labs : List[\{sassn}], ∀ fp : \{rty}, "
  let input = join_state(regs,block_input,std_scan_mem())
  regs[11] = "word(\{wire_bits})"
  regs[14] = "word(\{wire_carry})"
  regs[17] = "word(10)"
  regs[30] = block_heads_ptr
  let next = join_state(regs,block_input,std_scan_mem())
  let loads = fragment("std_scan_loads",vars,result,input,arm[:12].to_owned(),next,"labs",
    [seq([take_star(),both(star_rules()),arw([])])],rules=store_rules).subst([])
  let keep = controls(block_old)+[output(wire_bytes),cell("work",327744,"saved")]
  let scan_ = checked_fragment("enc_fast_scan").subst(only_registers(regs)+[
    (fast_tp,as_word(block_tape_ptr)),(fast_heads,as_word(block_heads_ptr)),("(rp : \{sassn})",result),
    ("(fp : \{rty})",region(stars(keep,frame))),
  ])
  let prepare = seq([strip(),get_fact("enc_dest",[wp,"64"]),get_fact("enc_dest",[wp,"131136"]),
    both(star_rules()),arw([]),@int.asm_arith_tac])
  let begin = loads.then_(scan_.pre(tm(next),prepare))
  let lc = regs.copy()
  lc[9] = "word(\{chunk})"
  lc[17] = "word(enc_price(ts))"
  lc[20] = "word(LENGTH(\{fast_ts}))"
  lc[33] = block_tape_ptr
  for j in greedy_temps {lc[j]="v\{j}"}
  let tape = tape_mem(fast_ts,fast_pool).replace_all(old=fast_tp,new=block_tape_ptr)
  let frame_ = stars(keep+fast_spans+[tape,"arr(val(\{block_heads_ptr}),\{fast_slots})"],frame)
  let ok = "\{hand_scan} && LENGTH(\{fast_ts})+LENGTH(\{fast_pool}) == 32768 && LENGTH(\{fast_slots}) == 16384"
  let extra = ["ts : \{token_list}"]+greedy_temps.map(j=>"v\{j} : Word[32]")
  let pass = seq([return_value(),exs([values(["word(LENGTH(\{fast_ts}))"])]),rw([]),exs([fast_ts,fast_pool,fast_slots]),take_star(),both(star_rules()),arw([])])
  let exit = fragment("std_scan_exit",vars+extra.map(t=>"∀ \{t}, ").join(""),result,
    join_state(lc,ok,frame_),arm[23:27].to_owned(),state_lambda+"false","labs",[pass],rules=store_rules)
    .hide(["ts : \{token_list}","pool : \{word_list}","slots : \{word_list}"]+greedy_temps.map(j=>"v\{j} : Word[32]"))
  let enter = seq([strip(),@logic.subst_only("i"),exs([fast_ts,fast_pool,fast_slots]+greedy_temps.map(j=>as_word("t\{j}"))),
    both(star_rules()),arw([])])
  let prefix_ = begin.then_(exit.pre(@logic.triple_l_terms(@kernel.concl(begin.safe)).2,enter))
  let a = @basics.strip_comb(@kernel.concl(prefix_.safe)).1.to_array()
  let suffix = @lists.mk_list(@list.List(arm[27:].to_owned()),@kernel.type_of(arm[0]))
  let false_ = @bool.ispecl(@list.List(a[:5].to_owned()+[suffix,a[7],a[8]]),thm("sl_false_g"))
  let vacuous = @basics.list_mk_icomb("sl_term",@list.List(a[1:4].to_owned()+[a[7],suffix,tm("0")]))
  let term = @tactics.prove(vacuous,seq([rw(["sl_term","keep","lift","star"].map(thm))]))
  let active = prefix_.then_({safe:false_,term})
  let ops = std_ops("basic_block")
  let parts = @basics.strip_comb(ops[1]).1.to_array()
  let branch = active.as_state().wrap_block(@kernel.rand(parts[0])).if_one(parts,value=2)
  let mode = input.replace_all(old="vs == NIL",new="vs == \{values(["word(2)"])}")
  let get = fragment("std_scan_mode",vars,result,input,[ops[0]],mode,"labs",[arw([])]).subst([])
  let check = get.then_(branch.pre(tm(mode),rw([thm("st"),@lists.thm("APPEND")])))
  let b = @basics.strip_comb(@kernel.concl(check.safe)).1.to_array()
  let rest = @lists.mk_list(@list.List(ops[2:].to_owned()),@kernel.type_of(ops[0]))
  let tail = @bool.ispecl(@list.List(b[:5].to_owned()+[rest,b[4],b[8]]),thm("sl_false_g"))
  check.then_({safe:tail,term:@logic.term_of_bound(ok_specs(),tail)})
}

///|
fn prove_std_scan(f : FunctionSpec) -> (@kernel.Thm,Fragment) raise {
  let q = body_post("(\{f.post})")
  let p = body_pre("(\{f.pre})","(args : List[Value])",f.zeros())
  let extra = region("(h : \{heap}) => (zfact : Bool) && \{frame}(h)")
  let norm = [@equal.gsym(thm("star_assoc")),thm("star_pure_r"),@class.thm("ETA_AX")]
  let proof = std_scan_code().subst([
    (fast_pool,fast_tape0),(fast_slots,fast_heads0),("(fp : \{rty})",extra),
    ("(labs : List[\{sassn}])","[\{q}]"),
  ])
  let entry = seq([rw(norm),strip(),arw([@lists.thm("APPEND")]+star_rules()),@int.asm_arith_tac])
  let finish = seq([rw(norm),strip(),arw([]),exs([fast_ts,fast_pool,fast_slots]),both(star_rules()),arw([])])
  let body = proof.pre(tm(p),entry).returns(q,finish).post(q,finish).subst([("(G : \{@logic.specs_ty})","enc_spec(\{inst})")])
  let named = link_body(f,body.safe)
  let args = @basics.strip_comb(@kernel.concl(@bool.spec_all(named))).1.to_array()
  let term = @basics.strip_comb(@kernel.concl(body.term)).1.to_array()
  term[3] = args[5]
  let exact = @basics.list_mk_icomb("sl_term",@list.List(term))
  (named,{..body,term:@kernel.eq_mp(@equal.sym(beta()(exact)),body.term)})
}
