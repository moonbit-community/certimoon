///|
fn BlockLoop::cost(m : BlockLoop) -> String {
  "FST(fast_cost(\{is_end},\{wire_bits},\{plen},\{m.stream.rate}))"
}

///|
fn BlockLoop::room(m : BlockLoop) -> String {
  "\{fast_loop_position}+\{m.cost()} <= \{cap}"
}

///|
fn BlockLoop::last_words(m : BlockLoop) -> Array[String] {
  if m.standard {["tcount","btag"]} else {
    ["word(LENGTH(\{fast_ts}))","wasm_bool(fast_use_fixed(\{wire_bits},\{plen},\{fast_rate}))"]
  }
}

///|
fn BlockLoop::after(m : BlockLoop) -> String {
  let lc = m.regs[:11].to_owned()+["word(\{plen})","word(\{m.cost()})","word(\{chunk})"]
  let words = ["word(\{start}+\{plen})","word(\{fast_loop_position}+\{m.cost()})","word(\{packet_y})","word(\{packet_s})"]+m.last_words()
  let mem = if m.standard {
    stars([fast_pair,output(packet_next)]+controls(words)+std_private(workspace_tape,fast_slots,std_links,std_scratch),frame)
  } else {fast_run_mem(packet_next,words,workspace_tape,fast_slots)}
  let plan = m.stream.step.replace_all(old=wire_bytes,new=framed_wire)
  let bound = if m.standard {std_space(workspace_tape,fast_slots,std_links,std_scratch)} else {fast_space(workspace_tape,fast_slots)}
  let exists = if m.standard {std_block_exists} else {
    "∃ ts : \{token_list}, ∃ tape : \{word_list}, ∃ slots : \{word_list}, ∃ next : \{bs}, ∃ y : Num, ∃ s : Num, "
  }
  state_lambda+"vs == NIL && (\{exists}lc == \{values(lc)} && (\{m.step}) && \{m.room()} && \{plan} && \{bound} && \{mem}(h))"
}

///|
fn BlockLoop::step_calls(m : BlockLoop,funcs : Array[FunctionSpec]) -> Array[(Int,Array[String])] raise {
  let fp = region(m.mem)
  let p = (x : String)=>(pick(funcs,"pointer").ordinal,[inst,x,m.step,fp])
  let words = fast_loop_words.map(as_word)
  [(pick(funcs,"size").ordinal,[inst,xs,m.step,fp]),
    (pick(funcs,"history_ptr").ordinal,[inst,hp,seed_len,src,start,m.step,fp]),
    (pick(funcs,"history_size").ordinal,[inst,seed_len,start,m.step,fp]),p(src),p(dst),
    (pick(funcs,m.name+"encode_block").ordinal,[inst,active_ptr,window_data,here,part,dst,buf,wp,is_end,framed_wire,
      wire_carry,wire_bits,before_tape,before_heads,words[0],words[1],words[4],words[5],m.step]+(if m.standard {[before_links,before_scratch]} else {[]})+[
      region("star(\{fast_unused},\{frame})")])]
}

///|
fn active_progress(m : BlockLoop) -> @tactics.Tactic raise {
  get_fact(m.stream.tag+"stream_progress",fast_loop_args,tac=use_hypotheses())
}

///|
fn active_borrow(m : BlockLoop) -> @tactics.Tactic raise {
  seq([active_progress(m),get_fact("enc_active_span",active_span_args,tac=use_hypotheses()),
    @tactics.undisch_then(tm("\{source} == APPEND(\{lead},\{xs})"),_=>@tactics.all_tac)])
}

///|
fn active_open(m : BlockLoop) -> @tactics.Tactic raise {
  seq([active_progress(m),get_fact("enc_sub",[source_len,start]),@tactics.pop_assum(t=>rw([t])),
    have("\{source_len}-\{start} == \{rank}",@int.asm_arith_tac),
    @tactics.pop_assum(t=>rw([t])),@int.asm_arith_tac])
}

///|
fn active_enter(m : BlockLoop) -> @tactics.Tactic raise {
  let parts = @bool.conjuncts_rule(at("enc_partition",[xs])).to_array()
  seq([rw([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))]),active_borrow(m),get_fact("enc_window_history",[fast_seed_bytes,lead],tac=use_hypotheses()),
    get_fact("enc_sub",[cap,fast_loop_position]),@tactics.assume_tac(parts[1]),
    take_star(),arw([]),rw(star_rules()),rw([@equal.gsym(@words.thm("VAL_EQ")),@wasm.thm("wasm_bool")]),
    val_words_tac(),arw([])])
}

///|
fn fast_iteration(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm],m : BlockLoop) -> (@kernel.Thm,Array[Cut]) raise {
  let f = pick(funcs,m.name+"blocks")
  let (_,ops,_) = split_loop(@wasm.code_of_wat(role("blocks").wat))
  let q = body_post("(\{f.post})")
  let dec = m.state("< \{rank}")
  let vars = (f.binders()+m.vars.map(typed)+["r : Num"]).map(v=>"∀ \{v}, ").join("")
  let exact = join_state(m.regs,m.step,m.mem)
  let t = tm(module_vars+vars+
    "sl_triple_g(\{f.scope}_spec(inst),fs,tabs,inst,\{q},\{exact},(ops : List[B_e]),\{m.exit},[\{dec},\{q}])")
  let body = @kernel.vsubst(@list.List([(ops,tm("(ops : List[B_e])"))]),t)
  let regs = (k : Int)=>{
    let lc = m.regs.copy()
    lc[13] = "word(\{chunk})"
    if k>0 { lc[11] = "word(\{plen})" }
    lc
  }
  let below = (k : Int)=>held(k).map(x=>x.replace_all(old=hn,new=seed_len))
  let history = seq([active_progress(m),rw([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))]),@int.asm_arith_tac])
  let steps = cuts(funcs,specs,body,m.name+"iteration",@basics.dest_list(ops).to_array(),m.step_calls(funcs),
    regs,below,[[active_open(m)],[history],[history],[],[],[active_enter(m)],active_close(m)],{6:[m.after()]},rules=[@class.thm("ETA_AX")])
  (chain(body,steps),steps)
}

///|
fn active_close(m : BlockLoop) -> Array[@tactics.Tactic] raise {
  let l = @lists.thm
  let sum = @equal.gsym(@words.thm("WORD_ADD"))
  let unrank = @tactics.undisch_then(tm("\{chunk} == \{rank}"),t=>both([@equal.sym(t)]))
  let sign = (yes : Bool)=>seq([get_fact("enc_sign",[m.room(),m.cost()]),@tactics.pop_assum(t=>both([t])),
    @tactics.undisch_then(tm(if yes {m.room()} else {"!(\{m.room()})"}),t=>
      seq([both([t]),@tactics.assume_tac(t)])),@logic.split_conjs(),active_borrow(m),unrank])
  let fail = seq([return_value(),sign(false),
    have("!(\{fast_run_limit} <= \{cap})",seq([@tactics.disch_tac,
      get_fact(m.stream.tag+"stream_preflight",fast_loop_args+[m.stream.witness,origin,"0",cap],tac=seq([rw([@arith.thm("ADD_CLAUSES")]),use_hypotheses()])),
      both([l("LENGTH_APPEND")]),@int.asm_arith_tac])),
    exs([values([full])]),arw([]),exs(["false",wire_bytes,start,workspace_tape,fast_slots]+fast_loop_words[2:].to_owned().map(as_word)+(if m.standard {[std_links,std_scratch]} else {[]})),
    take_star(),arw([]),rw([@equal.gsym(l("LENGTH_EQ_NIL"))]+star_rules())])
  let items = if m.standard {
    [std_rate,workspace_tape,fast_slots,std_links,std_scratch,packet_next,packet_y,packet_s,as_word("tcount"),as_word("btag")]
  } else {[fast_ts,workspace_tape,fast_slots,packet_next,packet_y,packet_s]}
  let ok = seq([sign(true),exs(items),
    take_star(),arw([sum]),rw([@equal.gsym(l("LENGTH_EQ_NIL"))]+star_rules())])
  let more = active_advance(m,false)
  let end = active_advance(m,true)
  [fail,ok,more,end]
}

///|
fn active_advance(m : BlockLoop,done : Bool) -> @tactics.Tactic raise {
  let ts = if m.standard {"(rate' : Num)"} else {"(ts' : \{token_list})"}
  let tape = "(tape' : \{word_list})"
  let slots = "(slots' : \{word_list})"
  let out = fast_wire_out
  let cost = m.cost().replace_all(old=m.stream.witness,new=ts)
  let scratch = if m.standard {["(links' : \{word_list})","(scratch' : \{word_list})"]} else {[]}
  let extra = if m.standard {[as_word("tcount"),as_word("btag")]} else {
    m.last_words().map(x=>as_word(x.replace_all(old=fast_ts,new=ts)))
  }
  let ctx = [window_data,part,framed_wire,wire_carry,wire_bits,is_end,ts,packet_next,packet_y,packet_s]
  let state = fast_loop_args+[ts,out,packet_y,packet_s]
  let sum = @equal.gsym(@words.thm("WORD_ADD"))
  let at_end = if done {is_end} else {"!(\{is_end})"}
  let fields = if done {
    ["true",out,source_len,tape,slots,as_word(zero),as_word(zero)]+extra+scratch
  } else {
    [lnext,rest,out,packet_y,packet_s,tape,slots]+scratch+extra
  }
  let open_ = seq([active_progress(m),@tactics.undisch_then(tm("\{source} == APPEND(\{lead},\{xs})"),_=>@tactics.all_tac),
    @tactics.assume_tac(@bool.conjuncts_rule(at("enc_partition",[xs])).to_array()[1]),
    get_fact(m.stream.tag+"plan_header",fast_loop_call[:6].to_owned()+[ts,packet_next,packet_y,packet_s,head],tac=use_hypotheses()),get_fact(m.stream.tag+"plan_bound",ctx,tac=use_hypotheses()),
    get_fact("enc_test",[source_len,"\{start}+\{plen}"]),@tactics.pop_assum(t=>both([t,sum])),
    have(at_end,@int.asm_arith_tac),
    get_fact(if done {m.stream.tag+"stream_final"} else {m.stream.tag+"stream_next"},state,tac=use_hypotheses()),
    have("LENGTH(\{fast_run_out}) == \{fast_loop_position}+\{cost}",seq([@tactics.undisch_then(tm("\{packet_next} == \{fast_run_out}"),t=>rw([@equal.sym(t)])),use_hypotheses()])),
    have("\{fast_run_size} <= \{cap}",@int.asm_arith_tac)])
  let branch = if done {seq([have("\{source_len} == \{start}+\{plen}",@int.asm_arith_tac),
    @tactics.undisch_then(tm("\{packet_s} == 0"),t=>@tactics.subst_all_tac(t)),
    @tactics.undisch_then(tm("\{packet_y} == 0"),t=>@tactics.subst_all_tac(t))])} else {
    seq([exs(["(NIL : List[Value])","(NIL : List[Value])"]),rw([@lists.thm("APPEND")]),
      have("LENGTH(\{rest}) < \{rank}",@int.asm_arith_tac)])
  }
  seq([open_,branch,@tactics.undisch_then(tm("\{chunk} == \{rank}"),t=>both([@equal.sym(t)])),exs(fields),take_star(),arw([@lists.thm("LENGTH_APPEND"),sum]),rw(star_rules())])
}
