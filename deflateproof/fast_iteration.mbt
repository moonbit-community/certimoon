///|
let active_step_bill = "FST(\{fast_loop_bill})"

///|
let active_room = "\{fast_loop_position}+\{active_step_bill} <= \{cap}"

///|
let active_flag = "wasm_bool(fast_use_fixed(\{wire_bits},\{plen},\{fast_rate}))"

///|
let step_payment : Array[String] = ["word(\{plen})","word(\{active_step_bill})","word(\{chunk})"]

///|
let fast_iter_next : Array[String] = fast_loop_regs[:11].to_owned()+step_payment

///|
let step_after_words : Array[String] = ["word(\{start}+\{plen})","word(\{fast_loop_position}+\{active_step_bill})",
  "word(\{packet_y})","word(\{packet_s})","word(LENGTH(\{fast_ts}))",active_flag]

///|
let step_after_mem : String = fast_run_mem(packet_next,step_after_words,workspace_tape,fast_slots)

///|
let step_after_plan : String = "enc_plan(\{[window_data,part,framed_wire,wire_carry,wire_bits,is_end,fast_ts,packet_next,packet_y,packet_s].join(",")})"

///|
let step_after : String = state_lambda+"vs == NIL && (∃ ts : \{token_list}, ∃ tape : \{word_list}, ∃ slots : \{word_list}, "+
  "∃ next : \{bs}, ∃ y : Num, ∃ s : Num, lc == \{values(fast_iter_next)} && (\{fast_step_req}) && "+
  "\{active_room} && \{step_after_plan} && \{fast_space(workspace_tape,fast_slots)} && \{step_after_mem}(h))"

///|
fn fast_step_calls(funcs : Array[FunctionSpec]) -> Array[(Int,Array[String])] raise {
  let fp = region(fast_loop_mem)
  let p = (x : String)=>(role("pointer").ordinal,[inst,x,fast_step_req,fp])
  let words = fast_loop_words.map(as_word)
  [(role("size").ordinal,[inst,xs,fast_step_req,fp]),
    (role("history_ptr").ordinal,[inst,hp,seed_len,src,start,fast_step_req,fp]),
    (role("history_size").ordinal,[inst,seed_len,start,fast_step_req,fp]),p(src),p(dst),
    (pick(funcs,"fast_encode_block").ordinal,[inst,active_ptr,window_data,here,part,dst,buf,wp,is_end,framed_wire,
      wire_carry,wire_bits,before_tape,before_heads,words[0],words[1],words[4],words[5],fast_step_req,
      region("star(\{fast_unused},\{frame})")])]
}

///|
fn active_progress() -> @tactics.Tactic raise {
  get_fact("enc_stream_progress",fast_loop_args,tac=use_hypotheses())
}

///|
fn active_borrow() -> @tactics.Tactic raise {
  seq([active_progress(),get_fact("enc_active_span",active_span_args,tac=use_hypotheses()),
    @tactics.undisch_then(tm("\{source} == APPEND(\{lead},\{xs})"),_=>@tactics.all_tac)])
}

///|
fn active_open() -> @tactics.Tactic raise {
  seq([active_progress(),get_fact("enc_sub",[source_len,start]),@tactics.pop_assum(t=>rw([t])),
    have("\{source_len}-\{start} == \{rank}",@int.asm_arith_tac),
    @tactics.pop_assum(t=>rw([t])),@int.asm_arith_tac])
}

///|
fn active_enter() -> @tactics.Tactic raise {
  let parts = @bool.conjuncts_rule(at("enc_partition",[xs])).to_array()
  seq([rw([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))]),active_borrow(),get_fact("enc_window_history",[fast_seed_bytes,lead],tac=use_hypotheses()),
    get_fact("enc_sub",[cap,fast_loop_position]),@tactics.assume_tac(parts[1]),
    take_star(),arw([]),rw(star_rules()),rw([@equal.gsym(@words.thm("VAL_EQ")),@wasm.thm("wasm_bool")]),
    val_words_tac(),arw([])])
}

///|
fn fast_iteration(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm]) -> (@kernel.Thm,Array[Cut]) raise {
  let f = pick(funcs,"fast_blocks")
  let (_,ops,_) = split_loop(@wasm.code_of_wat(role("blocks").wat))
  let q = body_post("(\{f.post})")
  let dec = fast_step_state("< \{rank}")
  let vars = (f.binders()+fast_step_vars.map(typed)+["r : Num"]).map(v=>"∀ \{v}, ").join("")
  let exact = join_state(fast_loop_regs,fast_step_req,fast_loop_mem)
  let t = tm(module_vars+vars+
    "sl_triple_g(enc_spec(inst),fs,tabs,inst,\{q},\{exact},(ops : List[B_e]),\{fast_run_exit},[\{dec},\{q}])")
  let body = @kernel.vsubst(@list.List([(ops,tm("(ops : List[B_e])"))]),t)
  let regs = (k : Int)=>{
    let lc = fast_loop_regs.copy()
    lc[13] = "word(\{chunk})"
    if k>0 { lc[11] = "word(\{plen})" }
    lc
  }
  let below = (k : Int)=>held(k).map(x=>x.replace_all(old=hn,new=seed_len))
  let history = seq([active_progress(),rw([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))]),@int.asm_arith_tac])
  let steps = cuts(funcs,specs,body,"fast_iteration",@basics.dest_list(ops).to_array(),fast_step_calls(funcs),
    regs,below,[[active_open()],[history],[history],[],[],[active_enter()],active_close()],{6:[step_after]},rules=[@class.thm("ETA_AX")])
  (chain(body,steps),steps)
}

///|
fn active_close() -> Array[@tactics.Tactic] raise {
  let l = @lists.thm
  let sum = @equal.gsym(@words.thm("WORD_ADD"))
  let unrank = @tactics.undisch_then(tm("\{chunk} == \{rank}"),t=>both([@equal.sym(t)]))
  let sign = (yes : Bool)=>seq([get_fact("enc_sign",[active_room,active_step_bill]),@tactics.pop_assum(t=>both([t])),
    @tactics.undisch_then(tm(if yes {active_room} else {"!(\{active_room})"}),t=>
      seq([both([t]),@tactics.assume_tac(t)])),@logic.split_conjs(),active_borrow(),unrank])
  let fail = seq([return_value(),sign(false),
    have("!(\{fast_run_limit} <= \{cap})",seq([@tactics.disch_tac,
      get_fact("enc_stream_preflight",fast_loop_args+[fast_ts,origin,"0",cap],tac=seq([rw([@arith.thm("ADD_CLAUSES")]),use_hypotheses()])),
      both([l("LENGTH_APPEND")]),@int.asm_arith_tac])),
    exs([values([full])]),arw([]),exs(["false",wire_bytes,start,workspace_tape,fast_slots]+fast_loop_words[2:].to_owned().map(as_word)),
    take_star(),arw([]),rw([@equal.gsym(l("LENGTH_EQ_NIL"))]+star_rules())])
  let ok = seq([sign(true),exs([fast_ts,workspace_tape,fast_slots,packet_next,packet_y,packet_s]),
    take_star(),arw([sum]),rw([@equal.gsym(l("LENGTH_EQ_NIL"))]+star_rules())])
  let more = active_advance(false)
  let end = active_advance(true)
  [fail,ok,more,end]
}

///|
fn active_advance(done : Bool) -> @tactics.Tactic raise {
  let ts = "(ts' : \{token_list})"
  let tape = "(tape' : \{word_list})"
  let slots = "(slots' : \{word_list})"
  let out = fast_wire_out
  let cost = active_step_bill.replace_all(old=fast_ts,new=ts)
  let extra = step_after_words[4:].to_owned().map(x=>as_word(x.replace_all(old=fast_ts,new=ts)))
  let ctx = [window_data,part,framed_wire,wire_carry,wire_bits,is_end,ts,packet_next,packet_y,packet_s]
  let state = fast_loop_args+[ts,out,packet_y,packet_s]
  let sum = @equal.gsym(@words.thm("WORD_ADD"))
  let at_end = if done {is_end} else {"!(\{is_end})"}
  let fields = if done {
    ["true",out,source_len,tape,slots,as_word(zero),as_word(zero)]+extra
  } else {
    [lnext,rest,out,packet_y,packet_s,tape,slots]+extra
  }
  let open_ = seq([active_progress(),@tactics.undisch_then(tm("\{source} == APPEND(\{lead},\{xs})"),_=>@tactics.all_tac),
    @tactics.assume_tac(@bool.conjuncts_rule(at("enc_partition",[xs])).to_array()[1]),
    get_fact("enc_plan_header",fast_loop_call[:6].to_owned()+[ts,packet_next,packet_y,packet_s,head],tac=use_hypotheses()),get_fact("enc_plan_bound",ctx,tac=use_hypotheses()),
    get_fact("enc_test",[source_len,"\{start}+\{plen}"]),@tactics.pop_assum(t=>both([t,sum])),
    have(at_end,@int.asm_arith_tac),
    get_fact(if done {"enc_stream_final"} else {"enc_stream_next"},state,tac=use_hypotheses()),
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
