// Common invariant at the entry to blocks, including the empty source.
// Wire excludes the frame header, which is accounted for separately by h.

///|
let fast_loop_args : Array[String] = [fast_seed_bytes,source,lead,xs,wire_bytes,wire_carry,wire_bits]

///|
let fast_loop_vars : String = "∀ seed : \{bs}, ∀ input : \{bs}, ∀ lead : \{bs}, ∀ xs : \{bs}, "+
  "∀ wire : \{bs}, ∀ carry : Num, ∀ rembits : Num, "

///|
let fast_loop_pre = "enc_stream(\{fast_loop_args.join(",")})"

///|
let fast_loop_call : Array[String] = [window_data,part,wire_bytes,wire_carry,wire_bits,is_end,fast_ts,packet_next,packet_y,packet_s]

///|
let fast_loop_step = "enc_plan(\{fast_loop_call.join(",")})"

///|
let fast_loop_more : Array[String] = [fast_seed_bytes,source,lnext,rest,packet_next,packet_y,packet_s]

///|
let fast_loop_post = "enc_stream(\{fast_loop_more.join(",")})"


///|
fn use_hypotheses() -> @tactics.Tactic {
  seq([@tactics.repeat_tac(@tactics.conj_tac),@tactics.first_assum(t=>@tactics.accept_tac(t))])
}

///|
/// Fast derives the bill from the token witness. For Standard the
/// preflight supplies the price of the winning representation.
priv struct BlockStream {
  tag : String
  wire : String
  pre : String
  post : String
  step : String
  args : Array[String]
  witness : String
  binder : String
  rate : String
  open_ : String
}

///|
fn block_stream(standard : Bool) -> BlockStream {
  if standard {
    let args = fast_loop_call.map(x=>if x == fast_ts {std_rate} else {x})
    {
      tag:"enc_std_",wire:"standard_wire",args,witness:std_rate,binder:"∀ rate : Num, ",rate:std_rate,open_:std_open,
      pre:"enc_std_stream(\{fast_loop_args.join(",")})",post:"enc_std_stream(\{fast_loop_more.join(",")})",
      step:"enc_std_plan(\{args.join(",")})",
    }
  } else {
    {
      tag:"enc_",wire:"fast_wire",args:fast_loop_call,witness:fast_ts,binder:"∀ ts : \{token_list}, ",rate:fast_rate,open_:wire_open,
      pre:fast_loop_pre,post:fast_loop_post,step:fast_loop_step,
    }
  }
}

///|
fn stream_rules(standard~ : Bool = false) -> Unit raise {
  let m = block_stream(standard)
  let l = @lists.thm
  let a = @arith.thm
  let paid = "enc_budget(input,xs,0,LENGTH(wire),rembits)"
  let hist_ok = "(!(\{start} == 0) → 32768 <= \{start})"
  let before = "input == APPEND(lead,xs) && \{hist_ok} && carry < EXP(2,rembits) && \{paid} && \{m.open_}"
  def("\{m.tag}stream","\{m.pre} == (\{before})")
  let _ = lemma("\{m.tag}stream_init","∀ seed : \{bs}, ∀ input : \{bs}, \{m.tag}stream(seed,input,NIL,input,NIL,0,0)",
    seq([rw([thm("\{m.tag}stream"),thm("enc_budget_init"),thm("\{m.tag}prefix_empty"),l("APPEND"),l("LENGTH")]),calc(),rw([])]))
  if !standard {
    let _ = lemma("enc_stream_part","∀ input : \{bs}, ∀ lead : \{bs}, ∀ xs : \{bs}, input == APPEND(lead,xs) → "+
      "input == APPEND(\{lnext},\{rest}) && LENGTH(\{lnext}) <= LENGTH(input) && "+
      "(\{is_end} → input == \{lnext}) && (!(\{is_end}) → 32768 <= LENGTH(\{lnext}) && LENGTH(\{rest}) < \{chunk})",
      seq([gen(),@tactics.disch_tac,@class.asm_cases_tac(tm("\{chunk} > 32768")),
        arw([thm("enc_part"),thm("enc_rest"),@equal.gsym(l("APPEND_ASSOC")),thm("bulk_join"),l("APPEND_NIL"),
          l("LENGTH_APPEND"),thm("length_drop"),a("LE_REFL")]),
        @tactics.try_tac(solve(@int.asm_arith_tac)),
        have("32768 <= \{chunk}",@int.asm_arith_tac),asimp([thm("length_take")]),@int.asm_arith_tac]))
  }
  let qty = "LENGTH(\{wire_bytes})"
  let bill = "FST(fast_cost(\{is_end},\{wire_bits},\{plen},\{m.rate}))"
  let overhead = "(overhead : Num)"
  let extra = m.binder+"∀ next : \{bs}, ∀ y : Num, ∀ s : Num, "
  let limit = "deflate_bound(\{source_len},\{overhead})"
  let _ = lemma("\{m.tag}stream_preflight",fast_loop_vars+m.binder+"∀ h : Num, ∀ trailer : Num, ∀ cap : Num, "+
    "\{m.pre} && deflate_bound(\{source_len},h+trailer) <= cap → "+
    "\{bill} <= cap-(h+\{qty}) && trailer <= cap-(h+\{qty}+\{bill})",
    seq([rw([thm("\{m.tag}stream")]),strip(),
      get_fact("enc_budget_step",[source,xs,"0",qty,wire_bits,m.rate,"(trailer : Num)"],tac=use_hypotheses()),
      both([thm("store_bound_extra")]),@int.asm_arith_tac]),kind="theorem")
  let _ = lemma("\{m.tag}stream_charge",fast_loop_vars+extra+"∀ overhead : Num, "+
    "\{m.pre} && \{m.step} → LENGTH(next)+overhead <= \{limit} && "+
    "(!(\{is_end}) → enc_budget(input,\{rest},0,LENGTH(next),s))",
    seq([gen(),rw([thm("\{m.tag}stream")]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      get_fact("\{m.tag}plan_bound",m.args,tac=use_hypotheses()),
      @tactics.mp_tac(at("enc_budget_step",[source,xs,"0",qty,wire_bits,m.rate,overhead])),
      @tactics.thenl(@tactics.ants_tac,@list.List([use_hypotheses(),
        seq([@class.asm_cases_tac(tm(is_end)),arw([a("ADD_CLAUSES")]),strip(),arw([])])]))]))
}

///|
fn stream_progress(standard~ : Bool = false) -> Unit raise {
  let m = block_stream(standard)
  let vars = fast_loop_vars+m.binder+"∀ next : \{bs}, ∀ y : Num, ∀ s : Num, "
  let params = fast_loop_args+[m.witness,packet_next,packet_y,packet_s]
  let ctx = m.args+[fast_seed_bytes,source,lead,scan_past]
  let facts = seq([gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
    get_fact("\{m.tag}stream_charge",params+["0"],tac=use_hypotheses()),
    get_fact("\{m.tag}plan_bound",m.args,tac=use_hypotheses()),
    @tactics.undisch_then(tm(m.pre),t=>@tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("\{m.tag}stream")]))(t))),
    get_fact("enc_stream_part",[source,lead,xs],tac=use_hypotheses()),
    get_fact("enc_window_history",[fast_seed_bytes,lead],tac=use_hypotheses())])
  let assume_if = (cond : String,concl : String)=>@tactics.undisch_then(tm("(\{cond}) → \{concl}"),t=>
    seq([@tactics.mp_tac(t),@tactics.thenl(@tactics.ants_tac,@list.List([
      @tactics.first_assum(h=>@tactics.accept_tac(h)),@tactics.disch_then(h=>@tactics.strip_assume_tac(h))]))]))
  let more = "!(\{is_end})"
  let req = "\{m.pre} && \{m.step}"
  let _ = lemma("\{m.tag}stream_next",vars+"\{req} && \{more} → "+
    "\{m.post} && LENGTH(\{rest}) < \{chunk}",
    seq([facts,assume_if(more,"32768 <= LENGTH(\{lnext}) && LENGTH(\{rest}) < \{chunk}"),
      assume_if(more,"enc_budget(\{source},\{rest},0,LENGTH(\{packet_next}),\{packet_s})"),
      get_fact("\{m.tag}plan_continue",ctx,tac=use_hypotheses()),
      rw([thm("\{m.tag}stream")]),@tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(@list.List([@tactics.first_assum(t=>@tactics.accept_tac(t)),seq([@tactics.disch_tac,@tactics.first_assum(t=>@tactics.accept_tac(t))])]))]),kind="theorem")
  let _ = lemma("\{m.tag}stream_final",vars+"\{req} && \{is_end} → \{m.wire}(seed,input,next) && "+
    "LENGTH(next) <= deflate_bound(LENGTH(input),0) && y == 0 && s == 0",
    seq([facts,assume_if(is_end,"\{source} == \{lnext}"),assume_if(is_end,"\{packet_y} == 0 && \{packet_s} == 0"),
      get_fact("\{m.tag}plan_complete",ctx,tac=use_hypotheses()),both([@arith.thm("ADD_CLAUSES")]),use_hypotheses()]),kind="theorem")
}
