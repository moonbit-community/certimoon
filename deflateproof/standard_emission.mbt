// Native writer contract. Prefix, lower and upper describe the input
// cursor. Wire, carry and rembits are the target before the optional
// final flush. All lengths and command words are preserved by the loop.

///|
let emission_vars : Array[String] = ["work","cmds","pool","ll","dl","headerw","numhdr","wire","carry","rembits","dst","buf",
  "v2","v5","stop","prefix","lower","upper","fields","m0","m1","m4","m5"]

///|
let emission_params : Array[String] = [wp,"word(LENGTH(\{supply_cmds}))",as_word("v2"),"word(\{supply_limit})",
  "word_add(\{dst},word(\{pos}))",as_word("v5"),"wasm_bool(\{fast_stop})"]

///|
let emission_old : Array[String] = ["m0","m1","word((upper : Num))","word((lower : Num))","m4","m5"]

///|
let emission_stop = "(if \{fast_stop} {1} else {0})"

///|
let emission_first = "((upper : Num)+EXP(2,(lower : Num))*(\{emission_stop}+4))"

///|
let emission_more : String = emit_room.replace_all(old=emit_last,new=fast_stop)

///|
let emission_out : String = emit_chunk.replace_all(old=emit_last,new=fast_stop)

///|
let emission_rest : String = "\{writer_req} && \{emission_more} && LENGTH(\{backlog_fs}) <= \{writer_bound} && "+
  prefix_supply(backlog_fs,"0")+" && enc_backlog(\{prefix_bytes},(lower : Num)+3,\{emission_first},\{backlog_fs},\{wire_bytes},\{wire_carry},\{wire_bits})"

///|
let emission_new : Array[String] = ["word_add(m0,v2)","word_add(m1,v5)","word(if stop {0} else {carry})",
  "word(if stop {0} else {rembits})","word(LENGTH(\{supply_cmds}))","word(2)"]

///|
fn emission_spec() -> FunctionSpec {
  let req = "(lower : Num) < 8 && (upper : Num) < EXP(2,lower) && \{emission_rest}"
  let mem = (ws : Array[String],p : String)=>stars(controls(ws)+writer_tables+[output(p)],frame)
  let f = function_spec("emit_dynamic_block",emission_vars,emission_params,11,mem(emission_old,prefix_bytes),"v5",mem(emission_new,emission_out),requires=req)
  {..f,post:f.post.replace_all(old="(true) && ",new="")}
}

///|
fn emission_loop(f : FunctionSpec) -> Fragment raise {
  let l = @lists.thm
  let args = emission_params+Array::make(11,zero)
  let old = controls(emission_old)
  let save = build_framed(emission_rest,[old[0],old[1],old[4],old[5]]+writer_tables+[output(prefix_bytes)])
  let upper = "(upper : Num)"
  let lower = "(lower : Num)"
  let entry = checked_fragment("enc_std_btype").subst(only_registers(args)+[
    ("(last : Num)",emission_stop),(packet_x,upper),("(r : Num)",lower),("(fp : \{rty})",save)])
  let pre = body_pre("(\{f.pre})","(args : List[Value])",f.zeros())
  let norm = build_call_rules()
  let open_ = seq([rw(norm),gen(),@tactics.disch_then(@tactics.strip_assume_tac),take_star(),arw([l("APPEND"),thm("enc_stop_flag")]+star_rules())])
  let first = entry.pre(tm(pre),open_)
  let fr = build_framed(emission_more,old)
  let looped = checked_fragment("enc_std_output_loop").subst([(as_word("v6"),emission_params[6]),("(fp : \{rty})",fr)])
  let witnesses = [prefix_bytes,"\{lower}+3",emission_first,backlog_fs,"0","0","false",as_word(zero),"0","0"]+Array::make(4,as_word(zero))
  let start = seq([rw(norm),gen(),@tactics.disch_then(@tactics.strip_assume_tac),arw([]),exs(witnesses),have("(lower : Num)+3 <= 25",@int.asm_arith_tac),take_star(),
    arw([thm("enc_stop_flag")]+star_rules()),calc(),arw([])])
  first.then_(looped.pre(@logic.triple_l_terms(@kernel.concl(first.safe)).2,start))
}

///|
fn prove_emission(f : FunctionSpec) -> (@kernel.Thm,Fragment) raise {
  let rp = body_post("(\{f.post})")
  let write = emission_loop(f)
  let temps = Array::makei(9,i=>"v\{i+9} : Word[32]")
  let regs = emission_params[:7].to_owned()+Array::makei(11,i=>"v\{i+7}")
  regs[4] = "v4"
  let fin = checked_fragment("enc_std_finish").subst(only_registers(regs)+[
    (packet_n,wire_bits),(packet_x,wire_carry),(prefix_bytes,wire_bytes),(emit_last,fast_stop),
    ("(fp : \{rty})",region(stars(controls(emission_old)+writer_tables,frame)))])
  regs[4] = "word_add(\{dst},word(LENGTH(\{wire_bytes})))"
  regs[7] = "word(if \{fast_stop} {0} else {\{wire_bits}})"
  regs[8] = "word(if \{fast_stop} {0} else {\{wire_carry}})"
  let commit = checked_fragment("enc_std_commit").subst(only_registers(regs)+[
    (as_word("m2"),as_word(emission_old[2])),(as_word("m3"),as_word(emission_old[3])),
    ("(fp : \{rty})",region(writer_mem(emission_out)))])
  let join = seq([rw(build_call_rules()),strip(),take_star(),arw(star_rules())])
  let out = fin.then_(commit.pre(@logic.triple_l_terms(@kernel.concl(fin.safe)).2,join)).post(rp,join).subst([]).hide(temps)
  let resume_ = seq([rw(build_call_rules()),gen(),@tactics.disch_then(@tactics.strip_assume_tac),exs(Array::makei(9,i=>as_word("t\{i+9}"))),take_star(),arw(star_rules())])
  let body = write.then_(out.pre(@logic.triple_l_terms(@kernel.concl(write.safe)).2,resume_))
  proposal_leaf(f,body.subst([(build_labels,"[\{rp}]")]))
}

///|
fn emission_flag() -> Unit raise {
  let _ = lemma("enc_stop_flag","∀ stop : Bool, wasm_bool(stop) == word(\{emission_stop}) && \{emission_stop} <= 1",
    seq([gen(),@class.bool_cases_tac(tm(fast_stop)),arw([@wasm.thm("wasm_bool")]),calc(),rw([])]))
}
