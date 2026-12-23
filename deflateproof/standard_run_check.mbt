// The scanner treats each proposed word as untrusted. On success it has
// checked the CL symbol and width, the extra-bit range, and the extent of
// the repetition. Matching the target lengths is a separate inner loop.

///|
let check_basis : Array[String] = ["i : Num","j : Num","prev : Num","total : Num","ws : \{word_list}"]

///|
let check_temps : Array[String] = [5,7,8,9,12,15].map(i=>"v\{i} : Word[32]")

///|
let check_pos : Array[String] = ["sym : Num","extra : Num"]

///|
let check_spans : Array[String] = ["k : Num","span : Num","value : Num"]

///|
let check_fresh : Array[String] = ["v5 : Word[32]","v9 : Word[32]"]

///|
let check_params : Array[String] = check_vars.map(typed)+["fp : \{rty}","labs : List[\{sassn}]"]

///|
let check_stream : String = stream_state.replace_all(old=width_ls,new=repeat_ls).replace_all(old=stream_off,new=check_off)

///|
let check_keep = "∀ b : Num, b <= \{check_nc} → EL(b,\{check_ws}) == EL(b,\{check_initial})"

///|
let check_steady : String = check_req+" && LENGTH(\{check_ws}) == 384 && (\{check_keep}) && \{check_stream} && "+
  "\{repeat_j} <= \{repeat_size} && \{repeat_x} <= 15 && \{stream_total} <= 14*\{stream_i}"

///|
let check_live : String = check_steady+" && \{stream_i} < \{check_nr} && nr-i == \{rank}"

///|
let check_bad : String = state_lambda+"vs == \{values([zero])} && (∃ ws : \{word_list}, LENGTH(\{check_ws}) == 384 && \{check_data}(h))"

///|
let check_found : String = check_live+" && \{record_s} <= 18 && \{record_e} < 16777216 && !(\{record_w} == 0) && \{record_w} <= 7"

///|
let check_ready : String = check_found+" && "+record_case+" && k <= 7 && 1 <= span && span <= 16777227 && value <= 15"

///|
let check_match : String = check_ready+" && \{record_e} < EXP(2,\{repeat_k}) && \{repeat_j}+\{repeat_len} <= \{repeat_size}"

///|
let check_labels : String = "CONS(\{state_lambda}∃ i : Num, ∃ j : Num, ∃ prev : Num, ∃ total : Num, ∃ ws : \{word_list}, "+
  check_temps.map(t=>"∃ \{t}, ").join("")+"vs == NIL && lc == \{values(check_regs(0))} && \{check_steady} && \{stream_i} < \{check_nr} && nr-i < \{rank} && \{check_data}(h),labs)"

///|
fn check_regs(stage : Int) -> Array[String] {
  let regs = check_arg+["v5","word(\{repeat_j})","v7","v8","v9",check_ptr,"word(\{stream_i})","v12",
    "word(\{repeat_x})","word(\{stream_total})","v15"]
  if stage>=1 {
    regs[7]="word(\{record_e})"
    regs[8]="word(\{record_s})"
    regs[12]="word(\{record_w})"
    regs[15]="enc_field_word(\{alpha_cl},\{record_s})"
  }
  if stage>=2 {
    regs[5]="word(\{repeat_k})"
    regs[9]="word(\{repeat_len})"
    regs[13]="word(\{record_v})"
  }
  if stage>=3 {
    regs[6]="word(\{repeat_j}+\{repeat_len})"
    regs[9]=zero
  }
  regs
}

///|
fn check_quant(names : Array[String]) -> String {
  (check_params+["r : Num"]+check_basis+names).map(t=>"∀ \{t}, ").join("")
}

///|
fn check_hide(p : String,vars : Array[String]) -> String {
  p.replace_all(old=state_lambda,new=state_lambda+vars.map(v=>"∃ \{v}, ").join(""))
}

///|
fn check_fail() -> @tactics.Tactic raise {
  seq([return_value(),exs([check_ws]),arw([])])
}

///|
fn check_fetch(ops : Array[@kernel.Term]) -> Fragment raise {
  let w = @words.thm
  let regs = check_regs(0)
  let raw = "word_and(\{check_item},word(255))"
  let ext = "word_jushr(\{check_item},word(8))"
  let idx = "val(\{raw})"
  let amount = "val(\{ext})"
  let start = join_state(regs,check_live,check_data)
  regs[7]=ext
  regs[8]=raw
  let seen = join_state(regs,check_live+" && \{idx} <= 18",check_data)
  let after = check_hide(join_state(check_regs(1),check_found,check_data),check_pos)
  let bound = seq([arw([]),@int.asm_arith_tac])
  let live = seq([both([thm("wasm_bool_zero"),thm("val_ugt")]),val_words_tac(),arw([]),@int.asm_arith_tac])
  let accept = seq([get_fact("enc_field_access",[alpha_cl,"7","(false : Bool)",check_cl,idx],
      tac=seq([arw([thm("enc_book_size")]),@int.asm_arith_tac])),
    @tactics.assume_tac(at("enc_run_extra",[check_item])),
    exs([idx,amount]),@tactics.undisch_then(tm("word_and(EL(\{idx},\{check_cl}),word(255)) == word(EL(\{idx},\{alpha_cl}))"),t=>both([t])),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("wasm_bool_zero"),@equal.gsym(w("VAL_EQ"))]))),
    val_words_tac(),arw([w("WORD_VAL"),@equal.gsym(w("VAL_EQ"))]),@int.asm_arith_tac])
  fragment("read_run",check_quant(check_temps),check_bad,start,ops[:30].to_owned(),after,check_labels,
    [bound,check_fail(),live,bound,check_fail(),accept],afters=[seen],rules=check_access+@logic.step_rules)
}

///|
fn check_kind(ops : Array[@kernel.Term]) -> Fragment raise {
  let w = @words.thm
  let start = join_state(check_regs(1),check_found,check_data)
  let selected = check_hide(join_state(check_regs(2),check_ready,check_data),check_spans)
  let choose = (k : String,n : String,v : String)=>seq([
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("wasm_bool_zero"),thm("val_ult"),@equal.gsym(w("VAL_EQ"))]))),
    val_words_tac(),exs([k,n,v]),arw([thm("enc_run_case"),@equal.gsym(w("WORD_ADD"))]),@int.asm_arith_tac])
  let s = record_s
  let x = record_e
  let inspect = fragment("select_run",check_quant(check_pos+check_fresh),check_bad,start,ops[30:34].to_owned(),selected,check_labels,
    [choose("0","1",s),check_fail(),choose("2","\{x}+3",repeat_x),choose("7","\{x}+11","0"),choose("3","\{x}+3","0")])
  inspect.subst([])
}

///|
fn check_extent(ops : Array[@kernel.Term]) -> Fragment raise {
  let w = @words.thm
  let state = (fact : String)=>join_state(check_regs(2),fact,check_data)
  let k = repeat_k
  let mid = state(check_ready+" && \{record_e} < EXP(2,\{k})")
  let extra = seq([get_fact("enc_shl",[k,"1"]),@tactics.pop_assum(t=>both([t,@arith.thm("MULT_CLAUSES"),thm("wasm_bool_zero"),thm("val_uge")])),
    have("EXP(2,\{k}) <= EXP(2,7)",seq([rw([@arith.thm("LE_EXP")]),@int.asm_arith_tac])),
    @tactics.pop_assum(t=>@tactics.mp_tac(t)),calc(),@tactics.disch_tac,val_words_tac(),arw([]),@int.asm_arith_tac])
  let space = seq([both([thm("wasm_bool_zero"),thm("val_ugt"),@equal.gsym(w("WORD_ADD"))]),
    val_words_tac(),arw([]),@int.asm_arith_tac])
  fragment("run_extent",check_quant(check_pos+check_spans),check_bad,state(check_ready),ops[34:48].to_owned(),state(check_match),check_labels,
    [check_fail(),extra,check_fail(),space],afters=[mid])
}

///|
let check_repeated : String = check_match+" && enc_repeated(\{repeat_ls},\{repeat_j},\{repeat_len},\{record_v})"

///|
fn check_inner() -> Fragment raise {
  let frame_ = build_framed(check_match,check_extra+["arr(val(\{order_base})+4608,\{check_ws})"])
  let regs = check_regs(2)
  let bind = only_registers(regs)+[(repeat_x,record_v),("(fp : \{rty})",frame_),(build_labels,check_labels)]
  let checked = checked_fragment("enc_std_repeat").subst(bind)
  let before = join_state(regs,check_match,check_data)
  let after = join_state(check_regs(3),check_repeated,check_data)
  let init = seq([rw(build_call_rules()),strip(),exs(["0"]),take_star(),
    arw([thm("enc_repeat_zero"),@arith.thm("ADD_CLAUSES"),@arith.thm("SUB_0")]+star_rules()),strip(),arw([]),@int.asm_arith_tac])
  let fail = seq([rw(build_call_rules()),strip(),arw([]),exs([check_ws]),take_star(),arw(star_rules())])
  let done = seq([rw(build_call_rules()),strip(),arw([arith("∀ n : Num, n-n == 0")]+star_rules()),@tactics.first(@list.List([solve(seq([take_star(),arw(star_rules())])),solve(@int.asm_arith_tac),@tactics.first_assum(@tactics.match_mp_tac)])),arw([])])
  checked.returns(check_bad,fail).post(after,done).pre(tm(before),init).subst([])
}

///|
fn check_state(cond : String) -> String {
  check_hide(join_state(check_regs(0),check_steady+" && "+cond,check_data),check_basis+check_temps)
}

///|
fn check_advance(ops : Array[@kernel.Term]) -> Fragment raise {
  let w = @words.thm
  let l = @lists.thm
  let i = stream_i
  let j = repeat_j
  let k = repeat_k
  let x = repeat_x
  let v = record_v
  let n = repeat_len
  let t = stream_total
  let c = check_nc
  let ws = check_ws
  let r = check_nr
  let write = "list_update(\{ws},\{check_off}+\{i},\{record_word})"
  let vars = [alpha_cl,repeat_ls,check_off,i,t,ws,record_s,record_e,k,n,v,j,x]
  let _ = lemma("enc_check_keep","∀ nc : Num, ∀ ws : \{word_list}, ∀ fields0 : \{word_list}, ∀ i : Num, ∀ q : Word[32], "+
    "(\{check_keep}) && nc+1+i < LENGTH(ws) → (∀ b : Num, b <= nc → EL(b,list_update(ws,nc+1+i,q)) == EL(b,fields0))",
    seq([strip(),have("!((b : Num) == \{c}+1+\{i}) && !(nc+1+i == b) && b < LENGTH(\{ws})",@int.asm_arith_tac),
      @logic.split_conjs(),asimp([thm("el_list_update_other")])]))
  let regs = check_regs(3)
  let next = ["\{i}+1","\{j}+\{n}",v,"\{t}+(\{k}+\{record_w})",write]
  let fit = seq([arw([l("LENGTH_APPEND")]),@int.asm_arith_tac])
  let step = (back : Bool)=>seq([get_fact("enc_run_next",vars,tac=fit),
    get_fact("enc_check_keep",[c,ws,check_initial,i,as_word(record_word)],tac=fit),
    both([thm("wasm_bool_zero"),thm("val_ult"),@equal.gsym(w("WORD_ADD"))]),val_words_tac(),
    if back {seq([exs(["(NIL : List[Value])","(NIL : List[Value])"]),rw([l("APPEND")]),exs(next[:5].to_owned())])}
    else {seq([have("\{r} == \{i}+1",@int.asm_arith_tac),@tactics.pop_assum(t=>rw([t])),exs(next[1:5].to_owned())])},
    take_star(),arw([@equal.gsym(w("WORD_ADD")),thm("enc_update_length"),
      arith("∀ c : Num, ∀ i : Num, 4*(c+i)+4 == 4*(c+(i+1))"),
      @equal.gsym(w("WORD_ADD_ASSOC"))]+star_rules()),strip(),arw([]),@int.asm_arith_tac])
  let done = check_state("\{i} == \{r}")
  let mid = join_state(regs,check_repeated,check_data)
  fragment("save_run",check_quant(check_pos+check_spans),check_bad,mid,ops[49:].to_owned(),done,
    check_labels,[seq([arw([]),@int.asm_arith_tac]),@int.arith_tac,step(true),step(false)],rules=check_access+@logic.step_rules)
}
