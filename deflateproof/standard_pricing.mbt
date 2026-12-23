// One pass over the tape. A failed bound or a zero width returns zero
// before the next lookup. A completed iteration accounts for one symbol
// or for both symbols and both extra values of a match.

///|
let tariff_index : String = leaf_n

///|
let tariff_core : Array[String] = ["work : Word[32]","tape : \{word_list}","ll : List[Num]","dl : List[Num]",
  "size : Num","inputsize : Num","headerbits : Num","stop : Bool"]

///|
let tariff_vars : Array[String] = tariff_core+["fp : \{rty}","labs : List[\{sassn}]"]

///|
let tariff_cond : String = tariff_space+" && "+tariff_trees()+" && \{tariff_index} <= 32768 && "+
  "\{tariff_n} <= 32768 && 29 <= \{tariff_h} && headerbits <= 6000"

///|
let tariff_s : String = lit_index(tariff_u)

///|
let tariff_j : String = dist_index(tariff_u)

///|
let tariff_w = "EL(\{tariff_s},\{alpha_ll})"

///|
let tariff_dw = "EL(\{tariff_j},\{alpha_dl})"

///|
let tariff_temps : Array[String] = ["z7","z9","z10"].map(as_word)

///|
let tariff_tempnames : Array[String] = ["z7 : Word[32]","z9 : Word[32]","z10 : Word[32]"]

///|
let tariff_err : String = state_lambda+"vs == \{values([zero])} && \{tariff_mem}(h)"

///|
fn tariff_params(total : String) -> Array[String] {
  [wp,"word(\{tariff_index})","word(\{tariff_n})","word(LENGTH(\{alpha_ll}))","word(LENGTH(\{alpha_dl}))",
    "word(\{total})","wasm_bool(\{fast_stop})"]
}

///|
fn tariff_regs(i : String,temps : Array[String]) -> Array[String] {
  tariff_params(tariff_rate(i))+[temps[0],"word(\{i})",temps[1],temps[2],zero]
}

///|
fn tariff_facts(i : String,test_ : String) -> String {
  tariff_cond+" && \{i} <= \{tariff_index} && \{tariff_covered(i)} && (\{test_})"
}

///|
fn tariff_state(test_ : String,done? : Bool=false) -> String {
  let i = if done {tariff_index} else {tariff_i}
  let names = (if done {[]} else {["i : Num"]})+tariff_tempnames
  state_lambda+"vs == NIL && ("+names.map(v=>"∃ \{v}, ").join("")+
    "lc == \{values(tariff_regs(i,tariff_temps))} && \{tariff_facts(i,test_)} && \{tariff_mem}(h))"
}

///|
fn tariff_stage(k : Int) -> String {
  let i = tariff_i
  let ll = alpha_ll
  let dl = alpha_dl
  let s = tariff_s
  let j = tariff_j
  let t = tariff_u
  let a = tariff_w
  let b = tariff_dw
  let amount = tariff_rate(i)
  let regs = tariff_regs(i,tariff_temps)
  regs[10] = t
  regs[7] = if k>=4 {"word(\{j})"} else {"word(\{s})"}
  if k>=1 {regs[9] = "word(\{a})"}
  if k>=3 {regs[5] = "word(\{amount}+\{a}+enc_lbits(\{s}))"}
  if k>=5 {regs[9] = "word(\{b})"}
  let facts = ["\{tariff_index}-\{i} == \{rank} && i < size"]
  if k==2 {
    let bound = ["y7","y9"].map(as_word)
    regs[7]=bound[0]
    regs[9]=bound[1]
    regs[5]="word(\{tariff_rate("SUC("+i+")")})"
    facts.push("enc_covers(\{ll},\{dl},\{t})")
    return join_state(regs,tariff_facts(i,facts.join(" && ")),tariff_mem).replace_all(
      old=state_lambda,new=state_lambda+"∃ y7 : Word[32], ∃ y9 : Word[32], ")
  }
  facts.push("\{s} < LENGTH(\{ll}) && !(\{s} == 256)")
  if k>=1 {facts.push("!(\{a} == 0)")}
  if k>=3 {facts.push("\{s} > 256")}
  if k>=4 {facts.push("\{j} < LENGTH(\{dl})")}
  if k>=5 {facts.push("!(\{b} == 0)")}
  if k==6 {regs[5]="word(\{amount}+\{a}+enc_lbits(\{s})+\{b})"}
  let join = join_state(regs,tariff_facts(i,facts.join(" && ")),tariff_mem)
  if k==6 {
    let top = "word(\{amount}+\{a}+enc_lbits(\{s})+\{b}+enc_dbits(\{j}))"
    join.replace_all(old="vs == NIL",new="vs == \{values([top])}")
  } else {join}
}

///|
fn tariff_pass() -> Fragment raise {
  let i = tariff_i
  let n = tariff_index
  let names = ["i : Num"]+tariff_tempnames
  let start = join_state(tariff_regs(i,tariff_temps),tariff_facts(i,"\{n}-\{i} == \{rank}"),tariff_mem)
  let out = tariff_state("true",done=true)
  let labs = "CONS(\{tariff_state("\{n}-\{i} < \{rank}")},labs)"
  let vs = (tariff_vars+["r : Num"]+names).map(v=>"∀ \{v}, ").join("")
  let ops = @basics.dest_list(@kernel.rand(std_ops("price_dynamic")[5])).to_array()
  let w = @words.thm
  let s = tariff_s
  let j = tariff_j
  let ll = alpha_ll
  let dl = alpha_dl
  let add = @equal.gsym(w("WORD_ADD"))
  let ops_ = ["enc_or_zero","wasm_bool_zero","val_ugt","val_ule","val_uge","val_ult","zand_bool"].map(thm)
  let tst = seq([both(ops_),val_words_tac(),both(ops_),val_words_tac()])
  let eq = @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@equal.gsym(w("VAL_EQ"))])))
  let fetch = seq([tst,@int.asm_arith_tac])
  let range = seq([rw([w("WORD_VAL")]),tst,eq,val_words_tac(),@int.asm_arith_tac])
  let covered = (ls : String,k : String,allow : String)=>seq([val_words_tac(),
    get_fact("enc_code_depth",[ls,k,"15",allow],tac=arw([])),eq,val_words_tac(),arw([]),@int.asm_arith_tac])
  let lit = covered(ll,s,"(false : Bool)")
  let dist = covered(dl,j,"(true : Bool)")
  let length = seq([tst,get_fact("enc_sub",[s,"261"]),arw([thm("enc_lbits"),thm("enc_ushr_const_2"),w("word_ushr")]),
    val_words_tac(),calc(),arw([add]),@int.asm_arith_tac])
  let short = seq([tst,arw([thm("enc_lbits"),add,@arith.thm("ADD_CLAUSES")]),@int.asm_arith_tac])
  let distance = seq([tst,get_fact("enc_sub",[j,"2"]),
    have("DIV(\{j}-2,2) == DIV(\{j},2)-1",@int.asm_arith_tac),
    arw([thm("enc_dbits"),thm("enc_ushr_const_1"),w("word_ushr")]),val_words_tac(),calc(),arw([add])])
  let near = seq([tst,arw([thm("enc_dbits"),add,@arith.thm("ADD_CLAUSES")])])
  let close = seq([tst,arw(["enc_dynamic_cost","enc_dynamic_charge","enc_covers","enc_in_tree"].map(thm)+
    [add,@arith.thm("ADD_CLAUSES"),@arith.thm("ADD_ASSOC")])])
  let reject = return_value()
  let step = seq([get_fact("enc_cover_step",[i,workspace_tape,ll,dl],tac=arw([])),exs(["SUC(\{i})"]),
    arw([add,arith("∀ n : Num, n+1 == SUC(n)")]),@int.asm_arith_tac])
  let exit = seq([tst,have("\{i} == \{n}",@int.asm_arith_tac),@tactics.pop_assum(t=>both([t])),arw([@arith.thm("LE_REFL")])])
  let checks = [fetch,reject,range,fetch,reject,lit,length,short,reject,range,fetch,reject,dist,distance,near,close,close,
    @int.arith_tac,step,exit]
  let body = fragment("price_step",vs,tariff_err,start,ops,out,labs,checks,
    rules=tariff_names+@logic.step_rules,afters=Array::makei(7,tariff_stage))
  let iter = body.subst([]).hide(names)
  let project = seq([strip(),arw([]),exs(["\{n}-\{i}"]),@tactics.thenl(@tactics.conj_tac,@list.List([
    @int.asm_arith_tac,seq([exs([i]+tariff_temps),arw([])])]))])
  let proof = iter.ranked("price_loop","r","32768",tariff_state("true"),project,project)
  @logic.record("enc_std_token_prices",@bool.gen_all(proof.safe),kind="theorem")
  std_record_bound("std_token_prices",proof)
  proof
}

///|
let tariff_cells : Array[String] = [cell("work",327744,"word(\{tariff_f})"),cell("work",12,"word(\{tariff_r})")]

///|
let tariff_carry = "\{tariff_r} < 8 && \{tariff_f} < 4294967296"

///|
let tariff_total : String = tariff_rate(tariff_index)

///|
let tariff_size = "FST(fast_cost(\{fast_stop},\{tariff_r},\{tariff_n},\{tariff_total}))"

///|
let tariff_accept = "\{tariff_covered(tariff_index)} && 29 <= \{tariff_total} && \{tariff_total} <= 2097152"

///|
fn price_spec() -> FunctionSpec {
  let wm = stars(tariff_parts+tariff_cells,frame)
  let f = function_spec("price_dynamic",["work","tape","ll","dl","size","inputsize","headerbits","stop","fixedbits","rembits"],
    tariff_params(tariff_h),5,wm,zero,frame,requires=tariff_cond+" && "+tariff_carry)
  let post = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    "∃ rc : Word[32], args == \{values(["rc"])} && (!(rc == word(0)) → \{tariff_accept} && "+
    "standard_type(true,\{tariff_r},\{tariff_n},\{tariff_f},\{tariff_total}) == 2 && rc == word(\{tariff_size})) && \{wm}(h)"
  {..f,post}
}

///|
fn prove_price(f : FunctionSpec) -> (@kernel.Thm,Fragment) raise {
  let l = @lists.thm
  let w = @words.thm
  let rp = body_post("(\{f.post})")
  let start = join_state(tariff_params(tariff_h)+Array::make(5,zero),tariff_cond,tariff_mem)
  let vs = tariff_vars.map(v=>"∀ \{v}, ").join("")
  let init = fragment("price_init",vs,tariff_err,start,std_ops("price_dynamic")[:5].to_owned(),tariff_state("true"),"labs",
    [seq([arw([thm("enc_book_size")]),@int.asm_arith_tac]),
      seq([exs(["0"]),arw([thm("enc_covered"),thm("enc_dynamic_cost"),@arith.thm("ADD_CLAUSES"),
        @equal.gsym(w("WORD_ADD")),arith("∀ k : Num, !(k < 0)"),arith("∀ k : Num, 0 <= k")])])],
    rules=tariff_names+@logic.step_rules)
  let fr = build_framed(tariff_carry,tariff_cells)
  let priced = init.subst([]).then_(checked_fragment("enc_std_token_prices")).subst([("(fp : \{rty})",fr)])
  let pre = body_pre("(\{f.pre})","(args : List[Value])",f.zeros())
  let raw = seq([rw(build_call_rules()),strip(),take_star(),arw([l("APPEND")]+star_rules()),@int.asm_arith_tac])
  let reject = seq([rw(build_call_rules()),strip(),exs([as_word(zero)]),take_star(),arw(star_rules())])
  let pass = priced.returns(rp,reject).pre(tm(pre),raw)
  let more = build_framed(tariff_accept,tariff_parts)
  let bind = only_registers(tariff_regs(tariff_index,tariff_temps))+[
    ("(n : Num)",tariff_n),("(r : Num)",tariff_r),("(f : Num)",tariff_f),
    ("(d : Num)",tariff_total),("(last : Bool)",fast_stop),("(fp : \{rty})",more)]
  let choose = checked_fragment("enc_std_choose").subst(bind)
  let done = seq([rw(build_call_rules()),strip(),exs([as_word("word(\{tariff_size})")]),take_star(),arw(star_rules())])
  let close = choose.returns(rp,reject).post(rp,done).subst([]).hide(tariff_tempnames)
  let join = seq([rw(build_call_rules()),strip(),exs(tariff_temps),
    get_fact("enc_charge_bound",[tariff_index,workspace_tape,alpha_ll,alpha_dl],tac=arw([])),
    get_fact("enc_code_depth",[alpha_ll,"256","15","(false : Bool)"],tac=seq([arw([]),@int.asm_arith_tac])),
    take_star(),arw(star_rules()),strip(),arw([]),@int.asm_arith_tac])
  let body = pass.then_(close.pre(@logic.triple_l_terms(@kernel.concl(pass.safe)).2,join))
  proposal_leaf(f,body.subst([(build_labels,"[\{rp}]")]))
}
