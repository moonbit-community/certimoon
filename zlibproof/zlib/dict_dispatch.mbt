// The release compiler keeps the dictionary length at zero unless FDICT
// is set. In that arm it checks the complete dictionary before entering raw.

///|
let dict_fp : String = dict_frame(frame)

///|
let dict_before : String = memory(original,dict_fp)

///|
let unconsumed : String = "zunused(\{source},\{size},\{seed})"

///|
let inactive_fp : String = stars(["pts(val((dp : Word[32])),\{unconsumed})","zextra(\{dict_headers()})"],frame)

///|
let passed : String = "zmember_ret(\{dict_res})"

///|
let raw_status : String = "zmember_ret(\{dict_raw})"

///|
let decoded : String = "zout(\{dict_res})"

///|
let dict_tag : String = "word(adler_trailer(\{source},zpos(\{dict_res})))"

///|
let dict_regs : Array[String] = ["src","dst","dp","has","work"] + Array::make(10,"word(0)")

///|
fn dispatch_locals(stage : Int) -> Array[String] {
  let regs = dict_regs.copy()
  if stage >= 1 { regs[5] = reg_vars[1] }
  if stage >= 2 { regs[12] = reg_vars[3] }
  if stage >= 3 { regs[13] = "nw" }
  if stage >= 4 { regs[7] = head_result; regs[8] = "word(2)" }
  if stage >= 5 { regs[8] = "word(6)" }
  if stage >= 6 { regs[6] = "word(LENGTH(\{seed}))" }
  if stage >= 7 { regs[6] = "word(LENGTH(\{history_seed}))"; regs[8] = "word(\{dict_start})" }
  if stage >= 8 { regs[9] = gate }
  if stage >= 9 { regs[10] = raw_status }
  if stage >= 10 { regs[11] = passed }
  regs
}

///|
fn dict_calls(funcs : Array[FunctionSpec]) -> Array[(Int,Array[String])] raise {
  let inst = "(inst : Inst)"
  let args = [inst]+abi_vars.map(v=>"(\{@inflateproof.typed(v)})")
  let fr = region(dict_fp)
  let calls = length_calls(funcs,dict=true)
  calls.push((role("header").ordinal,args+[seed_limits,fr]))
  calls.append(length_calls(funcs,dict=true,order=[3],facts=Some(validated)))
  let rest = region(memory(original,"star(zextra(\{dict_headers()}),\{frame})"))
  calls.push((role("update").ordinal,[inst,as_word("word(1)"),as_word("dp"),as_word("word(0)"),
    as_word("dp"),seed,"LENGTH(\{seed})","\{validated} && \{present}",rest]))
  calls.push((role("check_dict").ordinal,args+[as_word("dp"),seed,has,fr]))
  calls.push((role("raw").ordinal,args+["zwindow(\{source})",dict_start,as_word("dp"),history_seed,active,region(inactive_fp)]))
  calls.push((role("trailer").ordinal,args+[dict_raw,dict_res,"\{active} && zkind(\{dict_raw}) == 0",fr]))
  let others = [
    "pts(val((src : Word[32])),\{source})",
    "pts(val((dst : Word[32]))+LENGTH(\{decoded}),zrest(LENGTH(\{decoded}),(buf : \{bs})))",
    cell("work",0,"word(zpos(\{dict_res})+4)"),"zroom((work : Word[32]))",
  ]+headers()
  calls.push((role("finish").ordinal,[inst,as_word("dst"),as_word("work"),decoded,as_word(dict_tag),
    "LENGTH((buf : \{bs}))","\{active} && \{dict_facts} && zkind(\{dict_res}) == 0",region(stars(others,dict_fp))]))
  calls
}

///|
let raw_ok : String = "\{active} && \{limits} && zraw_fits(input,buf,nw,\{dict_raw}) && zkind(\{dict_raw}) == 0"

///|
let trailer_ok : String = "\{active} && \{dict_facts} && zkind(\{dict_res}) == 0"

///|
let dict_pending : String = memory(original+[pending],dict_fp)

///|
let dict_progress : String = memory(dict_data[:3].to_owned(),dict_fp)

///|
let dict_history : String = raw_memory(dict_raw,fr=dict_fp)

///|
fn dict_state(stage : Int, stack : Array[String], facts : String, mem : String) -> String {
  state_lambda + "vs == \{values(stack)} && lc == \{values(dispatch_locals(stage))} && (\{facts}) && \{mem}(h)"
}

///|
fn dict_joins() -> Array[String] {
  [
    dict_state(7,[gate],dict_limits,dict_pending),
    dict_state(4,[],validated,dict_before),
    dict_state(6,["src","work","has",dict_hash],validated,dict_before),
    dict_state(8,[],"\{active} && \{dict_limits}",dict_before),
    dict_state(9,[],raw_ok,dict_history),
    dict_state(10,[],trailer_ok,dict_progress),
  ]
}

///|
fn prove_dictionary(funcs : Array[FunctionSpec], specs : Array[@kernel.Thm]) -> @kernel.Thm raise {
  let f = funcs[role("dispatch_dict").ordinal]
  sym_prove("zlib_dispatch_dict_body",f.body(),[],dict_conditions(),afters=dict_joins(),calls=dict_calls(funcs),specs~,rws=call_rules(),kind="lemma")
}

///|
fn dict_conditions() -> Array[@tactics.Tactic] raise {
  let base = seq([
    both([thm("wasm_bool_zero"),thm("zhead_fdict")]),
    get_fact("zshort_signed",["LENGTH(\{source})"]),
    @tactics.pop_assum(t=>both([t])),
  ])
  let exit = seq([exs(["(NIL : List[Value])"]),rw([@lists.thm("APPEND")])])
  let early = seq([
    exit,take_star(),arw(["zdict_status","zdict_member","zearly"].map(thm)),
    @tactics.repeat_tac(@class.cond_cases_tac),
    arw(["zfits","zcount","zexpected","zdata","zout","zkind","zrest"].map(thm)+
      [@lists.thm("REVERSE"),@lists.thm("LENGTH"),@lists.thm("APPEND"),@arith.thm("LE_0")]+star_rules()),
    calc(),arw(star_rules()),@int.asm_arith_tac,
  ])
  let short = seq([
    base,have("!\{ready}",seq([both(["zready","zneed"].map(thm)),@logic.split_conjs(),arw([])])),
    have("!\{active} && !\{pending} && \{gate} == word(4294967295)",arw(["zactive","zpending","zgate"].map(thm))),
    @logic.split_conjs(),rw([thm("zidmeta")]),early,
  ])
  let open_id = seq([
    have("!(\{size} < 4096)",seq([both([thm("zneed")]),@logic.split_conjs(),arw([])])),
    @tactics.mp_tac(at("zroom_id",[
      as_word("work"),stars(headers(),dict_fp),"(h : \{heap})",
      "pts(val((src : Word[32])),\{source})","pts(val((dst : Word[32])),(buf : \{bs}))",
      cell("work",0,"m0"),cell("work",4,"m1"),
    ])),
    take_star(),arw([thm("zmeta")]+star_rules()),@tactics.disch_tac,
    @tactics.disch_then(t=>rw([@equal.gsym(t)])),arw([]),
  ])
  let join = seq([both(["wasm_bool_zero","zhead_fdict"].map(thm)),take_star(),
    arw(["zgate","zorigin","zseed","zpending","zidmeta"].map(thm)+[@lists.thm("LENGTH")]+star_rules())])
  let signed = both(["wasm_bool_zero","zgate_sign"].map(thm))
  let bounds = get_fact("zgate_bounds",[source,as_word("nw"),seed,has],tac=arw([]))
  let begin = seq([signed,bounds,take_star(),arw([thm("zidmeta")]+star_rules())])
  let seed_parts = ["zseed","zunused","pts_nil","star_emp_l"].map(thm)+[@lists.thm("LENGTH"),thm("zempty_address"),arith("0 < 2147483648")]+star_rules()
  let enter = seq([bounds,@class.asm_cases_tac(tm(need)),take_star(),arw(seed_parts)])
  let raw = seq([raw_sign(dict_raw),bounds])
  let invalid = seq([
    raw,exit,have("!(zkind(\{dict_raw}) == 4)",@int.asm_arith_tac),
    @class.asm_cases_tac(tm(need)),take_star(),
    arw(["zdict_status","zdict_member","zframed","zdict_return","zmember_ret","zcount","zexpected","zidmeta","zraw_meta","zfits"].map(thm)),
    arw(seed_parts),
  ])
  let success = seq([raw_sign(dict_raw),@class.asm_cases_tac(tm(need)),take_star(),arw(seed_parts)])
  let trailer = seq([take_star(),arw(["zmember_ret","zdict_member","zraw_meta"].map(thm)+star_rules())])
  let sign = seq([
    both(["wasm_bool_zero","zfits"].map(thm)),@logic.split_conjs(),
    have("LENGTH(\{decoded}) < 2147483648",@int.asm_arith_tac),
    @tactics.mp_tac(at("zmember_sign",[dict_res])),arw([]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
  ])
  let truncated = seq([
    sign,bounds,exit,
    have("zkind(\{dict_res}) == 1",seq([
      @tactics.first_x_assum(t=>if @basics.aconv(@kernel.concl(t),tm("!(zkind(\{dict_res}) == 0)")) { @tactics.mp_tac(t) } else { @tactics.no_tac }),
      arw(["zdict_member","zframed"].map(thm)),
      @class.cond_cases_tac,arw([thm("zkind")]),calc(),arw([]),
    ])),
    take_star(),arw(["zdict_status","zdict_return","zmember_ret","zidmeta"].map(thm)+star_rules()),calc(),arw([]),
  ])
  let finish = seq([
    both([thm("zfits")]),@logic.split_conjs(),
    have("!(\{size} < 4096) && LENGTH(\{decoded}) < 2147483648 && val((dst : Word[32]))+LENGTH(\{decoded}) <= 4294967296",@int.asm_arith_tac),
    @logic.split_conjs(),take_star(),arw(["zmember_ret","zmeta","zexpected","zcount","zdata","pts_split"].map(thm)+star_rules()),
  ])
  let done = seq([
    bounds,both([thm("zfits")]),@logic.split_conjs(),
    have("LENGTH(\{decoded}) < 2147483648",@int.asm_arith_tac),
    @tactics.mp_tac(at("zcheck_sign",[decoded,as_word(dict_tag)])),arw([]),
    @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
    take_star(),arw(["zdict_status","zdict_return","zverified","zcheck","zidmeta","zmeta","zexpected","zcount","zdata","pts_split"].map(thm)+star_rules()),
  ])
  [short,seq([base,arw([])]),rw([@arith.thm("LE_REFL")]),
    seq([val_words_tac(),rw([thm("adler32_seed_one")])]),open_id,join,join,
    seq([signed,early]),begin,enter,invalid,success,trailer,truncated,seq([sign,arw([])]),finish,done,done]
}
