// The table may contain any proposal on entry. Only accepted candidates
// expose a tree shape and a canonical code at every symbol. The additional
// EOB check belongs to prepare_header, which knows the alphabet's role.

///|
let valid_args : Array[String] = ["lens","ls","d","allow","counts","weights0","heads0"]

///|
let valid_before = "\{width_limit} && LENGTH(\{build_w}) == 16 && LENGTH(\{fast_heads0}) == 16"

///|
fn valid_mem(w : String,b : String,s : String) -> String {
  stars(["arr(val(\{merge_lens}),\{w})","arr(val(\{width_c}),\{b})","arr(val(\{width_c})+64,\{s})"],frame)
}

///|
fn validate_spec() -> FunctionSpec {
  let f = function_spec("validate_and_assign_codes",valid_args,width_params,8,
    valid_mem(width_words,build_w,fast_heads0),zero,frame,requires=valid_before)
  let post = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    "∃ rc : Word[32], ∃ weights : \{word_list}, ∃ bins : \{word_list}, ∃ slots : \{word_list}, "+
    "args == \{values(["rc"])} && LENGTH(weights) == \{pack_len} && LENGTH(bins) == 16 && LENGTH(slots) == 16 && "+
    "(!(rc == word(0)) → \{code_ok} && \{code_prefix(pack_len,code_words)}) && "+
    "\{valid_mem(code_words,width_bins,fast_slots)}(h)"
  {..f,post}
}

///|
let valid_slot_state : String = state_lambda+"vs == NIL && (∃ bins : \{word_list}, ∃ slots : \{word_list}, ∃ v6 : Word[32], ∃ v7 : Word[32], "+
  "lc == \{values(slot_regs(width_d))} && \{slot_bases} && LENGTH(slots) == 16 && "+
  "enc_initial_codes(\{width_ls},\{width_d},slots) && \{slot_mem(fast_slots)}(h))"

///|
fn validate_tables(f : FunctionSpec) -> Fragment raise {
  let l = @lists.thm
  let b = width_bins
  let s = fast_slots
  let ls = width_ls
  let d = width_d
  let rp = body_post("(\{f.post})")
  let vs = [as_word("v6"),as_word("v7")]
  let extras = ["bins : \{word_list}","v6 : Word[32]"]
  let slots = checked_fragment("enc_std_slots").subst([("(rp : \{sassn})",rp)])
  let finish = seq([strip(),@tactics.undisch_then(tm("\{width_i} == \{d}"),t=>both([t])),arw([]),exs([b,s]+vs),arw([])])
  let setup = slot_regs("0")
  setup[5]="word(LENGTH(\{ls}))"
  setup[9]=zero
  let initial = join_state(setup,slot_bases+" && LENGTH(\{s}) == 16",slot_mem(s))
  let code = std_ops("validate_and_assign_codes")
  let prepare = fragment("levels_start",slot_scope+"∀ v7 : Word[32], ∀ slots : \{word_list}, ",rp,initial,code[5:7].to_owned(),
    slot_state("true"),"labs",[seq([exs(["0",s]),get_fact("enc_initial_start",[ls,s],tac=arw([])),
      arw([thm("code_space"),thm("first"),thm("count"),@arith.thm("ADD_CLAUSES"),arith("SUC(0) == 1")])])])
  let compute = prepare.subst([]).then_(slots.post(valid_slot_state,finish)).hide(extras+["v7 : Word[32]","slots : \{word_list}"])
  let extra = build_framed("LENGTH(\{fast_heads0}) == 16",["arr(val(\{width_c})+64,\{fast_heads0})"])
  let hist = checked_fragment("enc_std_histogram").subst([(width_bins,build_w),("(fp : \{rty})",extra)])
  let pre = body_pre("(\{f.pre})","(args : List[Value])",f.zeros())
  let raw = seq([rw(build_call_rules()),strip(),take_star(),arw([l("APPEND")]+star_rules())])
  let reject = seq([rw(build_call_rules()),strip(),exs([as_word(zero),width_words,b,fast_heads0]),
    take_star(),arw([l("LENGTH_MAP"),@class.thm("ETA_AX")]+star_rules())])
  let pass = hist.returns(rp,reject).pre(tm(pre),raw)
  let join = seq([rw(build_call_rules()),strip(),@tactics.undisch_then(tm("\{width_i} == \{pack_len}"),t=>both([t,thm("enc_width_end")])),arw([]),exs([b]+vs+[fast_heads0]),
    take_star(),arw([thm("enc_width_end"),thm("arr_split")]+star_rules()),calc(),arw(star_rules())])
  pass.then_(compute.pre(@logic.triple_l_terms(@kernel.concl(pass.safe)).2,join))
}

///|
fn validate_pack(f : FunctionSpec) -> Fragment raise {
  let b = width_bins
  let s = fast_slots
  let c = width_c
  let regs = slot_regs(width_d)
  let rp = body_post("(\{f.post})")
  let ws = code_words
  let commit = state_lambda+"vs == \{values(["word(1)"])} && (∃ weights : \{word_list}, ∃ slots : \{word_list}, "+
    "\{pack_bases} && \{code_prefix(pack_len,ws)} && \{pack_area}(h))"
  let finish = seq([have("\{width_i} == \{pack_len}",@int.asm_arith_tac),@tactics.pop_assum(t=>both([t])),
    exs([ws,s]),arw([])])
  let end_ = fragment("pack_done",pack_scope,"rp",pack_end(),std_ops(f.name)[15:].to_owned(),commit,"labs",[finish])
  let extra = build_framed("LENGTH(\{b}) == 16",["arr(val(\{c}),\{b})"])
  let bind = [5,8,9].map(j=>(as_word("v\{j}"),as_word(regs[j])))
  let proof = checked_fragment("enc_std_packing").then_(end_.subst([])).subst(bind+[
    ("(fp : \{rty})",extra),("(rp : \{sassn})",rp)])
  proof.post(rp,seq([rw(build_call_rules()),strip(),exs([as_word("word(1)"),ws,b,s]),take_star(),
    arw(star_rules())]))
}

///|
fn validate_kraft(f : FunctionSpec) -> Fragment raise {
  let b = width_bins
  let s = fast_slots
  let c = width_c
  let d = width_d
  let ls = width_ls
  let a = "val(\{c})"
  let regs = slot_regs(d)
  let main = slot_bases+" && LENGTH(\{s}) == 16 && enc_initial_codes(\{ls},\{d},\{s})"
  let rp = body_post("(\{f.post})")
  let frame_ = build_framed(main,["enc_code_rest(\{a},\{b},1)","arr(\{a}+64,\{s})",width_entry])
  let used = "enc_used(\{ls})"
  let ones = "count(\{ls},1)"
  let space = "code_space(\{ls},\{d})"
  let ok = "enc_kraft(\{d},\{used},\{ones},\{space},(allow : Bool))"
  let check = checked_fragment("enc_std_kraft").subst(only_registers(regs)+[
    ("(used : Num)",used),("(ones : Num)",ones),("(space : Num)",space),("(fp : \{rty})",frame_)])
  let focus = seq([get_fact("enc_hist_info",[ls,d,b],tac=arw([])),
    get_fact("enc_code_focus",[a,b,"1",as_word(zero)],tac=@int.asm_arith_tac),
    have("EL(1,\{b}) == word(\{ones})",seq([@tactics.first_assum(@tactics.match_mp_tac),@int.arith_tac]))])
  let facts = seq([get_fact("enc_space_i32",[ls,d]),@tactics.assume_tac(at("enc_hist_limit",[ls,"1"])),
    @tactics.assume_tac(at("enc_used_bound",[ls]))])
  let split = [thm("arr_split"),arith("4*16 == 64"),arith("4*1 == 4"),@class.thm("ETA_AX")]+star_rules()
  let entry = seq([rw(build_call_rules()),strip(),focus,facts,take_star(),arw(split),strip(),arw(split),@int.asm_arith_tac])
  let empty = @simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(thm("enc_code_empty"))
  let reject = seq([rw(build_call_rules()),strip(),focus,exs([as_word("wasm_bool(\{ok})"),width_words,b,s]),take_star(),
    arw([@lists.thm("LENGTH_MAP"),thm("wasm_bool_zero")]+split),strip(),arw([thm("enc_shape")]+split),
    @tactics.match_mp_tac(empty),@tactics.first_assum(@tactics.match_mp_tac),arw([])])
  let enter = seq([rw(build_call_rules()),strip(),focus,get_fact("enc_cursor_start",[ls,d,s],tac=arw([])),
    arw([]),exs(["0",width_words,s]+[6,7,10,11,12].map(i=>as_word(regs[i]))),
    take_star(),arw([thm("enc_shape"),thm("enc_code_initial"),@lists.thm("LENGTH_MAP"),
      @words.thm("WORD_ADD_0"),arith("∀ n : Num, n-0 == n"),@arith.thm("MULT_CLAUSES")]+split)])
  let before = join_state(regs,main,slot_mem(s))
  let first = check.returns(rp,reject).pre(tm(before),entry)
  let next = validate_pack(f).pre(@logic.triple_l_terms(@kernel.concl(first.safe)).2,enter)
  let hide = ["bins : \{word_list}","slots : \{word_list}","v6 : Word[32]","v7 : Word[32]"]
  first.then_(next.subst([])).hide(hide).pre(tm(valid_slot_state),seq([strip(),exs([b,s,as_word("v6"),as_word("v7")]),arw([])]))
}

///|
fn prove_validate(f : FunctionSpec) -> (@kernel.Thm,Fragment) raise {
  let body = validate_tables(f).then_(validate_kraft(f))
  proposal_leaf(f,body.subst([(build_labels,"[\{body_post("("+f.post+")")}]")]))
}
