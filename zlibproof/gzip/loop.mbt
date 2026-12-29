// At a member boundary the exact remaining input provides a decreasing
// rank. The logical walk consumes one unit of fuel per completed member.

///|
let rank = "(r : Num)"

///|
let prev = "(prev : Word[32])"

///|
let normal_fields : Array[String] = [start,prefix_bytes,remaining,as_word("m0"),as_word("m1"),left]

///|
let loop_regs : Array[String] = parameters+["word(\{offset})","word(\{start})",prev,"word(\{source_len})"]

///|
let ranked_path = "\{path} && \{source_len}-\{start} == \{rank}"

///|
let iter_req : String = range_req.replace_all(old="(zfact : Bool)",new=ranked_path)

///|
let after_call : String = state_lambda+"vs == NIL && lc == "+
  values(parameters+["word(\{offset})","word(\{start})",range_result,"word(\{source_len})"])+
  " && (\{iter_req}) && (\{progress}) && \{range_post}(h)"

///|
let last_regs : Array[String] = parameters+[total_status,"word(\{source_len})","last_n","word(\{source_len})"]

///|
let end_state : String = state_lambda+"vs == NIL && (∃ last_n : Word[32], lc == \{values(last_regs)} && (true) && \{last_member(frame)}(h))"

///|
let exact_loop : String = state_lambda+"vs == NIL && lc == \{values(loop_regs)} && (\{iter_req}) && \{range_pre}(h)"

///|
fn loop_state(condition : String) -> String {
  let facts = iter_req.replace_all(old="== \{rank}",new=condition)
  state_lambda+"\{iter_exists}∃ prev : Word[32], vs == NIL && lc == \{values(loop_regs)} && (\{facts}) && \{range_pre}(h)"
}

///|
let init_state : String = loop_state("< \{source_len}+1")

///|
let loop_vars : String = (concat_vars.map(typed)+["fp : "+rty]).map(v=>"∀ \{v}, ").join("")

///|
let module_vars = "∀ fs : List[Cl], ∀ tabs : List[(Tab_t,List[V_ref])], ∀ inst : Inst, "

///|
fn run_call() -> (Int,Array[String]) raise {
  (role("range").ordinal,[inst]+public_vars.map(v=>"(\{typed(v)})")+
    [prefix_bytes,start,ranked_path,"(fp : \{rty})"])
}

///|
fn read_call() -> (Int,Array[String]) raise {
  let rest = [src_mem,dst_mem(raw_dest),table_mem,
    cell("work",4,"gzip_le32(\{source},\{cursor})"),
    cell("work",8,"gzip_le32(\{source},\{cursor}+4)"),cell("work",12,"word(\{body_pos})"),
    cell("work",4092,"word(\{cursor})"),"gtail((work : Word[32]))"]+hdrs(full)
  (role("consumed").ordinal,[inst,as_word("work"),as_word("word(\{consumed})"),
    "(\{iter_req}) && (\{progress})",region(stars(rest,frame))])
}

///|
fn loop_proof(f : FunctionSpec,specs : Array[@kernel.Thm]) -> @kernel.Thm raise {
  let code = @wasm.code_of_wat(role("concat").wat)
  let (_,ops,_) = split_loop(code)
  let q = body_post("(\{f.post})")
  let dec = loop_state("< \{rank}")
  let vars = (iter_vars+["prev : Word[32]","r : Num"]).map(v=>"∀ \{v}, ").join("")
  let t = tm(module_vars+loop_vars+vars+
    "sl_triple_g(gzip_spec(inst),fs,tabs,inst,\{q},\{exact_loop},(ops : List[B_e]),\{end_state},[\{dec},\{q}])")
  @logic.sym_prove_term("gzip_concat_step",
    @kernel.vsubst(@list.List([(ops,tm("(ops : List[B_e])"))]),t),[],loop_conditions(),
    specs~,calls=[run_call(),read_call()],afters=[after_call],rws=@inflateproof.call_rules(),kind="lemma")
}

///|
fn loop_conditions() -> Array[@tactics.Tactic] raise {
  let args = [source,original,prefix_bytes,remaining,start,left,table_data,as_word("nw")]
  let size = have("\{cap} < 2147483648",seq([both([@lists.thm("LENGTH_APPEND")]),@int.asm_arith_tac]))
  let err = seq([size,get_fact("gpath_error",args,tac=arw([])),
    exs(["(NIL : List[Value])"]),rw([@lists.thm("APPEND")]),
    @tactics.thenl(@tactics.conj_tac,@list.List([arw([]),seq([exs(normal_fields),arw([])])]))])
  let ok = seq([size,get_fact("grange_progress",[source,start,remaining,table_data,as_word("nw")],tac=arw([])),
    @tactics.first_assum(t=>@tactics.match_mp_tac(t)),arw([])])
  let read = seq([take_star(),arw(star_rules())])
  let test_ = "\{consumed} == \{source_len}"
  let bound = seq([get_fact("gword_eq",[consumed,source_len]),@tactics.pop_assum(t=>both([t]))])
  let last = seq([bound,get_fact("gpath_finish",args,tac=seq([arw([thm("gret")]),@int.asm_arith_tac])),
    have(path.replace_all(old=short,new="false"),seq([@tactics.undisch_then(tm(path),t=>@tactics.mp_tac(t)),arw([])])),
    @tactics.thenl(@tactics.conj_tac,@list.List([
      arw([thm("gret"),@lists.thm("LENGTH_APPEND"),@words.thm("WORD_ADD")]),
      seq([exs(normal_fields),take_star(),arw(star_rules())]),
    ]))])
  let tag = "gzip_le32(\{source},\{cursor})"
  let rest = stars([src_mem,dst_mem(raw_dest),table_mem,cell("work",0,"word(\{consumed})"),
    cell("work",4,tag)]+hdrs(full),frame)
  let close = at("zfront_put",[as_word("work"),rest,"(h : \{heap})",as_word("word(\{cursor})")])
  let more = seq([bound,have("!(\{test_})",arw([])),
    get_fact("gpath_more",args,tac=arw([thm("gret")])),
    have(path_next.replace_all(old=short,new="false"),seq([@tactics.undisch_then(tm(path_next),t=>@tactics.mp_tac(t)),arw([])])),
    sizes(),
    have("LENGTH(APPEND(\{actual},\{suffix})) == LENGTH(\{full})",seq([
      asimp([thm("zrest_length"),@lists.thm("LENGTH_APPEND")]),@int.asm_arith_tac])),
    have("word_add((word(\{offset}) : Word[32]),word(LENGTH(\{produced}))) == word(LENGTH(\{actual}))",
      rw([@lists.thm("LENGTH_APPEND"),@words.thm("WORD_ADD")])),
    exs(["(NIL : List[Value])","(NIL : List[Value])"]),rw([@lists.thm("APPEND")]),
    exs([consumed,actual,suffix,as_word("word(\{consumed})"),tag,"\{left}-1"]),
    @tactics.mp_tac(close),
    @tactics.thenl(@tactics.ants_tac,@list.List([
      seq([@tactics.conv_tac(@equal.rator_conv(@logic.focus_region(1))),rw([thm("gfront_open")]),
        exs([as_word("gzip_le32(\{source},\{cursor}+4)"),as_word("word(\{body_pos})")]),
        take_star(),arw(star_rules())]),
      seq([arw([thm("zmeta"),thm("zdata"),@lists.thm("APPEND_ASSOC")]+star_rules()),strip(),arw(star_rules()),@int.asm_arith_tac]),
    ]))])
  [err,ok,read,more,last]
}
