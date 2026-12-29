// The inner drain preserves the pending cursor. The outer loop decreases
// the length of the remaining stream, even for a latched distance pass.

///|
let writer_bound = "131457"

///|
let writer_begin : String = writer_state("LENGTH(fields) <= \{writer_bound}")

///|
fn writer_loop(step : Fragment) -> Fragment raise {
  let done = writer_done()
  let dec = writer_state("LENGTH(fields) < \{rank}")
  let labs = "CONS(\{done},CONS(\{dec},(labs : List[\{sassn}])))"
  let other = "\{writer_req} && \{supply_state} && (!(ew == 0) → (t16 : Word[32]) == word(ey)) && LENGTH(fields) == \{rank}"
  let extra = region("(h : \{heap}) => (\{other}) && \{stars(writer_tables,frame)}(h)")
  let pairs = [0,1,3,9,10,11,12,13,14,15,16,17].map(i=>(as_word("v\{i}"),as_word(if i==1 {"word(LENGTH(\{supply_cmds}))"} else {writer_regs[i]})))
  let drain = checked_fragment("enc_std_field_drain").subst(pairs+[
    ("(fp : \{rty})",extra),("(labs : List[\{sassn}])",labs)])
  let p = "st(NIL,\{values(writer_regs)},(gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    "(\{writer_hold} && LENGTH(fields) == \{rank}) && \{writer_body}(h))"
  let norm = [thm("st"),thm("star_pure_r"),@class.thm("ETA_AX")]
  let vars = writer_hidden.map(v=>"(\{v})")
  let entry = seq([rw(norm),strip(),arw([]),exs(vars[:3].to_owned()),both(star_rules()),arw([])])
  let out = seq([rw(norm),strip(),arw([]),exs(vars),both(star_rules()),arw([])])
  let start = drain.pre(tm(p),entry).post(writer_state("n < 8 && LENGTH(fields) == \{rank}"),out)
  let choose = step.hide(writer_hidden).pre(tm(writer_state("n < 8 && LENGTH(fields) == \{rank}")),seq([strip(),exs(vars),arw([])]))
  let body = start.then_(choose).block0().hide(writer_hidden)
  let project = seq([strip(),arw([]),exs(["LENGTH(\{backlog_fs})"]),
    @tactics.thenl(@tactics.conj_tac,@list.List([@int.asm_arith_tac,seq([exs(vars),arw([thm("st")])])]))])
  let proof = body.ranked("std_output_loop","r",writer_bound,writer_begin,project,project)
  std_record_bound("std_output_loop",proof)
  proof
}
