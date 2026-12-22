// The inner byte loop is ranked by DIV(n,8), bounded by three. At
// the enclosing block boundary a remaining field pass, not the tape
// cursor, decreases. In particular the distance pass may reuse j.

///|
fn emit_loop(step : Fragment,done : String,dec : String) -> Unit raise {
  let labels = "CONS(\{done},CONS(\{dec},(labs : List[\{sassn}])))"
  let regs = emit_regs()
  let other = "\{feed_state} && val(\{fast_tp})+131072 <= 4294967296 && LENGTH(\{feed_words})+LENGTH(\{fast_pool}) == 32768"
  let extra = region("(h : \{heap}) => (\{other}) && star(\{emit_table},\{frame},h)")
  let pairs = [(as_word("v9"),as_word("word(\{feed_index})")),(as_word("v19"),feed_prev),
    (as_word("v23"),as_word("word(LENGTH(\{feed_words}))")),(as_word("v33"),fast_tp),
    (as_word("v34"),as_word("wasm_bool(\{feed_second})"))]+
    emit_temps.map(i=>(as_word("v\{i}"),as_word(regs[i])))
  let drained = checked_fragment("enc_fast_field_drain").subst(pairs+[
    ("(fp : \{rty})",extra),("(labs : List[\{sassn}])",labels),
  ])
  let req = "\{emit_ready} && \{feed_state}"
  let p = "st(NIL,\{values(regs)},(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{req}) && \{emit_mem(prefix_bytes)}(h))"
  let norm = [thm("st"),thm("star_pure_r"),@class.thm("ETA_AX")]
  let temps = emit_temps.map(j=>as_word("t\{j}"))
  let vars = [prefix_bytes,packet_n,packet_x,feed_index,feed_second,feed_prev,backlog_fs]+temps
  let entry = seq([rw(norm),strip(),arw([]),exs([prefix_bytes,packet_n,packet_x]),both(star_rules()),arw([])])
  let out = seq([rw(norm),strip(),arw([]),exs(vars),both(star_rules()),arw([])])
  let drain = drained.pre(tm(p),entry).post(emit_state("k","true",true),out)
  let whole = drain.then_(step).block0()
  let hidden = ["prefix : \{bs}","n : Num","x : Num","j : Num","second : Bool","prev : Word[32]","fields : \{fast_fields_ty}"]+
    emit_temps.map(j=>"t\{j} : Word[32]")
  let body = whole.hide(hidden)
  let init = emit_state("m","m <= 2*LENGTH(ws)+1",false).replace_all(old="(∃ prefix",new="(∃ m : Num, ∃ prefix")
  let project = seq([strip(),arw([]),exs(["(m : Num)"]),
    @tactics.thenl(@tactics.conj_tac,@list.List([@int.asm_arith_tac,seq([exs(vars),arw([thm("st")])])]))])
  let looped = body.ranked("fast_emit_loop","k","65537",init,project,project)
  @logic.record("enc_fast_emit_loop_bound",@bool.gen_all(@bool.disch_all(looped.term)),kind="theorem")
}
